module

public import Minimality.Type16SAT.Rule

@[expose] public section

/-!
# L3, part 17: soundness of the rule rows
-/

set_option autoImplicit false
set_option maxRecDepth 100000
open scoped RealInnerProductSpace
open Classical
open Finset
open Minimality Minimality.H21

open Minimality.H29.SAT

open Minimality.SignSAT
attribute [local instance] Minimality.H16.SAT.shape
namespace Minimality.H16.SAT

/-- **The list check gives `AltCover2` of the cycle map.** -/
theorem altFacts {k : ℕ} [NeZero k] {L cyc : List Nat} (hk : L.length = k) (h7 : ∀ v ∈ L, v < 7)
    (h : altChk L cyc = true) : AltCover2 (cOf (k := k) L) cyc := by
  intro B b hb e he d hd h0 h1 h2
  rw [altChk_eq] at h
  simp only [List.all_eq_true, List.mem_range, hk] at h
  have := h B.val (ZMod.val_lt B) b hb e he d hd
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  rcases this with hn | hy
  · exact absurd ⟨h0, h1, h2⟩ hn
  · obtain ⟨t, ht, hm⟩ := List.any_eq_true.mp hy
    refine ⟨t, ht, ?_⟩
    rw [← mtB_iff] at *
    have v1 : (B + (e : ZMod k)).val = (B.val + e) % k := val_add_nat B e
    have v2 : (B + (b : ZMod k)).val = (B.val + b) % k := val_add_nat B b
    have v3 : (B + (d : ZMod k)).val = (B.val + d) % k := val_add_nat B d
    rw [cOf_val h7, cOf_val h7, cOf_val h7, cOf_val h7, v1, v2, v3]
    exact hm

/-- If a matching alternation has four weak inequalities, `fail` is true. -/
private theorem rho_fail_of (g : Geo) {e : Nat} {cyc : List Nat} {t : Nat × Nat × Nat × Nat}
    (ht : t ∈ alts cyc) {p1 p2 q1 q2 : Nat} (hm : Mt t p1 p2 q1 q2)
    (h11 : 0 ≤ g.z e p1 q1) (h12 : 0 ≤ g.z e p1 q2) (h21 : 0 ≤ g.z e p2 q1)
    (h22 : 0 ≤ g.z e p2 q2) : rho g (.fail e cyc) = true := by
  simp only [rho, List.any_eq_true]
  refine ⟨t, ht, ?_⟩
  simp only [Geo.yB, decide_eq_true_eq]
  obtain ⟨a, b⟩ := hm
  rcases a with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases b with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    simp only [a1, a2, b1, b2] <;> tauto

/-- **`fail` false and `AltCover2` give `RobUni`** of the depths `⟪x (c a), u⟫` along the cycle. -/
private theorem robUni_of_alt {k : ℕ} [NeZero k] (g : Geo) {x : Fin 7 → ℝ³} (hx : ∀ i : Fin 7, g.x i.val = x i)
    {e : Nat} {u : ℝ³} (hu : g.vv e = u) {c : ZMod k → Fin 7} {cyc : List Nat} (hA : AltCover2 c cyc)
    (hf : rho g (.fail e cyc) = false) : RobUni (fun a : ZMod k => ⟪x (c a), u⟫) := by
  intro B b c' d h0 h1 h2 h3 ⟨e1, e2, e3, e4⟩
  obtain ⟨t, ht, hm⟩ := hA B b (by omega) c' (by omega) d h3 h0 h1 h2
  have hz : ∀ a b : Fin 7, ⟪x a, u⟫ ≤ ⟪x b, u⟫ → 0 ≤ g.z e b.val a.val := by
    intro a b hab
    simp only [Geo.z, hu, hx]
    have : ⟪u, x b - x a⟫ = ⟪x b, u⟫ - ⟪x a, u⟫ := by
      simp only [inner_sub_right, real_inner_comm]
    linarith
  have := rho_fail_of g ht hm (hz _ _ e1) (hz _ _ e3) (hz _ _ e2) (hz _ _ e4)
  rw [hf] at this
  exact absurd this (by simp)

/-! ### The rule clause -/

/-- Number of facets in a mask. -/
def popc (m : Nat) : Nat := ((List.range 8).filter fun t => m.testBit t).length

/-- The `Tp` signature in the clause (first `not Tp e mask _` literal). -/
def tpvOf (cl : List Lit) (e mask : Nat) : Nat :=
  (cl.findSome? fun l => match l with
    | (false, .tpv e' m' s') => if e' == e && m' == mask then some s' else none
    | _ => none).getD 0

/-- The encoder's cycle in the clause (first `fail e _` literal). -/
def failOf (cl : List Lit) (e : Nat) : List Nat :=
  (cl.findSome? fun l => match l with
    | (true, .fail e' c) => if e' == e then some c else none
    | _ => none).getD []

/-- The context literals of the rule `(e, pp, mask)`: the facings and the `Tp` literal (no `fail`). -/
def ctxLits (e pp mask sigp : Nat) : List Lit :=
  ((List.range 8).flatMap fun t =>
     if mask.testBit t then [(Fe e t).1, (Fe e t).2]
     else if pp.testBit t then [(Fe e t).1.neg] else [(Fe e t).2.neg]) ++
  (if 2 ≤ popc mask then [(false, V.tpv e mask sigp)] else [])

/-- The clause of the rule `(e, pp, mask)`: the context and `fail` for a cycle of more than three. -/
def ruleLits (e pp mask sigp : Nat) (cyc : List Nat) : List Lit :=
  ctxLits e pp mask sigp ++
  (if 3 < (patCyc.getD pp []).length then [(true, V.fail e cyc)] else [])

/-- The signature `sigp` is the pattern on the mask, or its complement. -/
def sigOK (pp mask sigp : Nat) : Bool :=
  ((List.range 8).all fun t => !mask.testBit t || (pp.testBit t == sigp.testBit t)) ||
  ((List.range 8).all fun t => !mask.testBit t || (pp.testBit t != sigp.testBit t))

/-- The check of a rule row `(e, pp, mask)`. -/
def ruleOK (p : List Nat) (cl : List Lit) : Bool :=
  let e := prm p 0; let pp := prm p 1; let mask := prm p 2
  let L := patCyc.getD pp []
  let sigp := tpvOf cl e mask; let cyc := failOf cl e
  decide (e < 36 ∧ pp < 256 ∧ mask < 255) && sigOK pp mask sigp && cycChk pp L &&
  (L.length == 3 || altChk L cyc) && coversF cl (ruleLits e pp mask sigp cyc)

/-- For masks of at most one facet the tope exists. -/
private theorem popc_le1 : ∀ m < 256, popc m < 2 →
    (∃ t0 : Fin 8, ∀ t : Fin 8, bits m t = true → t = t0) ∨ (∀ t : Fin 8, bits m t = false) := by
  decide +kernel


/-- A mask below 255 misses a facet. -/
private theorem mask_miss : ∀ m < 255, ∃ t : Fin 8, bits m t = false := by decide +kernel

/-- The signature check gives the pattern on the mask, after complementing if needed. -/
theorem sig_exists {pp mask sigp : Nat} (h : sigOK pp mask sigp = true) :
    ∃ (sg : Fin 8 → Bool) (flip : Bool), (∀ t, bits mask t = true → bits pp t = sg t) ∧
      sg = (if flip then fun t => !bits sigp t else bits sigp) := by
  unfold sigOK at h
  simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h with h | h
  · refine ⟨bits sigp, false, fun t ht => ?_, by simp⟩
    rcases h t t.isLt with h1 | h1
    · simp [bits] at ht; simp [h1] at ht
    · simpa [bits] using h1
  · refine ⟨fun t => !bits sigp t, true, fun t ht => ?_, by simp⟩
    rcases h t t.isLt with h1 | h1
    · simp [bits] at ht; simp [h1] at ht
    · simp only [bits] at h1 ⊢
      cases h2 : pp.testBit t.val <;> cases h3 : sigp.testBit t.val <;> simp_all

/-- The cycle check gives a cycle of at least three. -/
theorem cycChk_len {pp : Nat} {L : List Nat} (h : cycChk pp L = true) : 3 ≤ L.length := by
  unfold cycChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

/-- A tope at `u` from the rule data: the facings off the mask, the signs on it, and `TopeEx`. -/
private theorem s0xTope_of_data {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m S x)
    {pp M sg : Fin m → Bool} {u : ℝ³}
    (hoff : ∀ t, M t = false → (pp t = true → 0 < ⟪F.N t, u⟫) ∧ (pp t = false → ⟪F.N t, u⟫ < 0))
    (hon : ∀ t, M t = true → ⟪F.N t, u⟫ = 0 ∧ pp t = sg t) (ht : TopeEx F M sg) : S0xTope F pp u := by
  obtain ⟨v, hv⟩ := ht
  refine ⟨v, ?_⟩
  intro t
  by_cases hM : M t = true
  · obtain ⟨h0, hps⟩ := hon t hM
    obtain ⟨h1, h2⟩ := hv t hM
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have : sg t = true := hps ▸ hp
      exact Or.inr ⟨h0, h1 this⟩
    · have : sg t = false := hps ▸ hp
      exact Or.inr ⟨by rw [h0]; ring, by linarith [h2 this]⟩
  · have hM' : M t = false := by simpa using hM
    obtain ⟨h1, h2⟩ := hoff t hM'
    exact ⟨fun hp => Or.inl (h1 hp), fun hp => Or.inl (by linarith [h2 hp])⟩

/-- **The context of the rule soundness** (shared by the tope rule and the split rules): all context literals of the
rule `(e, pp, mask)` false gives the cycle facts for `k = (patCyc pp).length` and a tope of the pattern at the view `e`. -/
theorem rule_ctx {x : Fin 7 → ℝ³} (F : S0xFac 8 V2.fIdx x)
    (hG : GeoOK (geoF F)) (e pp mask sigp : Nat) (he : e < 36) (hmask : mask < 255)
    (hsig : sigOK pp mask sigp = true) (hcyc : cycChk pp (patCyc.getD pp []) = true)
    (hno : ∀ l ∈ ctxLits e pp mask sigp, evalL (rho (geoF F)) l = false) :
    ∃ _ : NeZero (patCyc.getD pp []).length, 3 ≤ (patCyc.getD pp []).length ∧
      Function.Injective (cOf (k := (patCyc.getD pp []).length) (patCyc.getD pp [])) ∧
      S0xCycOK V2.fIdx (cOf (k := (patCyc.getD pp []).length) (patCyc.getD pp [])) (bits pp) ∧
      (geo0 F).vv e ≠ 0 ∧ S0xTope F (bits pp) ((geo0 F).vv e) := by
  set L := patCyc.getD pp [] with hL
  have hlen := cycChk_len hcyc
  have : NeZero L.length := ⟨by omega⟩
  obtain ⟨h3, hinj, hcycOK⟩ := cycFacts (k := L.length) rfl hcyc
  set u := (geo0 F).vv e with hudef
  have S : ∀ t : Fin 8, Sg3 (rho (geoF F)) (Fe e t.val) ⟪F.N t, u⟫ := fun t => by
    have := Fe_sound hG he t.isLt
    rwa [geoF_N] at this
  have mem1 : ∀ t : Fin 8, mask.testBit t.val = false → pp.testBit t.val = true →
      (Fe e t.val).1.neg ∈ ctxLits e pp mask sigp := fun t h1 h2 => by
    simp only [ctxLits, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨t.val, t.isLt, by simp [h1, h2]⟩
  have mem2 : ∀ t : Fin 8, mask.testBit t.val = false → pp.testBit t.val = false →
      (Fe e t.val).2.neg ∈ ctxLits e pp mask sigp := fun t h1 h2 => by
    simp only [ctxLits, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨t.val, t.isLt, by simp [h1, h2]⟩
  have mem3 : ∀ t : Fin 8, mask.testBit t.val = true →
      (Fe e t.val).1 ∈ ctxLits e pp mask sigp ∧ (Fe e t.val).2 ∈ ctxLits e pp mask sigp :=
    fun t h1 => by
      simp only [ctxLits, List.mem_append, List.mem_flatMap, List.mem_range]
      exact ⟨Or.inl ⟨t.val, t.isLt, by simp [h1]⟩, Or.inl ⟨t.val, t.isLt, by simp [h1]⟩⟩
  have neg_false : ∀ l : Lit, evalL (rho (geoF F)) l.neg = false → evalL (rho (geoF F)) l = true := by
    intro l h; rw [evalL_neg] at h; simpa using h
  have hoff : ∀ t, bits mask t = false → (bits pp t = true → 0 < ⟪F.N t, u⟫) ∧ (bits pp t = false → ⟪F.N t, u⟫ < 0) := by
    intro t ht
    have ht' : mask.testBit t.val = false := ht
    constructor
    · intro hp
      exact (S t).1.mp (neg_false _ (hno _ (mem1 t ht' hp)))
    · intro hp
      exact (S t).2.mp (neg_false _ (hno _ (mem2 t ht' hp)))
  obtain ⟨sg, flip, hsg, hsgdef⟩ := sig_exists hsig
  have hon : ∀ t, bits mask t = true → ⟪F.N t, u⟫ = 0 ∧ bits pp t = sg t := by
    intro t ht
    have ht' : mask.testBit t.val = true := ht
    obtain ⟨m1, m2⟩ := mem3 t ht'
    have a1 := hno _ m1
    have a2 := hno _ m2
    refine ⟨?_, hsg t ht⟩
    have n1 : ¬ 0 < ⟪F.N t, u⟫ := fun h' => by simp [(S t).1.mpr h'] at a1
    have n2 : ¬ ⟪F.N t, u⟫ < 0 := fun h' => by simp [(S t).2.mpr h'] at a2
    exact le_antisymm (not_lt.mp n1) (not_lt.mp n2)
  obtain ⟨t0, ht0⟩ := mask_miss mask hmask
  have htp : TpSem F u (bits mask) sg := by
    have conv : TpSem F u (bits mask) (bits sigp) → TpSem F u (bits mask) sg := by
      intro hT
      rw [hsgdef]
      cases flip
      · simpa using hT
      · simpa using TpSem.compl F hT
    by_cases pc : 2 ≤ popc mask
    · apply conv
      have hm : ((false, V.tpv e mask sigp) : Lit) ∈ ctxLits e pp mask sigp := by
        simp [ctxLits, pc]
      have := hno _ hm
      have h2 : rho (geoF F) (V.tpv e mask sigp) = true := by simpa [evalL] using this
      rw [rho_tpv] at h2
      simpa using h2
    · have := popc_le1 mask (by omega) (by omega)
      rcases this with ⟨s0, hs0⟩ | hall
      · exact tpSem_of_tope F u (tope_single F (bits mask) sg s0 hs0 (by
          have := hG.hF.nn s0.val s0.isLt
          rw [geoF_N] at this
          exact this.ne'))
      · exact Or.inr (Or.inr ⟨0, fun t ht => by simp [hall t] at ht⟩)
  have hu : (geo0 F).vv e ≠ 0 := by
    intro h0
    have h0' : u = 0 := h0
    have := (hoff t0 ht0)
    cases hp : bits pp t0 <;> simp [hp, h0'] at this
  have htp' : TopeEx F (bits mask) sg := tope_of_tpSem F (fun t h => (hon t h).1) hu htp
  exact ⟨⟨by omega⟩, h3, hinj, hcycOK, hu, s0xTope_of_data F hoff hon htp'⟩

/-- **The core of the rule soundness**: all literals of the rule clause false gives a Rupert shape. -/
theorem rule_core {x : Fin 7 → ℝ³} (F : S0xFac 8 V2.fIdx x) (hx : Function.Injective x)
    (hG : GeoOK (geoF F)) (e pp mask sigp : Nat) (cyc : List Nat) (he : e < 36) (hmask : mask < 255)
    (hsig : sigOK pp mask sigp = true) (hcyc : cycChk pp (patCyc.getD pp []) = true)
    (halt : ((patCyc.getD pp []).length == 3 || altChk (patCyc.getD pp []) cyc) = true)
    (hno : ∀ l ∈ ruleLits e pp mask sigp cyc, evalL (rho (geoF F)) l = false) :
    IsRupert (univ.image x) := by
  set L := patCyc.getD pp [] with hL
  have hctx : ∀ l ∈ ctxLits e pp mask sigp, evalL (rho (geoF F)) l = false :=
    fun l hl => hno l (by simp only [ruleLits, List.mem_append]; exact Or.inl hl)
  obtain ⟨hne, h3, hinj, hcycOK, hu, ht⟩ := rule_ctx F hG e pp mask sigp he hmask hsig hcyc hctx
  have hlen := cycChk_len hcyc
  have : NeZero L.length := hne
  have hU : RobUni (fun a : ZMod L.length => ⟪x (cOf L a), (geo0 F).vv e⟫) := by
    by_cases h3' : L.length = 3
    · intro B b c d h0 h1 h2 h3'' ; omega
    · have hf : 3 < L.length := by omega
      have hm : ((true, V.fail e cyc) : Lit) ∈ ruleLits e pp mask sigp cyc := by
        have hf' : 3 < (patCyc.getD pp []).length := hf
        simp only [ruleLits, List.mem_append]
        right; rw [ite_eq_left hf']; exact List.mem_singleton_self _
      have := hno _ hm
      have hrf : rho (geoF F) (V.fail e cyc) = false := by simpa [evalL] using this
      have hk3 : (L.length == 3) = false := by simpa using h3'
      rw [hk3, Bool.false_or] at halt
      have hA : AltCover2 (cOf (k := L.length) L) cyc := by
        refine altFacts rfl ?_ halt
        unfold cycChk at hcyc
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcyc
        exact fun v hv => hcyc.1.1.2 v hv
      exact robUni_of_alt (geoF F) (geoF_x F) rfl hA hrf
  exact s0x_tope_rupert' F hx hinj h3 hcycOK hu ht hU

end Minimality.H16.SAT
