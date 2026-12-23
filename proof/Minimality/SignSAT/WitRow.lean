module
public import Minimality.SignSAT.Rule2

@[expose] public section

/-!
# The shared SAT bridge (7): the witness rows (family 19)

A witness row is `(e, mask, sig, d, eps, zeroMask)` and the clause
`Tp(e, mask, sig') or (for s in mask: s in zeroMask: Fe d s is nonzero; s not in zeroMask: the sign of eps * Fe d s is not sig s)`.
`sig'` is `sig` or its complement on the mask (read off the clause).  Soundness: a view `d` that vanishes on
the facets selected by `zeroMask` (one or two of them) and signed on the rest of the mask gives a tope (`tpSem_witness0/1/2`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H29.SAT
namespace Minimality.SignSAT
variable [Shape] [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK]
variable {x : Fin 7 → ℝ³}

/-- The `Tp` signature in the clause (first positive `tpv e mask _` literal). -/
def tpvPos (cl : List Lit) (e mask : Nat) : Nat :=
  (cl.findSome? fun l => match l with
    | (true, .tpv e' m' s') => if e' == e && m' == mask then some s' else none
    | _ => none).getD 0

/-- The literals of the witness clause. -/
def witLits (e mask sigp sig d eps zeroMask : Nat) : List Lit :=
  [(true, V.tpv e mask sigp)] ++
  (List.range Shape.nF).flatMap fun s =>
    if mask.testBit s then
      (if zeroMask.testBit s then [(Fe d s).1, (Fe d s).2]
       else if sig.testBit s == (eps == 1) then [(Fe d s).1.neg] else [(Fe d s).2.neg])
    else []

/-- The check of a witness row. -/
def witOK (p : List Nat) (cl : List Lit) : Bool :=
  let e := prm p 0; let mask := prm p 1; let sig := prm p 2; let d := prm p 3; let eps := prm p 4
  let zeroMask := prm p 5
  let sigp := tpvPos cl e mask
  decide (e < nV ∧ d < nV ∧ mask < 2 ^ Shape.nF ∧ sig < 2 ^ Shape.nF ∧ zeroMask < 2 ^ Shape.nF ∧ (eps = 1 ∨ eps = 999)) &&
  sigOK sig mask sigp && decide (popc zeroMask ≤ 2) && (popc zeroMask ≤ 1 || decide (3 ≤ popc mask)) &&
  (List.range Shape.nF).all (fun s => !zeroMask.testBit s || mask.testBit s) &&
  (List.range Shape.nF).all (fun s => (List.range Shape.nF).all fun t =>
    !zeroMask.testBit s || !zeroMask.testBit t || s == t || (sig.testBit s != sig.testBit t)) &&
  coversF cl (witLits e mask sigp sig d eps zeroMask)

/-- A set of at most two facets is empty, one or two facets. -/
private theorem zcase (z : Nat) (h : popc z ≤ 2) : (∀ t : Fin Shape.nF, bits z t = false) ∨
    (∃ t0 : Fin Shape.nF, ∀ t : Fin Shape.nF, bits z t = true ↔ t = t0) ∨
    (∃ t0 t1 : Fin Shape.nF, t0 ≠ t1 ∧ ∀ t : Fin Shape.nF, bits z t = true ↔ (t = t0 ∨ t = t1)) := by
  rw [popc_eq] at h
  interval_cases hc : (univ.filter fun t : Fin Shape.nF => bits z t = true).card
  · exact Or.inl fun t => by simpa using filter_eq_empty_iff.mp (card_eq_zero.mp hc) (mem_univ t)
  · obtain ⟨a, ha⟩ := card_eq_one.mp hc
    exact Or.inr (Or.inl ⟨a, fun t => by simpa using congrArg (t ∈ ·) ha⟩)
  · obtain ⟨a, b, hab, ha⟩ := card_eq_two.mp hc
    exact Or.inr (Or.inr ⟨a, b, hab, fun t => by simpa using congrArg (t ∈ ·) ha⟩)

/-- A set of at most one facet has no two distinct facets. -/
private theorem popc1 (z : Nat) (h : popc z ≤ 1) (t0 t1 : Fin Shape.nF) (h0 : bits z t0 = true)
    (h1 : bits z t1 = true) : t0 = t1 := by
  rw [popc_eq] at h
  exact card_le_one.mp h t0 (by simpa using h0) t1 (by simpa using h1)

/-- A mask with at least three facets has a third facet beside two of its facets. -/
private theorem third_facet (m : Nat) (h : 3 ≤ popc m) (t0 t1 : Fin Shape.nF) :
    ∃ s : Fin Shape.nF, bits m s = true ∧ s ≠ t0 ∧ s ≠ t1 := by
  rw [popc_eq] at h
  obtain ⟨s, hs, hn⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (card_le_two (a := t0) (b := t1)) h)
  simp only [mem_insert, mem_singleton, not_or] at hn
  exact ⟨s, by simpa using hs, hn.1, hn.2⟩

/-- **The core of the witness soundness**: all literals of the witness clause false is impossible. -/
theorem wit_core {x : Fin 7 → ℝ³} (F : S0xFac Shape.nF fS x) (hG : GeoOK (geoF F))
    (e d mask sig sigp zeroMask eps : Nat) (_he : e < nV) (hd : d < nV) (hmask : mask < 2 ^ Shape.nF)
    (hzero : zeroMask < 2 ^ Shape.nF) (heps : eps = 1 ∨ eps = 999) (hsig : sigOK sig mask sigp = true)
    (hz2 : popc zeroMask ≤ 2) (hz3 : popc zeroMask ≤ 1 ∨ 3 ≤ popc mask)
    (hzm : ∀ s < Shape.nF, zeroMask.testBit s = true → mask.testBit s = true)
    (hdiff : ∀ s < Shape.nF, ∀ t < Shape.nF, zeroMask.testBit s = true → zeroMask.testBit t = true → s ≠ t →
      sig.testBit s ≠ sig.testBit t)
    (hno : ∀ l ∈ witLits e mask sigp sig d eps zeroMask, evalL (rho (geoF F)) l = false) : False := by
  set u := (geo0 F).vv e with hu
  set w := (geo0 F).vv d with hw
  have S : ∀ t : Fin Shape.nF, Sg3 (rho (geoF F)) (Fe d t.val) ⟪F.N t, w⟫ := fun t => by
    have := Fe_sound hG hd t.isLt
    rwa [geoF_N] at this
  -- the real sign of eps
  set er : ℝ := if eps = 1 then 1 else -1 with her
  have neg_false : ∀ l : Lit, evalL (rho (geoF F)) l.neg = false → evalL (rho (geoF F)) l = true := by
    intro l h; rw [evalL_neg] at h; simpa using h
  obtain ⟨sg, flip, hsg, hsgdef⟩ := sig_exists hsig
  -- the signs off the zero set
  have hs : ∀ t : Fin Shape.nF, bits mask t = true → bits zeroMask t = false →
      (sg t = true → 0 < er * ⟪F.N t, w⟫) ∧ (sg t = false → er * ⟪F.N t, w⟫ < 0) := by
    intro t ht hzt
    have ht' : mask.testBit t.val = true := ht
    have hzt' : zeroMask.testBit t.val = false := hzt
    have hsgt : bits sig t = sg t := hsg t ht
    have hsgt' : sig.testBit t.val = sg t := hsgt
    by_cases h1 : eps = 1
    · have her1 : er = 1 := by simp [her, h1]
      rw [her1]
      cases hs : sg t
      · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
        have hm : (Fe d t.val).2.neg ∈ witLits e mask sigp sig d eps zeroMask := by
          simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr ⟨t.val, t.isLt, ?_⟩
          simp [ht', hzt', hsgt', hs, h1]
        have := neg_false _ (hno _ hm)
        have := (S t).2.mp this
        linarith
      · refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        have hm : (Fe d t.val).1.neg ∈ witLits e mask sigp sig d eps zeroMask := by
          simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr ⟨t.val, t.isLt, ?_⟩
          simp [ht', hzt', hsgt', hs, h1]
        have := neg_false _ (hno _ hm)
        have := (S t).1.mp this
        linarith
    · have h999 : eps = 999 := by omega
      have her1 : er = -1 := by simp [her, h1]
      rw [her1]
      cases hs : sg t
      · refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
        have hm : (Fe d t.val).1.neg ∈ witLits e mask sigp sig d eps zeroMask := by
          simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr ⟨t.val, t.isLt, ?_⟩
          simp [ht', hzt', hsgt', hs, h1]
        have := neg_false _ (hno _ hm)
        have := (S t).1.mp this
        linarith
      · refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
        have hm : (Fe d t.val).2.neg ∈ witLits e mask sigp sig d eps zeroMask := by
          simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
          refine Or.inr ⟨t.val, t.isLt, ?_⟩
          simp [ht', hzt', hsgt', hs, h1]
        have := neg_false _ (hno _ hm)
        have := (S t).2.mp this
        linarith
  -- the zero set: the view is edge-on
  have hz : ∀ t : Fin Shape.nF, bits zeroMask t = true → ⟪F.N t, w⟫ = 0 := by
    intro t ht
    have ht' : zeroMask.testBit t.val = true := ht
    have hmt : mask.testBit t.val = true := hzm t.val t.isLt ht'
    have m1 : (Fe d t.val).1 ∈ witLits e mask sigp sig d eps zeroMask := by
      simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨t.val, t.isLt, by simp [hmt, ht']⟩
    have m2 : (Fe d t.val).2 ∈ witLits e mask sigp sig d eps zeroMask := by
      simp only [witLits, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inr ⟨t.val, t.isLt, by simp [hmt, ht']⟩
    have a1 := hno _ m1
    have a2 := hno _ m2
    have n1 : ¬ 0 < ⟪F.N t, w⟫ := fun h' => by simp [(S t).1.mpr h'] at a1
    have n2 : ¬ ⟪F.N t, w⟫ < 0 := fun h' => by simp [(S t).2.mpr h'] at a2
    exact le_antisymm (not_lt.mp n1) (not_lt.mp n2)
  -- Tp is false
  have hTp : ¬ TpSem F u (bits mask) (bits sigp) := by
    have hm : ((true, V.tpv e mask sigp) : Lit) ∈ witLits e mask sigp sig d eps zeroMask := by
      simp [witLits]
    have := hno _ hm
    have h2 : rho (geoF F) (V.tpv e mask sigp) = false := by simpa [evalL] using this
    rw [rho_tpv] at h2
    simpa using h2
  have hTp' : ¬ TpSem F u (bits mask) sg := by
    intro hT
    apply hTp
    rw [hsgdef] at hT
    cases flip
    · simpa using hT
    · simpa using TpSem.compl F hT
  apply hTp'
  have hsr : ∀ t : Fin Shape.nF, bits mask t = true → bits zeroMask t = false →
      (sg t = true → 0 < er * ⟪F.N t, w⟫) ∧ (sg t = false → er * ⟪F.N t, w⟫ < 0) := hs
  have hN : ∀ t : Fin Shape.nF, ⟪F.N t, F.N t⟫ ≠ 0 := fun t => by
    have := hG.hF.nn t.val t.isLt
    rw [geoF_N] at this
    exact this.ne'
  rcases zcase zeroMask hz2 with h0 | ⟨t0, h1⟩ | ⟨t0, t1, hne, h2⟩
  · exact tpSem_witness0 F u w (bits mask) sg er (fun t ht => hsr t ht (h0 t))
  · have ht0 : bits zeroMask t0 = true := (h1 t0).mpr rfl
    have hm0 : bits mask t0 = true := hzm t0.val t0.isLt ht0
    refine tpSem_witness1 F u w (bits mask) sg er t0 hm0 (hN t0) (hz t0 ht0) ?_
    intro t ht hne
    exact hsr t ht (by
      by_contra hc
      exact hne ((h1 t).mp (by simpa using hc)))
  · have ht0 : bits zeroMask t0 = true := (h2 t0).mpr (Or.inl rfl)
    have ht1 : bits zeroMask t1 = true := (h2 t1).mpr (Or.inr rfl)
    have hm0 : bits mask t0 = true := hzm t0.val t0.isLt ht0
    have hm1 : bits mask t1 = true := hzm t1.val t1.isLt ht1
    have h3 : 3 ≤ popc mask := by
      rcases hz3 with h | h
      · exfalso
        exact absurd (popc1 zeroMask h t0 t1 ht0 ht1) hne
      · exact h
    obtain ⟨s, hsm, hs0, hs1⟩ := third_facet mask h3 t0 t1
    have hsg01 : sg t0 ≠ sg t1 := by
      have := hdiff t0.val t0.isLt t1.val t1.isLt (by exact ht0) (by exact ht1)
        (fun h => hne (Fin.ext h))
      have e0 : bits sig t0 = sg t0 := hsg t0 hm0
      have e1 : bits sig t1 = sg t1 := hsg t1 hm1
      simp only [bits] at e0 e1
      intro hh; apply this; rw [e0, e1, hh]
    obtain ⟨hS0, hsub⟩ := RuleOK.pair t0 t1 hne
    exact tpSem_witness2 F u w (bits mask) sg er t0 t1 s hm0 hm1 hsm hs0 hs1 hne hsg01 (hN t0) (hN t1)
      (by simpa [fS] using hS0) (by simpa using hsub) (hz t0 ht0) (hz t1 ht1) (by
        intro t ht h0' h1'
        exact hsr t ht (by
          by_contra hc
          have := (h2 t).mp (by simpa using hc)
          rcases this with h | h
          · exact h0' h
          · exact h1' h))

/-- **A witness row that passes the check is true of the real data** (no hypothesis on the view). -/
theorem witOK_sound {x : Fin 7 → ℝ³} (F : S0xFac Shape.nF fS x) (hG : GeoOK (geoF F)) {p : List Nat}
    {cl : List Lit} (h : witOK p cl = true) : Holds (rho (geoF F)) cl := by
  by_contra hn
  unfold witOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨he, hd, hmask, hsg, hzero, heps⟩, hsig⟩, hz2⟩, hz3⟩, hzm⟩, hdiff⟩, hcov⟩ := h
  refine wit_core F hG _ _ _ _ _ _ _ he hd hmask hzero heps hsig hz2 ?_ ?_ ?_ ?_
  · rcases hz3 with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  · intro s hs hz
    rcases hzm s hs with h | h
    · rw [hz] at h; exact absurd h (by simp)
    · exact h
  · intro s hs t ht hzs hzt hst
    rcases hdiff s hs t ht with ((h | h) | h) | h
    · rw [hzs] at h; exact absurd h (by simp)
    · rw [hzt] at h; exact absurd h (by simp)
    · exact absurd (beq_iff_eq.mp h) hst
    · exact bne_iff_ne.mp h
  · intro l hl
    rw [coversF_eq] at hcov
    have := List.all_eq_true.mp hcov l hl
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
    rcases this with h0 | h0
    · subst h0
      have e : rho (geoF F) V.tru = true := rho_proper _
      simp [lfalse, evalL, e]
    · rw [← Bool.not_eq_true]; exact fun he' => hn ⟨l, h0, he'⟩

end Minimality.SignSAT
