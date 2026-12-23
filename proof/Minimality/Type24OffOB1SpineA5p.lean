module

public import Minimality.Type24OffOB1SpineA5o
public import Minimality.Type24OffOB1Spine2
public import Minimality.Type24Wlog
public import Minimality.M4Sym24

/-!
# Type 24 off-`OB1`: the S3 sliver of the J0c locus by the `pi24` mirror (job SPA5-J0C)

The mirror of `spa5w_resJ0aU` / `spa5w_resJ0aF` to the J0c residue: `x ∘ pi24` carries `ResJ0cU F t` to the
weakened residue `ResJ0aW (sym24 F) t` (the conjunct `¬ Q45S4LocusJ0` is not `pi24`-symmetric and is never used by
the SpineA5 chain), and the existing chain applies.

* transport lemmas `robUniLex_reflect`, `cross_tri`, `q_comp`, `s2_mirror`, `adj_mirror`, `pairOff_mirror`,
  `tilt_mirror`;
* `spa5w_letters'`, `spa5w_cell'`: `spa5w_letters` / `spa5w_cell` with S3 as a hypothesis and the weak carrier;
* `spa5w_resJ0cU`, `spa5w_resJ0cF`: `Q45S2AdjJ0 x e4 e5 ∨ Gen.LexAny F` on the J0c residue.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell Minimality.T24.Sym

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Reflection invariance of `RobUniLex`. -/
private theorem robUniLex_reflect {k : ℕ} {z : ZMod k → ℝ × ℝ × ℝ} (c0 : ZMod k) (h : RobUniLex z) :
    RobUniLex (fun i => z (c0 - i)) := by
  intro B b c d hb hbc hcd hdk
  have := h (c0 - B - c) (c - b) c (k - d + c) (by omega) (by omega) (by omega) (by omega)
  have e1 : ((c - b : ℕ) : ZMod k) = (c : ZMod k) - b := Nat.cast_sub hbc.le
  have e3 : ((k - d + c : ℕ) : ZMod k) = (c : ZMod k) - d := by
    rw [Nat.cast_add, Nat.cast_sub hdk.le, ZMod.natCast_self]; ring
  rw [e1, e3] at this
  have r0 : c0 - B - c = c0 - (B + c) := by ring
  have r1 : c0 - B - c + ((c : ZMod k) - b) = c0 - (B + b) := by ring
  have r2 : c0 - B - c + (c : ZMod k) = c0 - B := by ring
  have r3 : c0 - B - c + ((c : ZMod k) - d) = c0 - (B + d) := by ring
  rw [r1, r2, r3, r0] at this
  beta_reduce
  rcases this with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem robUniLex_reflect' {k : ℕ} {z : ZMod k → ℝ × ℝ × ℝ} (c0 : ZMod k)
    (h : RobUniLex (fun i => z (c0 - i))) : RobUniLex z := by
  have := robUniLex_reflect c0 h
  simpa only [sub_sub_cancel] using this

theorem cross_tri (a b c : ℝ³) : cross (a - b) (c - b) = - cross (b - a) (c - a) := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem q_comp (x : Fin 7 → ℝ³) (i : ZMod 4) :
    quad ((x ∘ pi24) 6) ((x ∘ pi24) 4) ((x ∘ pi24) 5) ((x ∘ pi24) 2) i = quad (x 6) (x 4) (x 5) (x 2) (3 - i) := by
  fin_cases i <;> rfl

theorem s2_mirror (x : Fin 7 → ℝ³) (h : ¬ Q45S2LocusJ0_e5 x) : ¬ Q45S2LocusJ0_e5 (x ∘ pi24) := by
  unfold Q45S2LocusJ0_e5 at h ⊢
  rw [not_not] at h ⊢
  intro i j hij
  have := h (3 - i) (3 - j) (fun e => hij (sub_right_injective e))
  rw [q_comp, q_comp]
  exact this.symm

theorem adj_mirror (x : Fin 7 → ℝ³) (h : ¬ Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) :
    ¬ Q45S2AdjJ0 (x ∘ pi24) ((x ∘ pi24) 5 - (x ∘ pi24) 0) ((x ∘ pi24) 4 - (x ∘ pi24) 0) := by
  rintro ⟨i, h1, h2⟩
  apply h
  have e : (2 - i) + 1 = 3 - i := by ring
  have e2 : 3 - (i + 1) = 2 - i := by ring
  rw [q_comp, q_comp, e2] at h1 h2
  have k : ∀ (a b B : ℝ³), ⟪a - b, B⟫ = -⟪b - a, B⟫ := fun a b B => by
    rw [← inner_neg_left, neg_sub]
  have h1' : ⟪quad (x 6) (x 4) (x 5) (x 2) (3 - i) - quad (x 6) (x 4) (x 5) (x 2) (2 - i), x 4 - x 0⟫ = 0 := h1
  have h2' : ⟪quad (x 6) (x 4) (x 5) (x 2) (3 - i) - quad (x 6) (x 4) (x 5) (x 2) (2 - i), x 5 - x 0⟫ = 0 := h2
  refine ⟨2 - i, ?_, ?_⟩
  · rw [e, k, h1', neg_zero]
  · rw [e, k, h2', neg_zero]

theorem pairOff_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : ¬ J0PairOff F) :
    ¬ J0PairOff (sym24 F) := by
  unfold J0PairOff at h ⊢
  have h' := not_or.1 h
  rw [not_or]
  have n3 : (sym24 F).N 3 = F.N 3 := rfl
  show ¬ (0 < ⟪(sym24 F).N 3, cross (x 4 - x 5) (x 2 - x 5)⟫ * ⟪(sym24 F).N 3, cross (x 4 - x 5) (x 6 - x 5)⟫) ∧
    ¬ (0 < ⟪(sym24 F).N 3, cross (x 6 - x 2) (x 5 - x 2)⟫ * ⟪(sym24 F).N 3, cross (x 6 - x 2) (x 4 - x 2)⟫)
  rw [n3, cross_tri (x 4) (x 5) (x 2), cross_tri (x 4) (x 5) (x 6), cross_tri (x 6) (x 2) (x 5),
    cross_tri (x 6) (x 2) (x 4)]
  simp only [inner_neg_right]
  constructor
  · intro hc; apply h'.1; linarith
  · intro hc; apply h'.2; linarith

theorem tilt_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0)) :
    ¬ J0TiltOK (sym24 F) ((x ∘ pi24) 5 - (x ∘ pi24) 0) ((x ∘ pi24) 4 - (x ∘ pi24) 0) := by
  intro hc
  apply h
  have n3 : (sym24 F).N 3 = F.N 3 := rfl
  have hr0 : ∀ i : ZMod 5, pi24 (rimP0 i) = rimP0 (4 - i) := by decide
  have hr3 : ∀ i : ZMod 5, pi24 (rimP3 i) = rimP3 (4 - i) := by decide
  unfold J0TiltOK at hc ⊢
  rcases hc with hc | hc
  · left
    refine robUniLex_reflect' 4 ?_
    convert hc using 2 with i
    simp only [Function.comp_apply, hr0, n3]
    rfl
  · right
    refine robUniLex_reflect' 4 ?_
    convert hc using 2 with i
    simp only [Function.comp_apply, hr3, n3]
    rfl

private theorem spa5w_letters' {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0))
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) :
    (∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) ∧
    (∃ a b c1 : ℝ, x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) ∧
    ∀ {α β : ℝ}, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      ∃ lam mu h : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧
        x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3 := by
  obtain ⟨-, hnP, -⟩ : ¬ Q45S2LocusJ0_e5 x ∧ ¬ J0PairOff F ∧ J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | h
    · exact absurd h hn
    · exact h
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have hw3 : ⟪F.N 3, x 2 - x 6⟫ = 0 := by rw [F.inner_sub, hS3]; ring
  have hd : ∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) := by
    obtain ⟨a, b, c, hc⟩ := spa5_cramer (v := x 2 - x 6) hD
    have := congrArg (fun w => ⟪F.N 3, w⟫) hc
    simp only [inner_add_right, real_inner_smul_right, hw3, h4, h5] at this
    have hc0 : c = 0 := by
      rcases mul_eq_zero.1 (show c * ⟪F.N 3, x 6 - x 0⟫ = 0 by linarith) with h | h
      · exact h
      · exact absurd h hN.ne
    subst hc0
    exact ⟨a, b, by rw [hc]; simp⟩
  refine ⟨hd, ?_, ?_⟩
  · obtain ⟨a, b, c, hc⟩ := spa5_cramer (v := x 1 - x 0) hD
    exact ⟨a, b, c, hc⟩
  intro α β hαβ
  -- K' = det3 e4 e5 N3 ≠ 0
  have hK : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ≠ 0 := by
    have P := spa5r_par1 (N := F.N 3) (P := x 4 - x 0) (R := x 5 - x 0) (Y := x 6 - x 0) (Z := F.N 3) h4 h5
    intro hK0
    rw [hK0, mul_zero] at P
    have hNN : ⟪F.N 3, F.N 3⟫ ≠ 0 := by
      intro h0
      have : F.N 3 = 0 := inner_self_eq_zero.1 h0
      rw [this] at hN; simp at hN
    exact mul_ne_zero hNN hD P
  obtain ⟨u, v, h, hp⟩ := spa5_cramer (v := x 6 - x 0) hK
  have hpp : ∃ u v h : ℝ, x 6 - x 0 = u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3 := ⟨_, _, _, hp⟩
  clear hp
  obtain ⟨u, v, h, hp⟩ := hpp
  have hpair : (⟪F.N 3, cross (x 2 - x 6) (x 4 - x 6)⟫ * ⟪F.N 3, cross (x 2 - x 6) (x 5 - x 6)⟫) ≤ 0 := by
    unfold J0PairOff at hnP
    push Not at hnP
    exact hnP.2
  have e4' : x 4 - x 6 = (x 4 - x 0) - (u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) := by
    rw [← hp]; abel
  have e5' : x 5 - x 6 = (x 5 - x 0) - (u • (x 4 - x 0) + v • (x 5 - x 0) + h • F.N 3) := by
    rw [← hp]; abel
  obtain ⟨l1, l2⟩ := spa5w_lit (n := F.N 3) (e4 := x 4 - x 0) (e5 := x 5 - x 0) (u := u) (v := v) (h := h) (α := α) (β := β)
  rw [hαβ, e4', e5', l1, l2] at hpair
  have hK2 : 0 < det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ^ 2 := by positivity
  have hm : 0 ≤ (α * v + β * (1 - u)) * (α * (1 - v) + β * u) := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (neg_pos.2 hc) hK2]
  have hsum := spa5_sum_neg F hαβ hT.1.1
  obtain ⟨lam, mu, hm0, hm1, c1, c2⟩ := spa5w_core (u := u) (v := v) (α := α) (β := β) (by linarith) hm
  refine ⟨lam, mu, h, hm0, hm1, ?_⟩
  rw [hp, hαβ]
  have : (1 - mu) = u + lam * α := by linarith
  rw [this, ← c2]
  module


/-- `spa5w_cell` for the weakened carrier `ResJ0aW` (no `¬ S4J0`) with S3 given. -/
private theorem spa5w_cell' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aW F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) : Gen.LexAny F := by
  obtain ⟨⟨α, β, hd⟩, ⟨a, b, c1, hx1⟩, hX⟩ := spa5w_letters' hT hn hS3
  obtain ⟨lam, mu, h, hm, hm1, hX'⟩ := hX hd
  exact spa5r_cell hT hn hNT hd hdec ht hst hx1 h4 h5 hω hm hm1 hX'


/-- **The A5 / S3 sliver of the J0c locus, discharged** (mirror of `spa5w_resJ0aU`): on `ResJ0cU` off adjacent S2
with the corner decomposition `x 3 - x 0 = s e4 + t e5` (`0 < s`, `1 < s + t`), corner `a4, a5 ≥ 1`, `0 < omega3`:
the adjacent S2 pair or `LexAny`. -/
theorem spa5w_resJ0cU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0cU F t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) :
    Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0) ∨ Gen.LexAny F := by
  by_cases hn : Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)
  · exact Or.inl hn
  refine Or.inr ?_
  obtain ⟨⟨⟨hk, ht1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  obtain ⟨hnS2, hnP, hnS4, hMid⟩ : ¬ Q45S2LocusJ0_e5 x ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧
      J0MidLex x (x 4 - x 0) (x 5 - x 0) := by
    rcases hleft with h | h
    · exact absurd h hn
    · exact h
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hloc with h | h | h
    · exact h
    · exact absurd h hnS4
    · exact absurd h hnS2
  have hS3' : (Sym.sym24 F).f 3 ((x ∘ Sym.pi24) 2) = (Sym.sym24 F).f 3 ((x ∘ Sym.pi24) 6) := hS3.symm
  have hin' : ⟪x 2, x 4 - x 0⟫ < max ⟪x 5, x 4 - x 0⟫ ⟪x 6, x 4 - x 0⟫ := by
    rw [max_comm]; exact hin
  have hk' : kOm (x ∘ Sym.pi24) < 0 := by rw [sp2_kOm_pi24]; linarith
  have hT' : ResJ0aW (Sym.sym24 F) t :=
    ⟨⟨hk', ht1, hin', Or.inl hS3'⟩, Or.inr ⟨s2_mirror x hnS2, pairOff_mirror F hnP, hMid.symm⟩⟩
  have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
      t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hdec, add_comm]
  have h := spa5w_cell' (F := Sym.sym24 F) (s := t) (t := s) hT' (adj_mirror x hn) hS3'
    (tilt_mirror F hNT) hdec' hs (by linarith)
    (by rw [oblX0_comp_pi24_4]; exact h5) (by rw [oblX0_comp_pi24_5]; exact h4)
    (by rw [omega3_comp_pi24]; exact hω)
  exact Sym.lexAny_sym F h

/-- The same for `ResJ0cF` (the further cuts only shrink the residue). -/
theorem spa5w_resJ0cF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0cF F t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) :
    Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0) ∨ Gen.LexAny F :=
  spa5w_resJ0cU hF.1.1 hdec hs hst h4 h5 hω

end Minimality.T24.OSpec
