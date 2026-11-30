module

public import Minimality.Type24OffOB1SpineA5n

/-!
# Type 24 off-`OB1`: wiring the A5 / S3 cell into the J0a residue (job SPA5-WIRE)

* `spa5w_letters`: from `ResJ0aT` and `¬Q45S2AdjJ0`, S3, the plane decomposition of `x 2 - x 6`, the frame of `x 1` and
  the N3-offset crossing;
* `spa5w_cell`: `spa5r_cell` with those derived;
* `spa5w_resJ0aU`, `spa5w_resJ0aF`: the J0a residue (with `hdec ht hst` from `Q45ResWF`, corner signs `h4 h5`,
  `0 < omega3 x`) gives `Q45S2AdjJ0 x e5 e4 ∨ Gen.LexAny F`; the S2adj case is left to its own job.
The J0c mirror is not wired yet (no `pi24` transports for the J0 letters; `Q45S4LocusJ0` is not `pi24`-symmetric).
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- Triple-product literal of the far pair vs a chord end, in the frame `e4 e5 n`. -/
theorem spa5w_lit {n e4 e5 : ℝ³} {u v h α β : ℝ} :
    ⟪n, cross (α • e4 + β • e5) (e4 - (u • e4 + v • e5 + h • n))⟫ = (α * (-v) - β * (1 - u)) * det3 e4 e5 n ∧
    ⟪n, cross (α • e4 + β • e5) (e5 - (u • e4 + v • e5 + h • n))⟫ = (α * (1 - v) + β * u) * det3 e4 e5 n := by
  constructor <;>
  · simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp
    ring

/-- **Real core of the crossing**: `m1 m2 ≥ 0` and `α + β ≠ 0` give `lam, mu` with `mu ∈ [0,1]` on the line. -/
theorem spa5w_core {u v α β : ℝ} (hS : α + β ≠ 0) (hm : 0 ≤ (α * v + β * (1 - u)) * (α * (1 - v) + β * u)) :
    ∃ lam mu : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧ u + lam * α = 1 - mu ∧ v + lam * β = mu := by
  refine ⟨(1 - u - v) / (α + β), (α * v + β * (1 - u)) / (α + β), ?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) =
        (α * v + β * (1 - u)) * (α * (1 - v) + β * u) / (α + β) ^ 2 := by field_simp; ring
    have h2 : 0 ≤ (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) := by
      rw [h1]; positivity
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) =
        (α * v + β * (1 - u)) * (α * (1 - v) + β * u) / (α + β) ^ 2 := by field_simp; ring
    have h2 : 0 ≤ (α * v + β * (1 - u)) / (α + β) * (1 - (α * v + β * (1 - u)) / (α + β)) := by
      rw [h1]; positivity
    nlinarith
  · field_simp; ring
  · field_simp; ring

/-- **The crossing letter, derived**: on `ResJ0aT` off adjacent S2 the S3 locus holds, `x 2 - x 6` is in the plane
`span(e4, e5)`, the frame of `x 1` exists and the N3-offset crossing `hX` with `0 ≤ mu ≤ 1` holds. -/
theorem spa5w_letters {F : S0xFac 9 s0x_S24 x} {s : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) :
    (∃ α β : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0)) ∧
    (∃ a b c1 : ℝ, x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0)) ∧
    ∀ {α β : ℝ}, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      ∃ lam mu h : ℝ, 0 ≤ mu ∧ mu ≤ 1 ∧
        x 6 - x 0 + lam • (x 2 - x 6) = (1 - mu) • (x 4 - x 0) + mu • (x 5 - x 0) + h • F.N 3 := by
  obtain ⟨hS2, hnP, hnS4, -⟩ : ¬ Q45S2LocusJ0_e5 x ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧ J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
    rcases hT.2 with h | h
    · exact absurd h hn
    · exact h
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hT.1.2.2.2 with h | h | h
    · exact h
    · exact absurd h hnS4
    · exact absurd h hS2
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

/-- **The A5 / S3 sliver of the J0a locus, discharged.**  At a point of `ResJ0aT` off adjacent S2 (`hn`) where the
J0 lex tilt fails (`hNT`), with the corner decomposition `x 3 - x 0 = s e4 + t e5` (`0 < t`, `1 < s + t`), the corner
`a4, a5 ≥ 1` and `0 < omega3`: `LexAny`.  The S3 locus, the plane decomposition of `x 2 - x 6`, the frame of `x 1`
and the N3-offset crossing are all derived from `hT`, `hn`. -/
theorem spa5w_cell {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hT : ResJ0aT F s)
    (hn : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) : Gen.LexAny F := by
  obtain ⟨⟨α, β, hd⟩, ⟨a, b, c1, hx1⟩, hX⟩ := spa5w_letters hT hn
  obtain ⟨lam, mu, h, hm, hm1, hX'⟩ := hX hd
  exact spa5r_cell hT.toW hn hNT hd hdec ht hst hx1 h4 h5 hω hm hm1 hX'

/-- The same for the residue `ResJ0aU` (the J0 tilt already failing). -/
theorem spa5w_resJ0aU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0aU F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) :
    Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) ∨ Gen.LexAny F := by
  by_cases hn : Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)
  · exact Or.inl hn
  · exact Or.inr (spa5w_cell hU.1 hn hU.2 hdec ht hst h4 h5 hω)

/-- The same for `ResJ0aX` and `ResJ0aF` (the further cuts only shrink the residue). -/
theorem spa5w_resJ0aF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0aF F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x) :
    Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) ∨ Gen.LexAny F :=
  spa5w_resJ0aU hF.1.1 hdec ht hst h4 h5 hω

end Minimality.T24.OSpec
