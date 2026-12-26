module

public import CompactSnubDodecahedron.Final

@[expose] public section

/-!
# The solids near the snub dodecahedron

The lists in `Solid.lean` leave some room: the root box is also covered for all solids with the rotations of the icosahedron whose first vertex is close to that of the snub dodecahedron.
So these are noperts too (`isNopert_orbit`), and the snub dodecahedron is not an isolated nopert (`not_isolated`).
-/

namespace CompactSnubDodecahedron

open Compact Noperts.Pipeline.WikipediaSnub

theorem isNear : solid.IsNear weights factor (10 ^ 8) := by
  constructor <;> decide +kernel

/-- **The solids near the snub dodecahedron with the same rotations are noperts.** The vertices are the images of a point `p` under the 60 rotations. For `p = snubP` this is Wikipedia's
snub dodecahedron. -/
theorem isNopert_orbit {p : ℝ³} (hp : ∀ i, |p i - snubP i| ≤ 1 / 10 ^ 9) : IsNopert ((Finset.range 60).image fun g => (wiki g).toEuclideanLin p) := by
  have g1 : 1.6 ≤ golden := by nlinarith [golden_sq, golden_one_lt]
  have g2 : golden ≤ 1.7 := by nlinarith [golden_sq, golden_one_lt]
  have g0 : 2 * golden ≠ 0 := by positivity
  -- The values for which `point` is `p`.
  let T (p : ℝ³) : Fin 3 → ℝ := ![p 2 + (2 - golden) * p 0, p 2, (p 1 + (1 + 2 * golden) * (p 2 + (2 - golden) * p 0) - golden * p 2) / (2 * golden)]
  have eval_T : ∀ p, WithLp.toLp 2 (point.eval (T p)) = p := fun p => by
    have e : 2 * golden * ((p 1 + (1 + 2 * golden) * (p 2 + (2 - golden) * p 0) - golden * p 2) / (2 * golden)) =
        p 1 + (1 + 2 * golden) * (p 2 + (2 - golden) * p 0) - golden * p 2 := mul_div_cancel₀ _ g0
    ext i
    fin_cases i <;> simp [point, Vec.eval, Num.eval, T]
    · linear_combination -p 0 * golden_sq
    · linear_combination e
  have T_powers : T snubP = Num.powers := by
    have h : point.eval (T snubP) = point.eval Num.powers := by
      rw [Vec.eval_powers]
      exact congrArg WithLp.ofLp ((eval_T snubP).trans val_point.symm)
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [point, Vec.eval, Num.eval] at h0 h1 h2
    rw [h2] at h0 h1
    have h0 : T snubP 0 = Num.powers 0 := by nlinarith
    rw [h0] at h1
    funext i
    fin_cases i
    exacts [h0, h2, mul_left_cancel₀ g0 (show 2 * golden * T snubP 2 = 2 * golden * Num.powers 2 by linarith)]
  have step : ∀ {k : ℝ} (i), 0 ≤ k → k ≤ 3 → -(3 / 10 ^ 9) ≤ k * (p i - snubP i) ∧ k * (p i - snubP i) ≤ 3 / 10 ^ 9 := fun {k} i h h' => by
    refine abs_le.mp ?_
    rw [abs_mul, abs_of_nonneg h]
    exact (mul_le_mul h' (hp i) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [← eval_T p, ← verts_eval]
  refine isExact.isNopert_near isNear covered fun i => ?_
  rw [← T_powers, abs_le]
  fin_cases i
  · have h0 := step 0 (sub_nonneg.mpr (g2.trans (by norm_num) : golden ≤ 2)) (by linarith)
    have h2 := step 2 zero_le_one (by norm_num)
    simp [T]
    constructor <;> linarith
  · have h2 := step 2 zero_le_one (by norm_num)
    simp [T]
    constructor <;> linarith
  · have h0 := step 0 (by linarith : 0 ≤ golden) (by linarith)
    have h1 := step 1 zero_le_one (by norm_num)
    have h2 := step 2 (by linarith : 0 ≤ 1 + golden) (by linarith)
    have e : T p 2 - T snubP 2 = (1 * (p 1 - snubP 1) + golden * (p 0 - snubP 0) + (1 + golden) * (p 2 - snubP 2)) / (2 * golden) := by
      simp [T]
      field_simp
      linear_combination -2 * (p 0 - snubP 0) * golden_sq
    change _ ≤ T p 2 - T snubP 2 ∧ T p 2 - T snubP 2 ≤ _
    rw [e, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> norm_num <;> linarith

/-- **The snub dodecahedron is not an isolated nopert.** Within every `ε` of the snub dodecahedron (vertex by vertex) there are noperts that are not similar to it. -/
theorem not_isolated {ε : ℝ} (hε : 0 < ε) :
    ∃ v v' : Fin 60 → ℝ³, Finset.univ.image v = snubDodecahedron ∧ IsNopert (Finset.univ.image v') ∧ (∀ i, dist (v' i) (v i) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') snubDodecahedron := by
  -- The first vertex moves parallel to an axis of order 5.
  have D : solid.Changes weights factor ![1, 1, 1] ⟨0, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ := by constructor <;> decide +kernel
  obtain ⟨v', h1, h2, h3⟩ := isExact.exists_nopert_not_similar isNear (by norm_num) covered D hε
  exact ⟨fun a => WithLp.toLp 2 (solid.realVert weights factor a), v', verts_eq, h1, h2, verts_eq ▸ h3⟩

end CompactSnubDodecahedron

end

/-- info: 'CompactSnubDodecahedron.not_isolated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSnubDodecahedron.not_isolated
