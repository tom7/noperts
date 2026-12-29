module

public import MinimalityExtra.BipyramidSweepRows
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.SmallCoefficientAtAnApexEdge

/-!
# A bipyramid over a pentagon: the row of an outline

The vertices `x 0, …, x 6` are `A B C D E P Q`: the pentagon `ABCDE` and the apices `P`, `Q`. With `D` as origin, `p = P - D`, `e = E - D`, `g = Q - D`, and vectors are written in this basis.

- `row`: a direction rises at a view with a given outline if it turns no corner the other way.
- `row_lim`: the same at a limit of such views.
- `back`: the vertex `C`.
- `faces`: the values of the face normals on a view, with the letters `s`, `R`, `H`, `s₀`, `G`, `N` given by their equations.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace BipyramidOutlineRows

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring)
open SweepThroughAFace (view small limit)
open SweepThroughAFace (ValuesAnyG)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s R G N : ℝ}

/-- The turn form of the corner `j + 1` of the path with the coordinates `P`, on the direction `(z0, z1, z2)`. -/
def form {l : ℕ} (P : Fin (l + 3) → Fin 3 → ℝ) (j : Fin (l + 3)) (z0 z1 z2 : ℝ) : ℝ :=
  (P (j + 1) 0 - P j 0) * ((P (j + 2) 1 - P (j + 1) 1) * z2 - (P (j + 2) 2 - P (j + 1) 2) * z1) -
    (P (j + 1) 1 - P j 1) * ((P (j + 2) 0 - P (j + 1) 0) * z2 - (P (j + 2) 2 - P (j + 1) 2) * z0) +
    (P (j + 1) 2 - P j 2) * ((P (j + 2) 0 - P (j + 1) 0) * z1 - (P (j + 2) 1 - P (j + 1) 1) * z0)

/-- A direction which turns no corner the other way rises. -/
theorem row {l : ℕ} {r : Fin (l + 3) → Fin 7} (hr : Function.Injective r) (hL : ¬ IsLocallyRupert (univ.image x)) (P : Fin (l + 3) → Fin 3 → ℝ)
    (hP : ∀ j, x (r j) - x 3 = view x (P j 0) (P j 1) (P j 2)) {u0 u1 u2 z0 z1 z2 : ℝ} (ho : HasOutline x (view x u0 u1 u2) r)
    (j0 : Fin (l + 3)) (pos : 0 < form P j0 u0 u1 u2) (hz : ∀ j, 0 ≤ form P j z0 z1 z2) : 0 ≤ ⟪view x u0 u1 u2, view x z0 z1 z2⟫ := by
  obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (k := l + 2) (by omega) hr ho
  have diff : ∀ p q : Fin (l + 3), x (r p) - x (r q) = view x (P p 0 - P q 0) (P p 1 - P q 1) (P p 2 - P q 2) := fun p q => by
    rw [← sub_sub_sub_cancel_right (x (r p)) (x (r q)) (x 3), hP, hP]
    unfold view; module
  have turn : ∀ (j) (w0 w1 w2 : ℝ), PairOfOutlines.turn x r j (view x w0 w1 w2) = form P j w0 w1 w2 * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
    intro j w0 w1 w2
    rw [PairOfOutlines.turn, diff, diff]
    exact SmallApexCoefficient.det3_comb _ _ _ _ _ _ _ _ _ _ _ _
  refine PairOfOutlines.nonneg hr hL hs fun j => ?_
  have h := PairOfOutlines.turn_pos hr hs j0
  rw [turn] at h ⊢
  have h' : 0 < s * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) :=
    pos_of_mul_pos_left (b := form P j0 u0 u1 u2) (by linear_combination h) pos.le
  have := mul_nonneg h'.le (hz j)
  linear_combination this

/-- The same at a limit of views with this outline. -/
theorem row_lim {l : ℕ} {r : Fin (l + 3) → Fin 7} (hr : Function.Injective r) (hL : ¬ IsLocallyRupert (univ.image x)) (P : Fin (l + 3) → Fin 3 → ℝ)
    (hP : ∀ j, x (r j) - x 3 = view x (P j 0) (P j 1) (P j 2)) {u0 u1 u2 : ℝ → ℝ} (c0 : Continuous u0) (c1 : Continuous u1) (c2 : Continuous u2)
    (ho : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (u1 ε) (u2 ε)) r)
    (j0 : Fin (l + 3)) (pos : 0 < form P j0 (u0 0) (u1 0) (u2 0)) {z0 z1 z2 : ℝ} (hz : ∀ j, 0 ≤ form P j z0 z1 z2) :
    0 ≤ ⟪view x (u0 0) (u1 0) (u2 0), view x z0 z1 z2⟫ := by
  have cf : Continuous fun ε => form P j0 (u0 ε) (u1 ε) (u2 ε) := by unfold form; fun_prop
  have cv : Continuous fun ε => view x (u0 ε) (u1 ε) (u2 ε) := by unfold view; fun_prop
  refine limit (w := fun ε => view x (u0 ε) (u1 ε) (u2 ε)) cv ?_
  filter_upwards [ho, small cf pos] with ε h p
  exact row hr hL P hP h j0 p hz

/-- The vertex `2`, seen from `3`. -/
theorem back (W : Ring x U V a b m i d f J c k) : x 2 - x 3 = view x (1 / a) (-b / a) (m / a) := by
  have a0 : 0 < a := W.pos.1
  have e : a • (x 2 - x 3) = view x 1 (-b) m := by
    unfold view; rw [W.hm]; module
  have e' := congrArg (fun y => a⁻¹ • y) e
  simp only [inv_smul_smul₀ a0.ne'] at e'
  rw [e']; unfold view; match_scalars <;> ring

/-- The face normals on a view, and the face `045` seen from the vertex `6`. -/
theorem faces (W : Ring x U V a b m i d f J c k) (es : s * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s)
    (hH : i * H - d * s0 + f = 1) (hA : J * H + c * s0 + k = 1) (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1))
    (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) : 1 < R ∧ ValuesAnyG x U V a b m i d f J c k s R H s0 G N ∧ (1 - J - c) / k < 1 := by
  obtain ⟨-, b0, -, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  obtain ⟨R1, -, H', s0', G', N', A2, B2, Vs, -⟩ := OneLabel.faces W es hR
  have eG : G' = G := by
    obtain ⟨t, t0, h⟩ := Vs.u1
    have h1 : ⟪U 1, x 1 - x 5⟫ = 0 := on W.a1 1 5
    have e : x 1 - x 5 = view x i (-d) f - view x 1 0 0 := by
      have e : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i - d * ((m * G' + 1 - a) / b) + f * G' - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (b * f - d * m) * (G' - G) = 0 := by
      field_simp at h3
      linear_combination h3 - hG
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left L0.ne')
  have eN : N' = N := by
    obtain ⟨t, t0, h⟩ := Vs.v1
    have h1 : ⟪V 1, x 1 - x 6⟫ = 0 := on W.b1 1 6
    have e : x 1 - x 6 = view x i (-d) f - view x 0 0 1 := by
      have e : x 1 - x 6 = (x 1 - x 3) - (x 6 - x 3) := by abel
      rw [e, W.hB]; unfold view; module
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * (i * N' - d * ((N' + m - a) / b) + f - 1) = 0 := by linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_left t0.ne'
    have h4 : (i * b - d) * (N' - N) = 0 := by
      field_simp at h3
      linear_combination h3 - hN
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (sub_pos.2 di).ne')
  rw [eG, eN] at Vs
  have det : 0 < i * c + J * d := add_pos (mul_pos i0 c0) (mul_pos J0 d0)
  have es0 : s0' = s0 := by
    have h : (i * c + J * d) * (s0' - s0) = 0 := by linear_combination i * A2 - i * hA - J * B2 + J * hH
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left det.ne')
  rw [es0] at A2 B2 Vs
  have eH : H' = H := by
    have h : i * (H' - H) = 0 := by linear_combination B2 - hH
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left i0.ne')
  rw [eH] at Vs
  -- the face `045` seen from the vertex `6`
  have F1 : (1 - J - c) / k < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.u4
    have h1 : 0 < ⟪U 4, x 5 - x 6⟫ := off' W.a4 5 6
    have e : x 5 - x 6 = view x 1 0 0 - view x 0 0 1 := by
      simp only [view, one_smul, zero_smul, add_zero, zero_add, sub_sub_sub_cancel_right]
    rw [e, inner_sub_right, h, h] at h1
    have h2 : t * ((1 - J - c) / k - 1) < 0 := by linear_combination h1
    have h3 := neg_of_mul_neg_right h2 t0.le
    linarith
  exact ⟨R1, Vs, F1⟩

end BipyramidOutlineRows

end MinimalityExtra
