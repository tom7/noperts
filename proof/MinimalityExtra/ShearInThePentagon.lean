module

public import MinimalityExtra.DirectedCorners
public import Minimality.Tilt
public import Minimality.FirstOrder
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# A motion inside the pentagon at a vertex of the cap, for the type of the Septopert

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`. Let `p l = x l - x 6` and `x (3 + l) - x 6 = ∑ m, q l m • p m`. The indices `i`, `j`, `k` are different,
the product of the normal of the face with only `x k` next to the tip with `p i` is negative, and the view is along `x (3 + j) - x k - t • p k` with a small `t > 0`.

- `hasMotionForScreen`: a solid with a screen chart, in which every vertex is a corner with a velocity into the outline or is inside a triangle, is locally Rupert.
- `corner_velocities`: for the pentagon with the corners `(0, 0)`, `(1, 0)`, `Y`, `X`, `(0, 1)` there is a velocity field, a shear along the heights, which points into the pentagon at all corners.
- `inside_pentagon`: a point inside the quadrilateral is inside one of five triangles of corners.
- `screen_signs`: the signs on the screen.
- `pentagon_motion`: velocities which point into the pentagon at its corners, at any view.
- `shear_solid`: the theorem for `i = 0`, `j = 1`, `k = 2`.
- `shear`, `exchange`, `levels`: the theorems of `MinimalityExtra`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.ShearInThePentagon

open Minimality TipPiercing Below AcuteBase OneWrongSign

/-- The signed area spanned by two points of the screen. -/
def cr (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

/-- A determinant of two points given by screen coordinates, along the view. Why: expand. -/
theorem det_screen (P Q u : ℝ³) (x y m x' y' m' : ℝ) :
    Minimality.det3 (x • P + y • Q + m • u) (x' • P + y' • Q + m' • u) u = (x * y' - y * x') * Minimality.det3 P Q u := by
  simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- A determinant with one point given by screen coordinates. Why: linear. -/
theorem det_screen_left (P Q u w : ℝ³) (x y m : ℝ) :
    Minimality.det3 (x • P + y • Q + m • u) w u = x * Minimality.det3 P w u + y * Minimality.det3 Q w u := by
  simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The screen coordinates of the velocity of the rotation with the vector built from the products with `P`, `Q` and `u`. Why: expand. -/
theorem velocity (P Q u B : ℝ³) (a1 b2 s M τ : ℝ) :
    let ω := (-b2) • Minimality.cross Q u + (-M) • Minimality.cross u P + s • Minimality.cross P Q
    Minimality.det3 (Minimality.cross ω B + (a1 • P + τ • Q)) Q u = (a1 - M * ⟪B, u⟫ - s * ⟪Q, B⟫) * Minimality.det3 P Q u ∧
      Minimality.det3 P (Minimality.cross ω B + (a1 • P + τ • Q)) u = (τ + b2 * ⟪B, u⟫ + s * ⟪P, B⟫) * Minimality.det3 P Q u := by
  constructor <;>
  · simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem cross_minus (ω a b : ℝ³) : Minimality.cross ω (a - b) = Minimality.cross ω a - Minimality.cross ω b := by
  ext n
  fin_cases n <;> simp [Minimality.cross] <;> ring

/-- **A motion, from a screen chart.** Vertex `n` is `x o + (S n).1 • P + (S n).2 • Q + μ n • u`, and `v n` are the screen coordinates of its velocity under one rigid motion. If every vertex is a corner
between two vertices with the velocity pointing into the angle, or is inside a triangle of vertices,
then the solid is locally Rupert. Why: `hasInwardMotion_of_tiltCert`, at the view `u` or `-u`. -/
theorem hasMotionForScreen {n : ℕ} (x : Fin n → ℝ³) (o : Fin n) (P Q u : ℝ³) (hD : Minimality.det3 P Q u ≠ 0) (S v : Fin n → ℝ × ℝ) (μ : Fin n → ℝ)
    (hS : ∀ m, x m - x o = (S m).1 • P + (S m).2 • Q + μ m • u) (a1 b2 s M τ : ℝ) (h1 : ∀ m, (v m).1 = a1 - M * ⟪x m - x o, u⟫ - s * ⟪Q, x m - x o⟫)
    (h2 : ∀ m, (v m).2 = τ + b2 * ⟪x m - x o, u⟫ + s * ⟪P, x m - x o⟫)
    (h : ∀ m, (∃ m0 m1, 0 < cr (S m1 - S m) (S m0 - S m) ∧ 0 < cr (S m1 - S m) (v m) ∧ 0 < cr (S m - S m0) (v m)) ∨
      (∃ a b c, 0 < cr (S b - S a) (S m - S a) ∧ 0 < cr (S c - S b) (S m - S b) ∧ 0 < cr (S a - S c) (S m - S c))) :
    IsLocallyRupert (Finset.univ.image x) := by
  set D := Minimality.det3 P Q u with hDdef
  set ω := (-b2) • Minimality.cross Q u + (-M) • Minimality.cross u P + s • Minimality.cross P Q with hω
  set τ' := (a1 • P + τ • Q) - Minimality.cross ω (x o) with hτ
  have DD : 0 < D * D := mul_self_pos.2 hD
  have vel : ∀ m, Minimality.cross ω (x m) + τ' = Minimality.cross ω (x m - x o) + (a1 • P + τ • Q) := fun m => by
    rw [cross_minus, hτ]; abel
  have diff : ∀ a b, x a - x b = ((S a).1 - (S b).1) • P + ((S a).2 - (S b).2) • Q + (μ a - μ b) • u := fun a b => by
    rw [← sub_sub_sub_cancel_right (x a) (x b) (x o), hS a, hS b]; module
  have sm : ∀ a b : ℝ³, Minimality.det3 a b (D • u) = D * Minimality.det3 a b u := fun a b => by
    simp only [Minimality.det3, real_inner_smul_right]
  have A : ∀ a b c d, Minimality.det3 (x a - x b) (x c - x d) (D • u) = D * D * cr (S a - S b) (S c - S d) := fun a b c d => by
    rw [sm, diff a b, diff c d, det_screen, ← hDdef]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have B : ∀ a b m, Minimality.det3 (x a - x b) (Minimality.cross ω (x m) + τ') (D • u) = D * D * cr (S a - S b) (v m) := fun a b m => by
    obtain ⟨e1, e2⟩ := velocity P Q u (x m - x o) a1 b2 s M τ
    rw [← hω, ← hDdef, ← h1 m] at e1
    rw [← hω, ← hDdef, ← h2 m] at e2
    have flip : ∀ w : ℝ³, Minimality.det3 Q w u = -Minimality.det3 w Q u := fun w => by
      simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [sm, diff a b, det_screen_left, vel, flip, e1, e2]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have hu : D • u ≠ 0 := by
    refine smul_ne_zero hD fun k => hD ?_
    rw [hDdef, k]; simp [Minimality.det3]
  refine (hasInwardMotion_of_tiltCert _ (D • u) hu ω τ' fun y hy => ?_).isLocallyRupert
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hy
  have mem : ∀ a, x a ∈ Finset.univ.image x := fun a => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases h m with ⟨m0, m1, c0, c1, c2⟩ | ⟨a, b, c, c1, c2, c3⟩
  · refine .inl ⟨_, mem m0, _, mem m1, ?_, ?_, ?_⟩
    · rw [A]; exact mul_pos DD c0
    · rw [B]; exact mul_pos DD c1
    · rw [B]; exact mul_pos DD c2
  · refine .inr ⟨_, mem a, _, mem b, _, mem c, ?_, ?_, ?_, ?_⟩
    · rw [A]; refine mul_pos DD ?_
      have e : cr (S b - S a) (S c - S a) = cr (S b - S a) (S m - S a) + cr (S c - S b) (S m - S b) + cr (S a - S c) (S m - S c) := by
        simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
      rw [e]; exact add_pos (add_pos c1 c2) c3
    · rw [A]; exact mul_pos DD c1
    · rw [A]; exact mul_pos DD c2
    · rw [A]; exact mul_pos DD c3

theorem eventually_large {c e w k : ℝ} (hk : 0 < k) (he : 0 < e) : ∀ᶠ M in atTop, w < k * (c + M * e) := by
  filter_upwards [eventually_gt_atTop ((w / k - c) / e)] with M hM
  rw [div_lt_iff₀ he, sub_lt_iff_lt_add, div_lt_iff₀ hk] at hM
  linarith

/-- **The velocities at the corners of the pentagon** `(0, 0)`, `(1, 0)`, `Y`, `X`, `(0, 1)`. The heights of the corners along the view are `0`, `dP`, `dY`, `dX`, `dQ`, with `dY` above all but `dP`, and `pP`,
`pY`, `qQ`, `qY`, ... are products with the edges to the second and fifth corner.
The velocity of a corner is `(a1 - M * d - s * q, 1 + b2 * d + s * p)`. Why: `b2` and `s` give the second coordinate `1`, `1`, `-1` at the corners `(0, 0)`, `(1, 0)`, `Y`; the first coordinate at `Y` is
between the two bounds; a large `M` settles the other inequalities. -/
theorem corner_velocities (X Y : ℝ × ℝ) (dP dY dQ dX pP pY pQ pX qP qY qQ qX : ℝ) (X2 : 1 < X.2) (YX2 : X.2 < Y.2)
    (conv : (Y.2 - X.2) * (Y.1 - 1) < (Y.1 - X.1) * Y.2) (y0 : 0 < dY) (yP : dY < dP) (yQ : dQ < dY) (yX : dX < dY) (Δ : pP * dY - pY * dP ≠ 0) :
    ∃ a1 b2 s M : ℝ, ∀ vT vP vQ vY vX : ℝ × ℝ,
      vT = (a1, 1) → vP = (a1 - M * dP - s * qP, 1 + b2 * dP + s * pP) → vQ = (a1 - M * dQ - s * qQ, 1 + b2 * dQ + s * pQ) →
      vY = (a1 - M * dY - s * qY, 1 + b2 * dY + s * pY) → vX = (a1 - M * dX - s * qX, 1 + b2 * dX + s * pX) →
      (0 < vT.2 ∧ 0 < vT.1) ∧ (0 < cr (Y - (1, 0)) vP ∧ 0 < vP.2) ∧ (0 < cr (X - Y) vY ∧ 0 < cr (Y - (1, 0)) vY) ∧
        (0 < cr ((0, 1) - X) vX ∧ 0 < cr (X - Y) vX) ∧ (0 < vQ.1 ∧ 0 < cr ((0, 1) - X) vQ) := by
  have Y2 : 0 < Y.2 := by linarith
  have h2 : 0 < Y.2 - X.2 := sub_pos.2 YX2
  obtain ⟨b2, hb⟩ : ∃ b : ℝ, b = -2 * pP / (pP * dY - pY * dP) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ b : ℝ, b = 2 * dP / (pP * dY - pY * dP) := ⟨_, rfl⟩
  have eP : 1 + b2 * dP + s * pP = 1 := by rw [hb, hs]; ring
  have eY : 1 + b2 * dY + s * pY = -1 := by
    have : b2 * dY + s * pY = -2 := by
      rw [hb, hs, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff Δ]; ring
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = -((Y.1 - 1) / Y.2 + (Y.1 - X.1) / (Y.2 - X.2)) / 2 := ⟨_, rfl⟩
  have lt : (Y.1 - 1) / Y.2 < (Y.1 - X.1) / (Y.2 - X.2) := by
    rw [div_lt_div_iff₀ Y2 h2]; linarith
  have w1 : Y.2 * w < -(Y.1 - 1) := by
    have : w < -((Y.1 - 1) / Y.2) := by rw [hw]; linarith
    rw [← neg_div, lt_div_iff₀ Y2] at this; linarith
  have w2 : -(Y.1 - X.1) < (Y.2 - X.2) * w := by
    have : -((Y.1 - X.1) / (Y.2 - X.2)) < w := by rw [hw]; linarith
    rw [← neg_div, div_lt_iff₀ h2] at this; linarith
  have yT : 0 < dY := y0
  have E : ∀ᶠ M in atTop, (0 < w + s * qY + M * dY) ∧ (w + s * (qY - qP) + M * (dY - dP) < (Y.1 - 1) / Y.2) ∧
      (0 < w + s * (qY - qQ) + M * (dY - dQ)) ∧ (X.1 * (1 + b2 * dQ + s * pQ) < (X.2 - 1) * (w + s * (qY - qQ) + M * (dY - dQ))) ∧
      (X.1 * (1 + b2 * dX + s * pX) < (X.2 - 1) * (w + s * (qY - qX) + M * (dY - dX))) ∧
      ((Y.1 - X.1) * (1 + b2 * dX + s * pX) < (Y.2 - X.2) * (w + s * (qY - qX) + M * (dY - dX))) := by
    have X2' : 0 < X.2 - 1 := sub_pos.2 X2
    refine .and ?_ (.and ?_ (.and ?_ (.and (eventually_large X2' (sub_pos.2 yQ)) (.and (eventually_large X2' (sub_pos.2 yX)) (eventually_large h2 (sub_pos.2 yX))))))
    · filter_upwards [eventually_large (c := w + s * qY) (w := 0) one_pos y0] with M h using by linarith
    · filter_upwards [eventually_large (c := -(w + s * (qY - qP))) (w := -((Y.1 - 1) / Y.2)) one_pos (sub_pos.2 yP)] with M h using by linarith
    · filter_upwards [eventually_large (c := w + s * (qY - qQ)) (w := 0) one_pos (sub_pos.2 yQ)] with M h using by linarith
  obtain ⟨M, mT, mP, mQ, mQ', mX, mX'⟩ := E.exists
  refine ⟨w + s * qY + M * dY, b2, s, M, ?_⟩
  intro vT vP vQ vY vX hT hP hQ hY hX
  have fP : vP = (w + s * (qY - qP) + M * (dY - dP), 1) := by rw [hP, eP]; congr 1; ring
  have fQ : vQ = (w + s * (qY - qQ) + M * (dY - dQ), 1 + b2 * dQ + s * pQ) := by rw [hQ]; congr 1; ring
  have fY : vY = (w, -1) := by rw [hY, eY]; congr 1; ring
  have fX : vX = (w + s * (qY - qX) + M * (dY - dX), 1 + b2 * dX + s * pX) := by rw [hX]; congr 1; ring
  rw [hT, fP, fQ, fY, fX]
  simp only [cr, Prod.fst_sub, Prod.snd_sub]
  refine ⟨⟨one_pos, mT⟩, ⟨?_, one_pos⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, mQ, ?_⟩
  · rw [lt_div_iff₀ Y2] at mP; linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- **A point inside the quadrilateral** `(1, 0)`, `Y`, `X`, `(0, 1)` **of the pentagon** is inside one of the triangles of three corners. Why: it is on one side of the diagonal from `(1, 0)` to `X`, or of the
one from `(0, 1)` to `Y`; if it is on both diagonals,
it is inside the triangle of `(0, 0)`, `Y`, `X`. -/
theorem inside_pentagon (S : Fin 7 → ℝ × ℝ) (T P Q X Y z : Fin 7) (hT : S T = (0, 0)) (hP : S P = (1, 0)) (hQ : S Q = (0, 1)) (X2 : 0 < (S X).2) (Y1 : 1 < (S Y).1)
    (YX1 : (S X).1 < (S Y).1) (e1 : 0 < cr (S Y - S P) (S z - S P)) (e2 : 0 < cr (S X - S Y) (S z - S Y))
    (e3 : 0 < cr (S Q - S X) (S z - S X)) (e4 : 0 < cr (S P - S Q) (S z - S Q)) (area : 0 < (S X).1 + (S X).2 - 1) :
    ∃ a b c, 0 < cr (S b - S a) (S z - S a) ∧ 0 < cr (S c - S b) (S z - S b) ∧ 0 < cr (S a - S c) (S z - S c) := by
  have fl : ∀ a b : Fin 7, cr (S a - S b) (S z - S b) = -cr (S b - S a) (S z - S a) := fun a b => by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  rcases lt_trichotomy (cr (S X - S P) (S z - S P)) 0 with h | h | h
  · exact ⟨P, Y, X, e1, e2, by rw [fl]; linarith⟩
  swap
  · exact ⟨P, X, Q, h, e3, e4⟩
  rcases lt_trichotomy (cr (S Q - S Y) (S z - S Y)) 0 with k | k | k
  · exact ⟨Y, X, Q, e2, e3, by rw [fl]; linarith⟩
  swap
  · exact ⟨P, Y, Q, e1, k, e4⟩
  refine ⟨T, Y, X, ?_⟩
  rw [hP] at e1 h
  rw [hQ] at e3 k
  rw [hT]
  simp only [cr, Prod.fst_sub, Prod.snd_sub] at *
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (S z).2 / (S X).2 := ⟨_, rfl⟩
  have z2 : (S z).2 = τ * (S X).2 := by rw [hτ, div_mul_cancel₀ _ X2.ne']
  have z1 : (S z).1 = 1 + τ * ((S X).1 - 1) := by
    refine mul_right_cancel₀ X2.ne' ?_
    rw [z2] at h; linear_combination -h
  have τ0 : 0 < τ := by
    refine pos_of_mul_pos_left (b := ((S Y).1 - 1) * (S X).2 - (S Y).2 * ((S X).1 - 1)) ?_ (by linarith)
    rw [z1, z2] at e1; linear_combination e1
  have τ1 : τ < 1 := by
    have : 0 < (1 - τ) * ((S X).1 + (S X).2 - 1) := by rw [z1, z2] at e3; linear_combination e3
    linarith [pos_of_mul_pos_left this area.le]
  have zY : (S z).1 < (S Y).1 := by
    have a := mul_lt_mul_of_pos_left YX1 τ0
    have b := mul_lt_mul_of_pos_left Y1 (sub_pos.2 τ1)
    rw [z1]; linear_combination a + b
  refine ⟨?_, by linear_combination e2, ?_⟩
  · have : (S Y).1 * (S z).2 - (S Y).2 * (S z).1 = (S Y).1 - (S z).1 := by linear_combination -k
    linarith
  · have : 0 < (1 - τ) * (S X).2 := mul_pos (sub_pos.2 τ1) X2
    rw [z1, z2]; linear_combination this

/-- The signs on the screen: `Y = (r + e r w, d + e d w)`, `X = (a + c r w, b + c d w)`, `Z = (l + t r w, s + t d w)`. -/
structure Screen (a b c r d e l s t w : ℝ) : Prop where
  y1 : 1 < r + e * (r * w)
  x1 : 0 < a + c * (r * w)
  x2 : 1 < b + c * (d * w)
  xy2 : b + c * (d * w) < d + e * (d * w)
  xy1 : a + c * (r * w) < r + e * (r * w)
  conv : (d + e * (d * w) - (b + c * (d * w))) * (r + e * (r * w) - 1) < (r + e * (r * w) - (a + c * (r * w))) * (d + e * (d * w))
  atX : 0 < cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((r + e * (r * w), d + e * (d * w)) - (a + c * (r * w), b + c * (d * w)))
  rd : 1 < r * w + d * w
  py : 0 < cr ((r + e * (r * w), d + e * (d * w)) - (1, 0)) ((l + t * (r * w), s + t * (d * w)) - (1, 0))
  yx : 0 < cr ((a + c * (r * w), b + c * (d * w)) - (r + e * (r * w), d + e * (d * w))) ((l + t * (r * w), s + t * (d * w)) - (r + e * (r * w), d + e * (d * w)))
  xq : 0 < cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((l + t * (r * w), s + t * (d * w)) - (a + c * (r * w), b + c * (d * w)))

/-- **The signs on the screen.** At `w = 1 / (1 - e)` the view is along `x (3 + j) - x k`. All signs of `Screen` stay near this `w`. Here `N`, `M` are the products of the normal of the face with only `x k`
with the edges to `x i`, `x j`, and `n`, `m` and `o`, `v` are those for the faces of `x i` and `x j`.
Why: each inequality at `w = 1 / (1 - e)` is a product of positive numbers, and they are continuous in `w`. -/
theorem screen_signs {a b c r d e l s t N M n m o v : ℝ} (a0 : 0 < a) (c0 : 0 < c) (c1 : c < 1) (e1 : e < 1) (bc : 1 < b + c) (re : 1 < r + e) (de : 1 ≤ d + e)
    (br : a * d < b * r) (es : d * t < e * s) (cl : t * a < c * l) (k0 : a * N + b * M + c = 1) (k1 : r * N + d * M + e = 1) (k2 : l * N + s * M + t < 1) (N0 : N < 0) (M1 : M < 1)
    (i1 : r + d * n + e * m = 1) (i2 : l + s * n + t * m = 1) (m1 : m < 1) (j1 : a * o + b + c * v = 1) (j2 : l * o + s + t * v = 1) (J : 0 < r * o + d + (e - 1) * v) :
    ∀ᶠ w in 𝓝 (1 - e)⁻¹, Screen a b c r d e l s t w := by
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - e)⁻¹ := ⟨_, rfl⟩
  rw [← hw]
  have g0 : 0 < 1 - e := sub_pos.2 e1
  have w0 : 0 < w := by rw [hw]; exact inv_pos.2 g0
  have gw : (1 - e) * w = 1 := by rw [hw, mul_inv_cancel₀ g0.ne']
  have r0 : 0 < r := by linarith
  have D0 : 0 < b * r - a * d := sub_pos.2 br
  have M0 : (b * r - a * d) * M = r * (1 - c) - a * (1 - e) := by linear_combination r * k0 - a * k1
  have N1 : (b * r - a * d) * N = b * (1 - e) - d * (1 - c) := by linear_combination b * k1 - d * k0
  have Mp : 0 < M := by
    have : 0 < b * M := by
      have := mul_neg_of_pos_of_neg a0 N0
      linarith
    have b0 : 0 < b := by linarith
    exact pos_of_mul_pos_right this b0.le
  have Y1 : r + e * (r * w) = r * w := by linear_combination (-r) * gw
  have Y2 : d + e * (d * w) = d * w := by linear_combination (-d) * gw
  have rw1 : 1 < r * w := by
    have := mul_lt_mul_of_pos_right (show 1 - e < r by linarith) w0
    rwa [gw] at this
  have dw1 : 1 ≤ d * w := by
    have := mul_le_mul_of_nonneg_right (show 1 - e ≤ d by linarith) w0.le
    rwa [gw] at this
  have dY1 : r * w - (a + c * (r * w)) = w * ((b * r - a * d) * M) := by rw [M0]; linear_combination a * gw
  have dY2 : d * w - (b + c * (d * w)) = w * -((b * r - a * d) * N) := by rw [N1]; linear_combination b * gw
  have p1 : 0 < r * w - (a + c * (r * w)) := by rw [dY1]; exact mul_pos w0 (mul_pos D0 Mp)
  have p2 : 0 < d * w - (b + c * (d * w)) := by rw [dY2]; exact mul_pos w0 (neg_pos.2 (mul_neg_of_pos_of_neg D0 N0))
  have x2 : 1 < b + c * (d * w) := by
    have := mul_le_mul_of_nonneg_left dw1 c0.le
    linarith
  have conv : (d * w - (b + c * (d * w))) * (r * w - 1) < (r * w - (a + c * (r * w))) * (d * w) := by
    rw [dY1, dY2]
    have key : 0 < (w * (b * r - a * d)) * (1 - N) := mul_pos (mul_pos w0 D0) (by linarith)
    have e' : w * ((b * r - a * d) * M) * (d * w) - w * -((b * r - a * d) * N) * (r * w - 1) = (w * (b * r - a * d)) * (1 - N) := by
      linear_combination (w * (b * r - a * d) * w) * k1 + (w * (b * r - a * d)) * gw
    linarith
  have atX : 0 < cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((r * w, d * w) - (a + c * (r * w), b + c * (d * w))) := by
    have e' : cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((r * w, d * w) - (a + c * (r * w), b + c * (d * w))) = w * ((b * r - a * d) * (1 - M)) := by
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      rw [dY1, dY2]
      linear_combination (w * (b * r - a * d)) * k0 + (w * (b * r - a * d) * c * w) * k1 + (w * (b * r - a * d) * c) * gw
    rw [e']; exact mul_pos w0 (mul_pos D0 (sub_pos.2 M1))
  have py : 0 < cr ((r * w, d * w) - (1, 0)) ((l + t * (r * w), s + t * (d * w)) - (1, 0)) := by
    have e' : cr ((r * w, d * w) - (1, 0)) ((l + t * (r * w), s + t * (d * w)) - (1, 0)) = w * ((e * s - d * t) * (1 - m)) := by
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      have hr : r = 1 - d * n - e * m := by linarith
      have hl : l = 1 - s * n - t * m := by linarith
      have he : e = 1 - w⁻¹ := by rw [hw, inv_inv]; ring
      rw [hr, hl, he]; field_simp; ring
    rw [e']; exact mul_pos w0 (mul_pos (sub_pos.2 (by linarith)) (sub_pos.2 m1))
  have yx : 0 < cr ((a + c * (r * w), b + c * (d * w)) - (r * w, d * w)) ((l + t * (r * w), s + t * (d * w)) - (r * w, d * w)) := by
    have e' : cr ((a + c * (r * w), b + c * (d * w)) - (r * w, d * w)) ((l + t * (r * w), s + t * (d * w)) - (r * w, d * w)) =
        (w * (b * r - a * d)) * (1 - (l * N + s * M + t)) := by
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      rw [show a + c * (r * w) - r * w = -(w * ((b * r - a * d) * M)) by linarith, show b + c * (d * w) - d * w = -(w * -((b * r - a * d) * N)) by linarith]
      linear_combination (w * (b * r - a * d) * w * (1 - t)) * k1 + (w * (b * r - a * d) * (1 - t)) * gw
    rw [e']; exact mul_pos (mul_pos w0 D0) (sub_pos.2 k2)
  have xq : 0 < cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((l + t * (r * w), s + t * (d * w)) - (a + c * (r * w), b + c * (d * w))) := by
    have fX : o * (a + c * (r * w)) + (b + c * (d * w)) - 1 = c * (w * (r * o + d + (e - 1) * v)) := by linear_combination j1 + (c * v) * gw
    have fZ : o * (l + t * (r * w)) + (s + t * (d * w)) - 1 = t * (w * (r * o + d + (e - 1) * v)) := by linear_combination j2 + (t * v) * gw
    have e' : cr ((0, 1) - (a + c * (r * w), b + c * (d * w))) ((l + t * (r * w), s + t * (d * w)) - (a + c * (r * w), b + c * (d * w))) =
        (w * (r * o + d + (e - 1) * v)) * (c * l - t * a) := by
      simp only [cr, Prod.fst_sub, Prod.snd_sub]
      linear_combination (l + t * (r * w)) * fX - (a + c * (r * w)) * fZ
    rw [e']; exact mul_pos (mul_pos w0 J) (sub_pos.2 cl)
  have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f w < g w → ∀ᶠ z in 𝓝 w, f z < g z := fun f g hf hg h => hf.continuousAt.eventually_lt hg.continuousAt h
  have E1 : ∀ᶠ z in 𝓝 w, 1 < r + e * (r * z) := ev _ _ (by fun_prop) (by fun_prop) (by rw [Y1]; exact rw1)
  have E2 : ∀ᶠ z in 𝓝 w, 0 < a + c * (r * z) := ev _ _ (by fun_prop) (by fun_prop) (add_pos a0 (mul_pos c0 (mul_pos r0 w0)))
  have E3 : ∀ᶠ z in 𝓝 w, 1 < b + c * (d * z) := ev _ _ (by fun_prop) (by fun_prop) x2
  have E4 : ∀ᶠ z in 𝓝 w, b + c * (d * z) < d + e * (d * z) := ev _ _ (by fun_prop) (by fun_prop) (by rw [Y2]; linarith)
  have E5 : ∀ᶠ z in 𝓝 w, a + c * (r * z) < r + e * (r * z) := ev _ _ (by fun_prop) (by fun_prop) (by rw [Y1]; linarith)
  have E6 : ∀ᶠ z in 𝓝 w, (d + e * (d * z) - (b + c * (d * z))) * (r + e * (r * z) - 1) < (r + e * (r * z) - (a + c * (r * z))) * (d + e * (d * z)) :=
    ev _ _ (by fun_prop) (by fun_prop) (by rw [Y1, Y2]; exact conv)
  have E7 : ∀ᶠ z in 𝓝 w, 0 < cr ((0, 1) - (a + c * (r * z), b + c * (d * z))) ((r + e * (r * z), d + e * (d * z)) - (a + c * (r * z), b + c * (d * z))) :=
    ev _ _ (by fun_prop) (by unfold cr; fun_prop) (by rw [Y1, Y2]; exact atX)
  have E8 : ∀ᶠ z in 𝓝 w, 1 < r * z + d * z := ev _ _ (by fun_prop) (by fun_prop) (by linarith)
  have E9 : ∀ᶠ z in 𝓝 w, 0 < cr ((r + e * (r * z), d + e * (d * z)) - (1, 0)) ((l + t * (r * z), s + t * (d * z)) - (1, 0)) :=
    ev _ _ (by fun_prop) (by unfold cr; fun_prop) (by rw [Y1, Y2]; exact py)
  have E10 : ∀ᶠ z in 𝓝 w, 0 < cr ((a + c * (r * z), b + c * (d * z)) - (r + e * (r * z), d + e * (d * z))) ((l + t * (r * z), s + t * (d * z)) - (r + e * (r * z), d + e * (d * z))) :=
    ev _ _ (by fun_prop) (by unfold cr; fun_prop) (by rw [Y1, Y2]; exact yx)
  have E11 : ∀ᶠ z in 𝓝 w, 0 < cr ((0, 1) - (a + c * (r * z), b + c * (d * z))) ((l + t * (r * z), s + t * (d * z)) - (a + c * (r * z), b + c * (d * z))) :=
    ev _ _ (by fun_prop) (by unfold cr; fun_prop) xq
  filter_upwards [E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11] with z h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- Two inequalities between the heights give one between the coordinates. Why: multiply them. -/
theorem ratio {a b c d H K : ℝ} (a0 : 0 ≤ a) (H0 : 0 < H) (K0 : 0 < K) (h1 : a * H < b * K) (h2 : c * K < d * H) (c0 : 0 ≤ c) : a * c < b * d := by
  have := mul_lt_mul'' h1 h2 (mul_nonneg a0 H0.le) (mul_nonneg c0 K0.le)
  refine lt_of_mul_lt_mul_left (a := H * K) ?_ (mul_pos H0 K0).le
  linear_combination this

/-- The signs from the faces around the tip: `b r > a d`, `e s > d t`, `c l > t a`. -/
theorem excess_signs {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f : Fin 3 → ℝ³} (H : Cap x q t f) :
    q 0 0 * q 1 1 < q 0 1 * q 1 0 ∧ q 1 1 * q 2 2 < q 1 2 * q 2 1 ∧ q 2 2 * q 0 0 < q 0 2 * q 2 0 := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨E1, E2⟩, ⟨E3, E4⟩, E5, E6⟩ := H.excess
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  refine ⟨?_, ?_, ?_⟩
  · have := ratio p00.le R1 R0 (b := q 1 0) (c := q 1 1) (d := q 0 1) (by linear_combination E3) (by linear_combination E1) p11.le
    linear_combination this
  · have := ratio p11.le R2 R1 (b := q 2 1) (c := q 2 2) (d := q 1 2) (by linear_combination E6) (by linear_combination E4) p22.le
    linear_combination this
  · have := ratio p22.le R0 R2 (b := q 0 2) (c := q 0 0) (d := q 2 0) (by linear_combination E2) (by linear_combination E5) p00.le
    linear_combination this

/-- Near `0` from above, an affine function which is not zero everywhere is not zero. -/
theorem affine_ne_near {A B : ℝ} (h : A = 0 → B ≠ 0) : ∀ᶠ z in 𝓝[>] (0 : ℝ), A - z * B ≠ 0 := by
  by_cases hA : A = 0
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hA, zero_sub]; exact neg_ne_zero.2 (mul_ne_zero (ne_of_gt hz) (h hA))
  · have c : Continuous fun z : ℝ => A - z * B := by fun_prop
    exact (c.continuousAt.eventually_ne (by simpa using hA)).filter_mono nhdsWithin_le_nhds

/-- The view does not lie in a plane with `a p₀` and `b p₁`. -/
theorem det_view (P Q R : ℝ³) (r d g : ℝ) : Minimality.det3 P Q (r • P + d • Q + g • R) = g * Minimality.det3 P Q R := by
  simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The quantity which the rotation divides by is not zero for both ends: `p₀` and `r p₀ + d p₁ + e p₂` are not parallel. -/
theorem not_parallel {P Q R Y : ℝ³} {r d e : ℝ} (hY : Y = r • P + d • Q + e • R) (he : e ≠ 0) (hD : Minimality.det3 P Q R ≠ 0) : ⟪P, P⟫ * ⟪Y, Y⟫ - ⟪P, Y⟫ * ⟪P, Y⟫ ≠ 0 := by
  intro h
  have PP : ⟪P, P⟫ ≠ 0 := fun k => hD (by rw [inner_self_eq_zero.1 k]; simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three])
  have z : ⟪P, P⟫ • Y - ⟪P, Y⟫ • P = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm P Y]
    linear_combination ⟪P, P⟫ * h
  have a : Minimality.det3 P Q (⟪P, P⟫ • Y) = ⟪P, P⟫ * e * Minimality.det3 P Q R := by
    rw [hY, smul_add, smul_add, smul_smul, smul_smul, smul_smul, det_view]
  have b : Minimality.det3 P Q (⟪P, Y⟫ • P) = 0 := by
    have := det_view P Q R ⟪P, Y⟫ 0 0
    simpa using this
  rw [sub_eq_zero.1 z, b] at a
  exact mul_ne_zero (mul_ne_zero PP he) hD a.symm

/-- **The shear at a view `u`.** A screen chart with the pentagon `x 6`, `x 0`, `x 4`, `x 3`, `x 1` at `(0, 0)`, `(1, 0)`, `S 4`, `S 3`, `(0, 1)`, a velocity which points into the
pentagon at its corners, and `x 2`, `x 5` inside triangles of vertices. Why: `hasMotionForScreen`. -/
theorem pentagon_motion {x : Fin 7 → ℝ³} (P Q u : ℝ³) (hD : Minimality.det3 P Q u ≠ 0) (S v : Fin 7 → ℝ × ℝ) (μ : Fin 7 → ℝ)
    (chart : ∀ m, x m - x 6 = (S m).1 • P + (S m).2 • Q + μ m • u) (a1 b2 s M τ : ℝ) (h1 : ∀ m, (v m).1 = a1 - M * ⟪x m - x 6, u⟫ - s * ⟪Q, x m - x 6⟫)
    (h1' : ∀ m, (v m).2 = τ + b2 * ⟪x m - x 6, u⟫ + s * ⟪P, x m - x 6⟫) (S0' : S 0 = (1, 0)) (S1' : S 1 = (0, 1)) (S6 : S 6 = (0, 0))
    (y0 : 0 < (S 4).2) (x1 : 0 < (S 3).1) (convA : 0 < cr (S 4 - (1, 0)) (S 3 - (1, 0))) (atX : 0 < cr ((0, 1) - S 3) (S 4 - S 3))
    (vel : (0 < (v 6).2 ∧ 0 < (v 6).1) ∧ (0 < cr (S 4 - (1, 0)) (v 0) ∧ 0 < (v 0).2) ∧ (0 < cr (S 3 - S 4) (v 4) ∧ 0 < cr (S 4 - (1, 0)) (v 4)) ∧
      (0 < cr ((0, 1) - S 3) (v 3) ∧ 0 < cr (S 3 - S 4) (v 3)) ∧ (0 < (v 1).1 ∧ 0 < cr ((0, 1) - S 3) (v 1)))
    (h2 : ∃ a b c, 0 < cr (S b - S a) (S 2 - S a) ∧ 0 < cr (S c - S b) (S 2 - S b) ∧ 0 < cr (S a - S c) (S 2 - S c))
    (h5 : ∃ a b c, 0 < cr (S b - S a) (S 5 - S a) ∧ 0 < cr (S c - S b) (S 5 - S b) ∧ 0 < cr (S a - S c) (S 5 - S c)) :
    IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨T2, T1⟩, ⟨P1, P2⟩, ⟨Y1, Y2⟩, ⟨X1, X2⟩, Q1, Q2⟩ := vel
  refine hasMotionForScreen x 6 P Q u hD S v μ chart a1 b2 s M τ h1 h1' fun m => ?_
  have c6 : ∃ m0 m1, 0 < cr (S m1 - S 6) (S m0 - S 6) ∧ 0 < cr (S m1 - S 6) (v 6) ∧ 0 < cr (S 6 - S m0) (v 6) := by
    refine ⟨1, 0, ?_, ?_, ?_⟩
    · rw [S0', S1', S6]; norm_num [cr]
    · rw [S0', S6]; simpa [cr] using T2
    · rw [S1', S6]; simpa [cr] using T1
  have c0' : ∃ m0 m1, 0 < cr (S m1 - S 0) (S m0 - S 0) ∧ 0 < cr (S m1 - S 0) (v 0) ∧ 0 < cr (S 0 - S m0) (v 0) := by
    refine ⟨6, 4, ?_, ?_, ?_⟩
    · rw [S0', S6]; simpa [cr] using y0
    · rw [S0']; exact P1
    · rw [S0', S6]; simpa [cr] using P2
  have c4 : ∃ m0 m1, 0 < cr (S m1 - S 4) (S m0 - S 4) ∧ 0 < cr (S m1 - S 4) (v 4) ∧ 0 < cr (S 4 - S m0) (v 4) := by
    refine ⟨0, 3, ?_, Y1, by rw [S0']; exact Y2⟩
    have e : cr (S 3 - S 4) (S 0 - S 4) = cr (S 4 - (1, 0)) (S 3 - (1, 0)) := by
      rw [S0']; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]; exact convA
  have c3 : ∃ m0 m1, 0 < cr (S m1 - S 3) (S m0 - S 3) ∧ 0 < cr (S m1 - S 3) (v 3) ∧ 0 < cr (S 3 - S m0) (v 3) := by
    refine ⟨4, 1, ?_, by rw [S1']; exact X1, X2⟩
    rw [S1']; exact atX
  have c1' : ∃ m0 m1, 0 < cr (S m1 - S 1) (S m0 - S 1) ∧ 0 < cr (S m1 - S 1) (v 1) ∧ 0 < cr (S 1 - S m0) (v 1) := by
    refine ⟨3, 6, ?_, ?_, by rw [S1']; exact Q2⟩
    · rw [S1', S6]; simpa [cr] using x1
    · rw [S1', S6]; simpa [cr] using Q1
  fin_cases m
  exacts [.inl c0', .inl c1', .inr h2, .inl c3, .inl c4, .inr h5, .inl c6]

/-- **The theorem for `i = 0`, `j = 1`, `k = 2`.** -/
theorem shear_solid {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} (H : Solid x q t f g) (c1 : q 0 2 < 1) (e1 : q 1 2 < 1) (de : 1 ≤ q 1 1 + q 1 2)
    (N0 : ⟪g 2, x 0 - x 6⟫ < 0) {V : ℝ³} (hV : V = x 4 - x 2) (J : 0 < ⟪g 1, V⟫) (yP : ⟪x 4 - x 6, V⟫ < ⟪x 0 - x 6, V⟫) (y0 : 0 < ⟪x 4 - x 6, V⟫)
    (yQ : ⟪x 1 - x 6, V⟫ < ⟪x 4 - x 6, V⟫) (yX : ⟪x 3 - x 6, V⟫ < ⟪x 4 - x 6, V⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have bc : 1 < q 0 1 + q 0 2 := Cap.one H.toCap hN
  have re : 1 < q 1 0 + q 1 2 := by
    have : 1 < q 1 2 + q 1 0 := Cap.one (H.perm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
    linarith only [this]
  have ls : 1 < q 2 0 + q 2 1 := Cap.one (H.perm (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)).toCap (by rwa [image_perm (by decide) (by decide) (by decide)])
  obtain ⟨br, es, cl⟩ := excess_signs H.toCap
  obtain ⟨⟨a0, b0, c0⟩, ⟨r0, d0, e0⟩, l0, s0, t0⟩ := H.pos
  have X0 : x 3 - x 6 = q 0 0 • (x 0 - x 6) + q 0 1 • (x 1 - x 6) + q 0 2 • (x 2 - x 6) := H.a0
  have Y0 : x 4 - x 6 = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + q 1 2 • (x 2 - x 6) := H.a1
  have Z0 : x 5 - x 6 = q 2 0 • (x 0 - x 6) + q 2 1 • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := H.a2
  have on {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∈ s) (one : ⟪m, x i - x 6⟫ = 1) : ⟪m, x j - x 6⟫ = 1 := (same h hi hj).trans one
  have k0 := on H.g2 (i := 2) (j := 3) (by decide) (by decide) H.ng2
  have k1 := on H.g2 (i := 2) (j := 4) (by decide) (by decide) H.ng2
  have k2 := (less H.g2 (i := 2) (j := 5) (by decide) (by decide)).trans_eq H.ng2
  have M1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have i1 := on H.g0 (i := 0) (j := 4) (by decide) (by decide) H.ng0
  have i2 := on H.g0 (i := 0) (j := 5) (by decide) (by decide) H.ng0
  have m1 := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
  have j1 := on H.g1 (i := 1) (j := 3) (by decide) (by decide) H.ng1
  have j2 := on H.g1 (i := 1) (j := 5) (by decide) (by decide) H.ng1
  have V0 : V = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6) := by
    rw [hV, ← sub_sub_sub_cancel_right (x 4) (x 2) (x 6), Y0]; module
  rw [X0, comb, H.ng2, mul_one] at k0
  rw [Y0, comb, H.ng2, mul_one] at k1
  rw [Z0, comb, H.ng2, mul_one] at k2
  rw [Y0, comb, H.ng0, mul_one] at i1
  rw [Z0, comb, H.ng0, mul_one] at i2
  rw [X0, comb, H.ng1, mul_one] at j1
  rw [Z0, comb, H.ng1, mul_one] at j2
  rw [V0, comb, H.ng1, mul_one] at J
  have scr := screen_signs a0 c0 c1 e1 bc re de br es cl k0 k1 k2 N0 M1 i1 i2 m1 j1 j2 J
  have hD : Minimality.det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) ≠ 0 := by rw [← det_eq]; exact H.toCap.det_ne
  have g0' : 0 < 1 - q 1 2 := sub_pos.2 e1
  have tw : Tendsto (fun z : ℝ => (1 - q 1 2 + z)⁻¹) (𝓝[>] 0) (𝓝 (1 - q 1 2)⁻¹) := by
    have c : ContinuousAt (fun z : ℝ => (1 - q 1 2 + z)⁻¹) 0 := (continuousAt_const.add continuousAt_id).inv₀ (by simpa using g0'.ne')
    have := c.tendsto
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨P, hP⟩ : ∃ P, P = x 0 - x 6 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x 1 - x 6 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = x 2 - x 6 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x 4 - x 6 := ⟨_, rfl⟩
  have YPQR : Y = q 1 0 • P + q 1 1 • Q + q 1 2 • R := by rw [hY, hP, hQ, hR, Y0]
  have VY : V = Y - R := by rw [hV, hY, hR, sub_sub_sub_cancel_right]
  have height : ∀ W : ℝ³, ∀ c : ℝ, ⟪W, V⟫ < c → ∀ᶠ z in 𝓝[>] (0 : ℝ), ⟪W, V - z • R⟫ < c := fun W c h => by
    have k : Continuous fun z : ℝ => ⟪W, V - z • R⟫ := by fun_prop
    exact (k.continuousAt.eventually_lt_const (by simpa using h)).filter_mono nhdsWithin_le_nhds
  have diff : ∀ W W' : ℝ³, ⟪W, V⟫ < ⟪W', V⟫ → ∀ᶠ z in 𝓝[>] (0 : ℝ), ⟪W, V - z • R⟫ < ⟪W', V - z • R⟫ := fun W W' h => by
    have k : ∀ U : ℝ³, Continuous fun z : ℝ => ⟪U, V - z • R⟫ := fun U => by fun_prop
    exact ((k W).continuousAt.eventually_lt (k W').continuousAt (by simpa using h)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < ⟪Y, V - z • R⟫ := by
    have k : Continuous fun z : ℝ => ⟪Y, V - z • R⟫ := by fun_prop
    exact (k.continuousAt.eventually_const_lt (by simpa [hY] using y0)).filter_mono nhdsWithin_le_nhds
  have Δ : ∀ᶠ z in 𝓝[>] (0 : ℝ), (⟪P, P⟫ * ⟪Y, V⟫ - ⟪P, Y⟫ * ⟪P, V⟫) - z * (⟪P, P⟫ * ⟪Y, R⟫ - ⟪P, Y⟫ * ⟪P, R⟫) ≠ 0 := by
    refine affine_ne_near fun h0 h1 => not_parallel YPQR e0.ne' (by rw [hP, hQ, hR]; exact hD) ?_
    rw [VY] at h0
    simp only [inner_sub_right] at h0
    linear_combination h0 + h1
  have zp : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z := self_mem_nhdsWithin
  have E := ((((zp.and (tw.eventually scr)).and Δ).and (diff Y P (by rw [hY, hP]; exact yP))).and pos).and
    ((diff Q Y (by rw [hQ, hY]; exact yQ)).and (diff (x 3 - x 6) Y (by rw [hY]; exact yX)))
  obtain ⟨z, ⟨⟨⟨⟨z0, S0⟩, Δz⟩, hyP⟩, hy0⟩, hyQ, hyX⟩ := E.exists
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - q 1 2 + z)⁻¹ := ⟨_, rfl⟩
  rw [← hw] at S0
  have gz : 0 < 1 - q 1 2 + z := add_pos g0' z0
  have w0 : 0 < w := by rw [hw]; exact inv_pos.2 gz
  have gw : (1 - q 1 2 + z) * w = 1 := by rw [hw, mul_inv_cancel₀ gz.ne']
  obtain ⟨u, hu⟩ : ∃ u, u = V - z • R := ⟨_, rfl⟩
  rw [← hu] at hyP hy0 hyQ hyX
  have uPQR : u = q 1 0 • P + q 1 1 • Q + (q 1 2 - 1 - z) • R := by rw [hu, VY, YPQR]; module
  have hDu : Minimality.det3 P Q u ≠ 0 := by
    rw [uPQR, det_view]
    refine mul_ne_zero (by linarith) (by rw [hP, hQ, hR]; exact hD)
  obtain ⟨α, hα⟩ : ∃ α : Fin 7 → ℝ, α = ![1, 0, 0, q 0 0, q 1 0, q 2 0, 0] := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin 7 → ℝ, β = ![0, 1, 0, q 0 1, q 1 1, q 2 1, 0] := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin 7 → ℝ, γ = ![0, 0, 1, q 0 2, q 1 2, q 2 2, 0] := ⟨_, rfl⟩
  have coord : ∀ n, x n - x 6 = α n • P + β n • Q + γ n • R := by
    intro n; rw [hα, hβ, hγ, hP, hQ, hR]
    fin_cases n <;> simp [X0, Y0, Z0]
  obtain ⟨S, hS⟩ : ∃ S : Fin 7 → ℝ × ℝ, S = fun n => (α n + γ n * (q 1 0 * w), β n + γ n * (q 1 1 * w)) := ⟨_, rfl⟩
  have chart : ∀ n, x n - x 6 = (S n).1 • P + (S n).2 • Q + (-(γ n * w)) • u := fun n => by
    have k : γ n • R = (γ n * w * (1 - q 1 2 + z)) • R := by rw [mul_assoc, mul_comm w, gw, mul_one]
    rw [coord, k, hS, uPQR]; module
  have S0' : S 0 = (1, 0) := by simp [hS, hα, hβ, hγ]
  have S1' : S 1 = (0, 1) := by simp [hS, hα, hβ, hγ]
  have S2 : S 2 = (q 1 0 * w, q 1 1 * w) := by simp [hS, hα, hβ, hγ]
  have S3 : S 3 = (q 0 0 + q 0 2 * (q 1 0 * w), q 0 1 + q 0 2 * (q 1 1 * w)) := by simp [hS, hα, hβ, hγ]
  have S4 : S 4 = (q 1 0 + q 1 2 * (q 1 0 * w), q 1 1 + q 1 2 * (q 1 1 * w)) := by simp [hS, hα, hβ, hγ]
  have S5 : S 5 = (q 2 0 + q 2 2 * (q 1 0 * w), q 2 1 + q 2 2 * (q 1 1 * w)) := by simp [hS, hα, hβ, hγ]
  have S6 : S 6 = (0, 0) := by simp [hS, hα, hβ, hγ]
  have convA : 0 < cr (S 4 - (1, 0)) (S 3 - (1, 0)) := by
    rw [S3, S4]
    simp only [cr, Prod.fst_sub, Prod.snd_sub]
    linear_combination S0.conv
  have Δ' : ⟪P, P⟫ * ⟪Y, u⟫ - ⟪P, Y⟫ * ⟪P, u⟫ ≠ 0 := by
    have e : ⟪P, P⟫ * ⟪Y, u⟫ - ⟪P, Y⟫ * ⟪P, u⟫ = (⟪P, P⟫ * ⟪Y, V⟫ - ⟪P, Y⟫ * ⟪P, V⟫) - z * (⟪P, P⟫ * ⟪Y, R⟫ - ⟪P, Y⟫ * ⟪P, R⟫) := by
      rw [hu]; simp only [inner_sub_right, real_inner_smul_right]; ring
    rwa [e]
  obtain ⟨a1, b2, s, M, vel⟩ := corner_velocities (S 3) (S 4) ⟪P, u⟫ ⟪Y, u⟫ ⟪Q, u⟫ ⟪x 3 - x 6, u⟫ ⟪P, P⟫ ⟪P, Y⟫ ⟪P, Q⟫
    ⟪P, x 3 - x 6⟫ ⟪Q, P⟫ ⟪Q, Y⟫ ⟪Q, Q⟫ ⟪Q, x 3 - x 6⟫
    (by rw [S3]; exact S0.x2) (by rw [S3, S4]; exact S0.xy2) (by rw [S3, S4]; exact S0.conv)
    hy0 hyP hyQ hyX Δ'
  obtain ⟨v, hv⟩ : ∃ v : Fin 7 → ℝ × ℝ, v = fun n => (a1 - M * ⟪x n - x 6, u⟫ - s * ⟪Q, x n - x 6⟫, 1 + b2 * ⟪x n - x 6, u⟫ + s * ⟪P, x n - x 6⟫) := ⟨_, rfl⟩
  have h2 : ∃ a b c, 0 < cr (S b - S a) (S 2 - S a) ∧ 0 < cr (S c - S b) (S 2 - S b) ∧ 0 < cr (S a - S c) (S 2 - S c) := by
    have e4 : S 4 = ((1 + z) * (q 1 0 * w), (1 + z) * (q 1 1 * w)) := by
      rw [S4]; congr 1
      · linear_combination (-q 1 0) * gw
      · linear_combination (-q 1 1) * gw
    refine ⟨0, 4, 1, ?_, ?_, ?_⟩
    · have : cr (S 4 - S 0) (S 2 - S 0) = z * (q 1 1 * w) := by
        rw [S0', S2, e4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact mul_pos z0 (mul_pos d0 w0)
    · have : cr (S 1 - S 4) (S 2 - S 4) = z * (q 1 0 * w) := by
        rw [S1', S2, e4]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact mul_pos z0 (mul_pos r0 w0)
    · have : cr (S 0 - S 1) (S 2 - S 1) = q 1 0 * w + q 1 1 * w - 1 := by
        rw [S0', S1', S2]; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; exact sub_pos.2 S0.rd
  have h5 : ∃ a b c, 0 < cr (S b - S a) (S 5 - S a) ∧ 0 < cr (S c - S b) (S 5 - S b) ∧ 0 < cr (S a - S c) (S 5 - S c) := by
    refine inside_pentagon S 6 0 1 3 4 5 S6 S0' S1' (by rw [S3]; exact zero_lt_one.trans S0.x2) (by rw [S4]; exact S0.y1) (by rw [S3, S4]; exact S0.xy1)
      (by rw [S0', S4, S5]; exact S0.py) (by rw [S3, S4, S5]; exact S0.yx) (by rw [S1', S3, S5]; exact S0.xq) ?_ (by rw [S3]; linarith [S0.x1, S0.x2])
    have e : cr (S 0 - S 1) (S 5 - S 1) = (S 5).1 + (S 5).2 - 1 := by
      rw [S0', S1']; simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
    have a := mul_nonneg t0.le (mul_nonneg r0.le w0.le)
    have b := mul_nonneg t0.le (mul_nonneg d0.le w0.le)
    rw [e, S5]; dsimp only; linarith
  refine hN (pentagon_motion P Q u hDu S v (fun n => -(γ n * w)) chart a1 b2 s M 1 (fun m => by rw [hv]) (fun m => by rw [hv]) S0' S1' S6
    (by rw [S4]; exact add_pos d0 (mul_pos e0 (mul_pos d0 w0))) (by rw [S3]; exact S0.x1) convA (by rw [S3, S4]; exact S0.atX)
    (vel (v 6) (v 0) (v 1) (v 4) (v 3) (by simp [hv]) (by simp only [hv, ← hP]) (by simp only [hv, ← hQ]) (by simp only [hv, ← hY]) (by simp only [hv])) h2 h5)

/-- A solid with the given normals of the three faces next to the tip, divided by their product with the edge at the tip. -/
theorem solid_with {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))),
      ∃ m,
    IsOuterNormal x s m)
    (hq : Coordinates x q) (j : Fin 3) {G : ℝ³} (hG : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) G) (k : Fin 3) {K : ℝ³} (hK : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) K)
    (hjk : j ≠ k) : ∃ t f g, Solid x q t f g ∧ (∃ c : ℝ, 0 < c ∧ g j = c • G) ∧ ∃ c : ℝ, 0 < c ∧ g k = c • K := by
  obtain ⟨t, f, g, H0⟩ := exists_solid faces hq
  have hN : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (Function.update (Function.update g j G) k K l) := by
    intro l
    by_cases lk : l = k
    · rw [lk, Function.update_self]; exact hK
    rw [Function.update_of_ne lk]
    by_cases lj : l = j
    · rw [lj, Function.update_self]; exact hG
    rw [Function.update_of_ne lj]
    fin_cases l
    exacts [H0.g0, H0.g1, H0.g2]
  obtain ⟨pos, H⟩ := normalize H0 hN
  refine ⟨t, f, _, H, ⟨_, inv_pos.2 (pos j), ?_⟩, _, inv_pos.2 (pos k), ?_⟩
  · simp only [Function.update_of_ne hjk, Function.update_self]
  · simp only [Function.update_self]

theorem _root_.MinimalityExtra.shearInThePentagonForOneWrongSign : ShearInThePentagonForOneWrongSign := by
  intro x q faces hq i j k hij hjk hik c1 e1 de G K hG hK N0 V hV J yP y0 yQ yX
  obtain ⟨t, f, g, H, ⟨cG, cG0, eG⟩, cK, cK0, eK⟩ := solid_with faces hq j hG k hK hjk
  by_contra hN
  have J' : 0 < ⟪g j, V⟫ := by rw [eG, real_inner_smul_left]; exact mul_pos cG0 J
  have N' : ⟪g k, ![x 0, x 1, x 2] i - x 6⟫ < 0 := by rw [eK, real_inner_smul_left]; exact mul_neg_of_pos_of_neg cK0 N0
  exact not_perm hij hjk hik hN (shear_solid (H.perm hij hjk hik) c1 e1 de N' hV J' yP y0 yQ yX)

/-- The difference of the vertices of the cap across the wrong sign, as a combination. Why: in the basis of the edges at the tip, `m` and `n` are solved from the two other vertices of the face. -/
theorem exchange_identity (p0 p1 p2 : ℝ³) {r d e l s t n m : ℝ} (s0 : s ≠ 0) (i1 : r + d * n + e * m = 1) (i2 : l + s * n + t * m = 1) :
    (r • p0 + d • p1 + e • p2) - p0 = (d / s) • ((l • p0 + s • p1 + t • p2) - p0) + ((e * s - d * t) / s) • (p2 - m • p0) := by
  have key : r - 1 = d / s * (l - 1) - (e * s - d * t) / s * m := by
    field_simp
    linear_combination s * i1 - d * i2
  match_scalars
  · linear_combination key
  · field_simp
  · field_simp; ring

/-- **The exchange, for `i = 0`, `j = 1`, `k = 2`.** -/
theorem exchange_solid {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} (H : Solid x q t f g) (B : ∀ i l, i ≠ l → q i l < 1) (m0 : 0 ≤ ⟪g 0, x 2 - x 6⟫)
    {V : ℝ³} (hV : V = x 4 - x 2) (P0 : 0 < ⟪x 0 - x 6, V⟫) (ac0 : ⟪x 2 - x 6, x 0 - x 6⟫ ≤ 0) (ac1 : ⟪x 2 - x 6, x 1 - x 6⟫ ≤ 0) (D : ⟪x 5 - x 0, V⟫ ≤ 0) : ⟪x 4 - x 0, V⟫ < 0 := by
  obtain ⟨-, es, -⟩ := excess_signs H.toCap
  obtain ⟨-, ⟨r0, d0, -⟩, -, s0, -⟩ := H.pos
  have i1 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
  have i2 := (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans H.ng0
  rw [H.a1, comb, H.ng0, mul_one] at i1
  rw [H.a2, comb, H.ng0, mul_one] at i2
  have idn := exchange_identity (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) s0.ne' i1 i2
  rw [← H.a1, ← H.a2, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at idn
  have R0 : ⟪x 2 - x 6, V⟫ < 0 := by
    have e : V = q 1 0 • (x 0 - x 6) + q 1 1 • (x 1 - x 6) + (q 1 2 - 1) • (x 2 - x 6) := by
      rw [hV, ← sub_sub_sub_cancel_right (x 4) (x 2) (x 6), H.a1]; module
    have ne : x 2 - x 6 ≠ 0 := sub_ne_zero.2 (H.injective.ne (by decide))
    have a := mul_nonpos_of_nonneg_of_nonpos r0.le ac0
    have b := mul_nonpos_of_nonneg_of_nonpos d0.le ac1
    have c := mul_neg_of_neg_of_pos (sub_neg.2 (B 1 2 (by decide))) (real_inner_self_pos.2 ne)
    rw [e]; simp only [inner_add_right, real_inner_smul_right]; linarith
  rw [idn, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left (x 2 - x 6), real_inner_smul_left]
  have a := mul_nonpos_of_nonneg_of_nonpos (div_nonneg d0.le s0.le) D
  have b : (q 1 2 * q 2 1 - q 1 1 * q 2 2) / q 2 1 * (⟪x 2 - x 6, V⟫ - ⟪g 0, x 2 - x 6⟫ * ⟪x 0 - x 6, V⟫) < 0 :=
    mul_neg_of_pos_of_neg (div_pos (sub_pos.2 es) s0) (by linarith [mul_nonneg m0 P0.le])
  linarith

theorem _root_.MinimalityExtra.exchangeAcrossTheWrongSign : ExchangeAcrossTheWrongSign := by
  intro x q faces hq B hN i j k hij hjk hik G hG m0 V hV D
  obtain ⟨t', f', g', H'⟩ := exists_solid (nine_of_ten faces) hq
  have hK : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) (g' j) := by
    fin_cases j
    exacts [H'.g0, H'.g1, H'.g2]
  obtain ⟨t, f, g, H, ⟨c, c0, eG⟩, -⟩ := solid_with (nine_of_ten faces) hq i hG j hK hij
  have P0 := heightAtDirectedCornerOfNotLocally x q faces hq B hN k i j hik.symm hij hjk.symm
  obtain ⟨m, hm⟩ := faces {3, 4, 5} (by decide)
  have ac := fun a b (h : a ≠ b) (k : Fin 3) (ha : a ≠ k) (hb : b ≠ k) => no_acute_perm h hb ha H hm hN B
  refine exchange_solid (H.perm hij hjk hik) (below_perm hij hjk hik B) ?_ hV (by rw [hV]; exact P0) (ac k i hik.symm j hjk.symm hij) (ac k j hjk.symm i hik.symm hij.symm) D
  change 0 ≤ ⟪g i, ![x 0, x 1, x 2] k - x 6⟫
  rw [eG, real_inner_smul_left]; exact mul_nonneg c0.le m0

theorem _root_.MinimalityExtra.locallyOneSignAndTwoLevelHeights : LocallyOneSignAndTwoLevelHeights := by
  intro x q faces hq B i j k hij hjk hik de F G K hF hG hK m0 N0 V hV J D XQ y0 yQ
  by_contra hN
  have ex := exchangeAcrossTheWrongSign x q faces hq B hN i j k hij hjk hik F hF m0 V hV D
  have diff : ∀ a b : ℝ³, ⟪a - b, V⟫ = ⟪a - x 6, V⟫ - ⟪b - x 6, V⟫ := fun a b => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
  rw [diff] at ex XQ yQ
  exact hN (shearInThePentagonForOneWrongSign x q (nine_of_ten faces) hq i j k hij hjk hik (B i k hik) (B j k hjk) de G K hG hK N0 V hV J (by linarith) y0 (by linarith) (by linarith))

end MinimalityExtra.ShearInThePentagon
