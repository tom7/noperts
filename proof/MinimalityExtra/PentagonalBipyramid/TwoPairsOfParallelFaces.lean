module

public import MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
public import MinimalityExtra.LargeCoordinates

/-!
# Two pairs of parallel faces

`locallyRupert_tie`: `b = 1`, `J + c = 1` and `m = b`, `c + k = 1` make `045` parallel to `236` and `046` parallel to `235`.
If `a > 1`, then the solid is locally Rupert. Eight views give the rows: the shadow is one of the quadrilaterals
`0 5 3 6`, `4 5 2 6` or one of the pentagons `0 4 3 2 5`, `0 1 2 3 4`. For `a (1 - J) > 1` two earlier tests finish.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces

open MinimalityExtra MinimalityExtra.PentagonalBipyramid
open MinimalityExtra.TipPiercing (Side orient)
open MinimalityExtra.LargeCoordinates (row4 row5 det_lin)
open MinimalityExtra.FiveWrongOrders (Loc)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## Outlines of either orientation -/

/-- An edge between the visible face `F` and the hidden face `G`. The sign `Δ` says which way around the outline goes. -/
def EdgeSide (x : Fin 7 → ℝ³) (u v : ℝ³) (Δ : ℝ) (m n : Fin 7) : Prop :=
  ∃ (F G : ℝ³) (S S' : Finset (Fin 7)), IsOuterNormal x S F ∧ IsOuterNormal x S' G ∧ S ∩ S' = {m, n} ∧ 0 < Δ * det3 F G (x n - x m) ∧
    (0 < ⟪F, u⟫ ∨ ⟪F, u⟫ = 0 ∧ 0 < ⟪F, v⟫) ∧ (⟪G, u⟫ < 0 ∨ ⟪G, u⟫ = 0 ∧ ⟪G, v⟫ < 0)

theorem EdgeSide.pos {u v : ℝ³} {Δ : ℝ} {m n : Fin 7} (h : EdgeSide x u v Δ m n) (D : Δ < 0) : Side x u v n m := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := h
  refine ⟨F, G, S, S', hF, hG, by rw [hS, Finset.pair_comm], ?_, h1, h2⟩
  have e : det3 F G (x m - x n) = -det3 F G (x n - x m) := by simp only [det3, PiLp.sub_apply]; ring
  rw [e]
  exact neg_pos.2 (neg_of_mul_pos_right hd D.le)

theorem EdgeSide.side {u v : ℝ³} {Δ : ℝ} {m n : Fin 7} (h : EdgeSide x u v Δ m n) (D : 0 < Δ) : Side x u v m n := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := h
  exact ⟨F, G, S, S', hF, hG, hS, pos_of_mul_pos_right hd D.le, h1, h2⟩

theorem det3_reverse (a b c y : ℝ³) : det3 (b - c) (a - b) y = -det3 (b - a) (c - b) y := by
  simp only [det3, PiLp.sub_apply]; ring

theorem quad_of_edges {u v y : ℝ³} {Δ : ℝ} (D : Δ ≠ 0) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {i j k l : Fin 7} (hn : Function.Injective ![i, j, k, l])
    (h1 : EdgeSide x u v Δ i j) (h2 : EdgeSide x u v Δ j k) (h3 : EdgeSide x u v Δ k l) (h4 : EdgeSide x u v Δ l i)
    (t1 : 0 ≤ Δ * det3 (x j - x i) (x k - x j) y) (t2 : 0 ≤ Δ * det3 (x k - x j) (x l - x k) y)
    (t3 : 0 ≤ Δ * det3 (x l - x k) (x i - x l) y) (t4 : 0 ≤ Δ * det3 (x i - x l) (x j - x i) y) : 0 ≤ ⟪u, y⟫ := by
  rcases D.lt_or_gt with D | D
  · have rev : ∀ a b c : Fin 7, 0 ≤ Δ * det3 (x b - x a) (x c - x b) y → 0 ≤ det3 (x b - x c) (x a - x b) y := fun a b c h => by
      rw [det3_reverse]
      exact neg_nonneg.2 (nonpos_of_mul_nonneg_right h D)
    have hn' : Function.Injective ![l, k, j, i] := by
      have e : ![l, k, j, i] = ![i, j, k, l] ∘ Fin.rev := by ext n; fin_cases n <;> rfl
      rw [e]; exact hn.comp Fin.rev_injective
    exact row4 hn' (h3.pos D) (h2.pos D) (h1.pos D) (h4.pos D) (rev j k l t2) (rev i j k t1) (rev l i j t4) (rev k l i t3) hN
  · have f : ∀ {a : ℝ}, 0 ≤ Δ * a → 0 ≤ a := fun h => nonneg_of_mul_nonneg_right h D
    exact row4 hn (h1.side D) (h2.side D) (h3.side D) (h4.side D) (f t1) (f t2) (f t3) (f t4) hN

theorem pentagon_of_edges {u v y : ℝ³} {Δ : ℝ} (D : Δ ≠ 0) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {i j k l n : Fin 7} (hn : Function.Injective ![i, j, k, l, n])
    (h1 : EdgeSide x u v Δ i j) (h2 : EdgeSide x u v Δ j k) (h3 : EdgeSide x u v Δ k l) (h4 : EdgeSide x u v Δ l n) (h5 : EdgeSide x u v Δ n i)
    (t1 : 0 ≤ Δ * det3 (x j - x i) (x k - x j) y) (t2 : 0 ≤ Δ * det3 (x k - x j) (x l - x k) y)
    (t3 : 0 ≤ Δ * det3 (x l - x k) (x n - x l) y) (t4 : 0 ≤ Δ * det3 (x n - x l) (x i - x n) y)
    (t5 : 0 ≤ Δ * det3 (x i - x n) (x j - x i) y) : 0 ≤ ⟪u, y⟫ := by
  rcases D.lt_or_gt with D | D
  · have rev : ∀ a b c : Fin 7, 0 ≤ Δ * det3 (x b - x a) (x c - x b) y → 0 ≤ det3 (x b - x c) (x a - x b) y := fun a b c h => by
      rw [det3_reverse]
      exact neg_nonneg.2 (nonpos_of_mul_nonneg_right h D)
    have hn' : Function.Injective ![n, l, k, j, i] := by
      have e : ![n, l, k, j, i] = ![i, j, k, l, n] ∘ Fin.rev := by ext m; fin_cases m <;> rfl
      rw [e]; exact hn.comp Fin.rev_injective
    exact row5 hn' (h4.pos D) (h3.pos D) (h2.pos D) (h1.pos D) (h5.pos D) (rev k l n t3) (rev j k l t2) (rev i j k t1) (rev n i j t5) (rev l n i t4) hN
  · have f : ∀ {a : ℝ}, 0 ≤ Δ * a → 0 ≤ a := fun h => nonneg_of_mul_nonneg_right h D
    exact row5 hn (h1.side D) (h2.side D) (h3.side D) (h4.side D) (h5.side D) (f t1) (f t2) (f t3) (f t4) (f t5) hN

/-! ## Coordinates from the vertex `3` -/

/-- The vector with the coordinates `t` in the basis `x 5 - x 3`, `x 4 - x 3`, `x 6 - x 3`. -/
def vec (x : Fin 7 → ℝ³) (t : ℝ × ℝ × ℝ) : ℝ³ := t.1 • (x 5 - x 3) + t.2.1 • (x 4 - x 3) + t.2.2 • (x 6 - x 3)

/-- The determinant of three coordinate vectors. -/
def cdet (s t r : ℝ × ℝ × ℝ) : ℝ :=
  s.1 * (t.2.1 * r.2.2 - t.2.2 * r.2.1) - s.2.1 * (t.1 * r.2.2 - t.2.2 * r.1) + s.2.2 * (t.1 * r.2.1 - t.2.1 * r.1)

theorem det_vec (s t r : ℝ × ℝ × ℝ) : det3 (vec x s) (vec x t) (vec x r) = cdet s t r * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) :=
  det_lin _ _ _ _ _ _ _ _ _ _ _ _

theorem vec_sub (s t : ℝ × ℝ × ℝ) : vec x s - vec x t = vec x (s - t) := by
  simp only [vec, Prod.fst_sub, Prod.snd_sub]; module

theorem turn_of_coords {q : Fin 7 → ℝ × ℝ × ℝ} (hq : ∀ i, x i - x 3 = vec x (q i)) {i j k : Fin 7} {z : ℝ × ℝ × ℝ} (h : 0 ≤ cdet (q j - q i) (q k - q j) z) :
    0 ≤ det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * det3 (x j - x i) (x k - x j) (vec x z) := by
  have e : ∀ a b, x a - x b = vec x (q a - q b) := fun a b => by rw [← vec_sub, ← hq, ← hq]; abel
  rw [e j i, e k j, det_vec]
  have := mul_nonneg h (sq_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))
  linarith

/-- The values of an outer normal in coordinates: a positive multiple of the form `c`. -/
def Form (x : Fin 7 → ℝ³) (n : ℝ³) (c : ℝ × ℝ × ℝ) : Prop :=
  ∃ l : ℝ, 0 < l ∧ ∀ t : ℝ × ℝ × ℝ, ⟪n, vec x t⟫ = l * (c.1 * t.1 + c.2.1 * t.2.1 + c.2.2 * t.2.2)

theorem form_of {n : ℝ³} {c : ℝ × ℝ × ℝ} {l : ℝ} (l0 : 0 < l) (h1 : ⟪n, x 5 - x 3⟫ = l * c.1) (h2 : ⟪n, x 4 - x 3⟫ = l * c.2.1) (h3 : ⟪n, x 6 - x 3⟫ = l * c.2.2) :
    Form x n c := by
  refine ⟨l, l0, fun t => ?_⟩
  simp only [vec, inner_add_right, real_inner_smul_right, h1, h2, h3]; ring

theorem edge_of_forms {q : Fin 7 → ℝ × ℝ × ℝ} (hq : ∀ i, x i - x 3 = vec x (q i)) {F G : ℝ³} {S S' : Finset (Fin 7)} {cF cG u v : ℝ × ℝ × ℝ}
    (hF : IsOuterNormal x S F) (hG : IsOuterNormal x S' G) (fF : Form x F cF) (fG : Form x G cG) {m n f g : Fin 7}
    (D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) (ori : 0 < cdet (q g - q m) (q f - q m) (q n - q m))
    (vis : 0 < cF.1 * u.1 + cF.2.1 * u.2.1 + cF.2.2 * u.2.2 ∨
      cF.1 * u.1 + cF.2.1 * u.2.1 + cF.2.2 * u.2.2 = 0 ∧ 0 < cF.1 * v.1 + cF.2.1 * v.2.1 + cF.2.2 * v.2.2)
    (hid : cG.1 * u.1 + cG.2.1 * u.2.1 + cG.2.2 * u.2.2 < 0 ∨
      cG.1 * u.1 + cG.2.1 * u.2.1 + cG.2.2 * u.2.2 = 0 ∧ cG.1 * v.1 + cG.2.1 * v.2.1 + cG.2.2 * v.2.2 < 0)
    (hS : S ∩ S' = {m, n} := by decide) (mf : f ∈ S ∧ f ∉ S' ∧ g ∈ S' ∧ g ∉ S ∧ m ∈ S ∧ m ∈ S' ∧ n ∈ S ∧ n ∈ S' := by decide) :
    EdgeSide x (vec x u) (vec x v) (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)) m n := by
  set Δ := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hΔ
  obtain ⟨fS, fS', gS', gS, mS, mS', nS, nS'⟩ := mf
  refine ⟨F, G, S, S', hF, hG, hS, ?_, ?_, ?_⟩
  · have e : ∀ a b, x a - x b = vec x (q a - q b) := fun a b => by rw [← vec_sub, ← hq, ← hq]; abel
    have Fe : ⟪Δ • F, x n - x m⟫ = 0 := by rw [real_inner_smul_left, TipPiercing.inner_eq hF mS nS, mul_zero]
    have h := orient (F := Δ • F) (G := G) (e := x n - x m) (p := x g - x m) (q := x f - x m) Fe (TipPiercing.inner_eq hG mS' nS') (by
      rw [real_inner_smul_left, real_inner_smul_left, TipPiercing.inner_eq hF mS fS, TipPiercing.inner_eq hG mS' gS', mul_zero, sub_zero,
        e g m, e f m, e n m, det_vec, ← hΔ]
      rw [← e g m, ← e f m]
      have a1 := TipPiercing.inner_lt hF mS gS
      have a2 := TipPiercing.inner_lt hG mS' fS'
      have := mul_pos (mul_pos_of_neg_of_neg a1 a2) (mul_pos ori (mul_self_pos.2 D))
      linarith)
    have : det3 (Δ • F) G (x n - x m) = Δ * det3 F G (x n - x m) := by
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rwa [this] at h
  · obtain ⟨l, l0, h⟩ := fF
    rw [h, h]
    exact vis.imp (mul_pos l0) fun a => ⟨by rw [a.1, mul_zero], mul_pos l0 a.2⟩
  · obtain ⟨l, l0, h⟩ := fG
    rw [h, h]
    exact hid.imp (mul_neg_of_pos_of_neg l0) fun a => ⟨by rw [a.1, mul_zero], mul_neg_of_pos_of_neg l0 a.2⟩

/-! ## The tie `b = m = 1`, `J + c = 1`, `c + k = 1` -/

/-- The vertices in coordinates; `t = 1 / a`. -/
def tieCoords (J i d f t : ℝ) : Fin 7 → ℝ × ℝ × ℝ := ![(J, 1 - J, J), (i, -d, f), (t, -t, t), (0, 0, 0), (0, 1, 0), (1, 0, 0), (0, 0, 1)]

/-- What the rows need: the numbers of a tie. -/
structure Tie (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a i d f J H s0 s1 : ℝ) : Prop where
  R : StoppedWall.Ring x U V a 1 1 i d f J (1 - J) J
  a1 : 1 < a
  i0 : 0 < i
  d0 : 0 < d
  di : d < i
  iJ : i < J
  J1 : J < 1
  df : d < f
  s00 : 0 < s0
  s01 : s0 < 1
  s10 : 0 < s1
  s11 : s1 < 1
  R1 : 1 - J < (1 - J) * s1 + J
  H0 : 0 < H
  H1 : H < 1
  e1 : J * H + (1 - J) * s0 + J = 1
  e2 : i * H - d * s0 + f = 1
  es : s1 * ((1 - J) * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * J
  V0g : 0 < ⟪V 0, x 6 - x 3⟫
  V0e : ⟪V 0, x 4 - x 3⟫ = s0 * ⟪V 0, x 6 - x 3⟫
  V0p : ⟪V 0, x 5 - x 3⟫ = H * ⟪V 0, x 6 - x 3⟫
  U0g : 0 < ⟪U 0, x 6 - x 3⟫
  U0e : ⟪U 0, x 4 - x 3⟫ = s1 * ⟪U 0, x 6 - x 3⟫

namespace Tie

variable {a i d f J H s0 s1 : ℝ} (T : Tie x U V a i d f J H s0 s1)
include T

theorem coords (j : Fin 7) : x j - x 3 = vec x (tieCoords J i d f a⁻¹ j) := by
  have a0 : a ≠ 0 := (zero_lt_one.trans T.a1).ne'
  have hC : x 2 - x 3 = a⁻¹ • (x 5 - x 3) - a⁻¹ • (x 4 - x 3) + a⁻¹ • (x 6 - x 3) := by
    have h := T.R.hm
    rw [one_smul, one_smul] at h
    rw [h, ← smul_sub, ← smul_add, eq_inv_smul_iff₀ a0]; module
  fin_cases j <;> simp [tieCoords, vec]
  · exact T.R.hA
  · rw [T.R.hB]; module
  · rw [hC]; module

theorem det0 : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := T.R.pos.2.2.2.2.2.2.2

theorem ring : (⟨a, 1, 1, i, d, f, J, 1 - J, J, H, s0, s1⟩ : Nums).Ring x U V := T.R

theorem fU0 : Form x (U 0) ((1 - J) * s1 + J, (1 - J) * s1, 1 - J) := by
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have p : ⟪U 0, x 5 - x 3⟫ = ⟪U 0, x 0 - x 3⟫ := face_eq T.R.a0 5 0
  have e := (T.R.ev (U 0)).2.1
  rw [← p, T.U0e] at e
  refine form_of (l := ⟪U 0, x 6 - x 3⟫ / (1 - J)) (div_pos T.U0g j0) ?_ ?_ ?_
  · rw [div_mul_eq_mul_div, eq_div_iff j0.ne']; linear_combination e
  · rw [T.U0e]; field_simp
  · field_simp

theorem fV0 : Form x (V 0) (H, s0, 1) :=
  form_of T.V0g (by rw [T.V0p, mul_comm]) (by rw [T.V0e, mul_comm]) (by rw [mul_one])

theorem fU1 : Form x (U 1) (f - d, (1 - i - d * (a - 1)) - (a - 1) * (f - d), 1 - i - d * (a - 1)) := by
  obtain ⟨p, C, -⟩ := vals125 T.ring
  have fd : 0 < f - d := sub_pos.2 T.df
  have e1 := (T.R.ev (U 1)).1
  have e3 := (T.R.ev (U 1)).2.2
  have B : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := face_eq T.R.a1 1 5
  rw [C] at e1
  rw [B] at e3
  have eg : ⟪U 1, x 6 - x 3⟫ * (f - d) = ⟪U 1, x 5 - x 3⟫ * (1 - i - d * (a - 1)) := by linear_combination -e3 - d * e1
  refine form_of (l := ⟪U 1, x 5 - x 3⟫ / (f - d)) (div_pos p fd) ?_ ?_ ?_
  · dsimp only; field_simp
  · dsimp only; rw [div_mul_eq_mul_div, eq_div_iff fd.ne']; linear_combination -(f - d) * e1 + eg
  · dsimp only; rw [div_mul_eq_mul_div, eq_div_iff fd.ne']; linear_combination eg

theorem fV1 : Form x (V 1) (1 - f - d * (a - 1), 1 - f - d * (a - 1) + (1 - a) * (i - d), i - d) := by
  obtain ⟨g, C, -⟩ := vals126 T.ring
  have id0 : 0 < i - d := sub_pos.2 T.di
  have e1 := (T.R.ev (V 1)).1
  have e3 := (T.R.ev (V 1)).2.2
  have B : ⟪V 1, x 1 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ := face_eq T.R.b1 1 6
  rw [C] at e1
  rw [B] at e3
  have ep : ⟪V 1, x 5 - x 3⟫ * (i - d) = ⟪V 1, x 6 - x 3⟫ * (1 - f - d * (a - 1)) := by linear_combination -e3 - d * e1
  refine form_of (l := ⟪V 1, x 6 - x 3⟫ / (i - d)) (div_pos g id0) ?_ ?_ ?_
  · dsimp only; rw [div_mul_eq_mul_div, eq_div_iff id0.ne']; linear_combination ep
  · dsimp only; rw [div_mul_eq_mul_div, eq_div_iff id0.ne']; linear_combination -(i - d) * e1 + ep
  · dsimp only; field_simp

theorem nV1 : 1 - f - d * (a - 1) < i - d := by
  obtain ⟨l, l0, h⟩ := T.fV1
  have s := face_lt T.R.b1 5 6
  have h1 := h (1, 0, -1)
  have e : vec x (1, 0, -1) = (x 5 - x 3) - (x 6 - x 3) := by simp [vec]
  rw [e, inner_sub_right] at h1
  have := neg_of_mul_neg_right (a := l) (h1 ▸ sub_neg.2 s) l0.le
  dsimp only at this
  linarith

theorem nU1 : 1 - i - d * (a - 1) < f - d := by
  obtain ⟨l, l0, h⟩ := T.fU1
  have s := face_lt T.R.a1 6 5
  have h1 := h (-1, 0, 1)
  have e : vec x (-1, 0, 1) = (x 6 - x 3) - (x 5 - x 3) := by simp [vec]
  rw [e, inner_sub_right] at h1
  have := neg_of_mul_neg_right (a := l) (h1 ▸ sub_neg.2 s) l0.le
  dsimp only at this
  linarith

theorem fU2 : Form x (U 2) (0, -1, -1) := by
  obtain ⟨e, p, m⟩ := vals235 T.ring
  dsimp only at m
  rw [one_mul, one_mul] at m
  refine form_of (l := -⟪U 2, x 4 - x 3⟫) (neg_pos.2 e) ?_ ?_ ?_
  · rw [p]; simp
  · simp
  · rw [← m]; simp

theorem fV2 : Form x (V 2) (-1, -1, 0) := by
  have g : ⟪V 2, x 6 - x 3⟫ = 0 := by simpa using face_eq T.R.b2 6 3
  have C : ⟪V 2, x 2 - x 3⟫ = 0 := by simpa using face_eq T.R.b2 2 3
  have e : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt T.R.b2 4 3
  have h := (T.R.ev (V 2)).1
  rw [g, C] at h
  refine form_of (l := -⟪V 2, x 4 - x 3⟫) (neg_pos.2 e) ?_ ?_ ?_
  · dsimp only; linear_combination h
  · simp
  · rw [g]; simp

theorem fU3 : Form x (U 3) (0, 0, -1) := by
  have p : ⟪U 3, x 5 - x 3⟫ = 0 := by simpa using face_eq T.R.a3 5 3
  have e : ⟪U 3, x 4 - x 3⟫ = 0 := by simpa using face_eq T.R.a3 4 3
  have g : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt T.R.a3 6 3
  refine form_of (l := -⟪U 3, x 6 - x 3⟫) (neg_pos.2 g) ?_ ?_ ?_
  · rw [p]; simp
  · rw [e]; simp
  · simp

theorem fV3 : Form x (V 3) (-1, 0, 0) := by
  have g : ⟪V 3, x 6 - x 3⟫ = 0 := by simpa using face_eq T.R.b3 6 3
  have e : ⟪V 3, x 4 - x 3⟫ = 0 := by simpa using face_eq T.R.b3 4 3
  have A : ⟪V 3, x 0 - x 3⟫ < 0 := by simpa using face_lt T.R.b3 0 3
  have h := (T.R.ev (V 3)).2.1
  rw [g, e, mul_zero, mul_zero, add_zero, add_zero] at h
  have p : ⟪V 3, x 5 - x 3⟫ < 0 := neg_of_mul_neg_right (h ▸ A) (T.i0.trans T.iJ).le
  refine form_of (l := -⟪V 3, x 5 - x 3⟫) (neg_pos.2 p) ?_ ?_ ?_
  · simp
  · rw [e]; simp
  · rw [g]; simp

theorem fU4 : Form x (U 4) (1, 1, 0) := by
  obtain ⟨p, e, g⟩ := vals045 T.ring
  have g0 : ⟪U 4, x 6 - x 3⟫ = 0 := by
    have J0 : 0 < J := T.i0.trans T.iJ
    rw [show 1 - J - (1 - J) = 0 by ring, zero_mul] at g
    exact (mul_eq_zero.1 g).resolve_left J0.ne'
  refine form_of (l := ⟪U 4, x 5 - x 3⟫) p ?_ ?_ ?_
  · rw [mul_one]
  · rw [e, mul_one]
  · rw [g0, mul_zero]

theorem fV4 : Form x (V 4) (0, 1, 1) := by
  obtain ⟨g, e, p⟩ := vals046 T.ring
  have J0 : 0 < J := T.i0.trans T.iJ
  have p0 : ⟪V 4, x 5 - x 3⟫ = 0 := by
    rw [show 1 - (1 - J) - J = 0 by ring, zero_mul] at p
    exact (mul_eq_zero.1 p).resolve_left J0.ne'
  refine form_of (l := ⟪V 4, x 6 - x 3⟫) g ?_ ?_ ?_
  · rw [p0, mul_zero]
  · rw [e, mul_one]
  · rw [mul_one]

theorem f1d : 0 < 1 + d - f := by
  have h1 := mul_pos T.d0 (sub_pos.2 T.s01)
  have h2 := mul_pos T.i0 T.H0
  linarith [T.e2]

theorem t01 : 0 < a⁻¹ ∧ a⁻¹ < 1 := ⟨inv_pos.2 (zero_lt_one.trans T.a1), inv_lt_one_of_one_lt₀ T.a1⟩

/-- The outline `APDQ` near the view `p - e`. -/
theorem row1 (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (p : s0 ≤ H) : 0 ≤ ⟪vec x (1, -1, 0), vec x (-J, -(1 - J), 1 - J)⟫ := by
  have q := T.coords
  have f1d := T.f1d
  have D := T.det0
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i0 := T.i0
  have d0 := T.d0
  have df := T.df
  have iJ := T.iJ
  have di := T.di
  obtain ⟨t0, t1⟩ := T.t01
  generalize a⁻¹ = t at t0 t1 q ⊢
  have s0p : 0 < 1 - s0 := sub_pos.2 T.s01
  refine quad_of_edges (v := vec x (1, -1 - (1 - s0), 1)) D hN (i := 6) (j := 3) (k := 5) (l := 0) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine edge_of_forms q T.R.b2 T.R.b3 T.fV2 T.fV3 (f := 2) (g := 4) D ?_ (.inr ⟨by norm_num, by norm_num; linarith⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a2 T.R.a3 T.fU2 T.fU3 (f := 2) (g := 4) D ?_ (.inl (by norm_num)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a0 T.R.a4 T.fU0 T.fU4 (f := 1) (g := 4) D ?_ (.inl (by norm_num; linarith)) (.inr ⟨by norm_num, by norm_num; linarith⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.b0 T.R.b4 T.fV0 T.fV4 (f := 1) (g := 4) D ?_ ?_ (.inl (by norm_num))
    · simp [tieCoords, cdet]; nlinarith
    · rcases p.lt_or_eq with p | p
      · exact .inl (by norm_num; linarith)
      · refine .inr ⟨by norm_num; linarith, ?_⟩
        have := mul_pos T.s00 s0p
        norm_num; nlinarith [mul_self_nonneg (s0 - 1)]
  all_goals refine turn_of_coords q ?_
  all_goals simp [tieCoords, cdet]; nlinarith

/-- The outline `AEDCP` near the view `g - e`. -/
theorem row2 (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪vec x (0, -1, 1), vec x (J - 1, 1 - J, J)⟫ := by
  have q := T.coords
  have D := T.det0
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i0 := T.i0
  have d0 := T.d0
  have df := T.df
  have iJ := T.iJ
  have di := T.di
  have a1 : 0 < a - 1 := sub_pos.2 T.a1
  have fd : 0 < f - d := sub_pos.2 T.df
  obtain ⟨t0, t1⟩ := T.t01
  generalize a⁻¹ = t at t0 t1 q ⊢
  have s1p : 0 < 1 - s1 := sub_pos.2 T.s11
  refine pentagon_of_edges (v := vec x (-1, 1, 0)) D hN (i := 0) (j := 4) (k := 3) (l := 2) (n := 5) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine edge_of_forms q T.R.b4 T.R.a4 T.fV4 T.fU4 (f := 6) (g := 5) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.b3 T.R.a3 T.fV3 T.fU3 (f := 6) (g := 5) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]
  · refine edge_of_forms q T.R.b2 T.R.a2 T.fV2 T.fU2 (f := 6) (g := 5) D ?_ (.inl (by norm_num)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a1 T.R.a2 T.fU1 T.fU2 (f := 1) (g := 3) D ?_ (.inl (by norm_num; nlinarith [mul_pos a1 fd])) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a0 T.R.a4 T.fU0 T.fU4 (f := 1) (g := 4) D ?_ (.inl (by norm_num; nlinarith [mul_pos j0 s1p])) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  all_goals refine turn_of_coords q ?_
  all_goals simp [tieCoords, cdet]; nlinarith

/-- The pentagon near the view `p - B`. -/
theorem row3 (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (fi : i < f) : 0 ≤ ⟪vec x (1 - i, d, -f), vec x (1, -1, 1)⟫ := by
  have q := T.coords
  have D := T.det0
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i0 := T.i0
  have d0 := T.d0
  have df := T.df
  have iJ := T.iJ
  have di := T.di
  have i1 : 0 < 1 - i := sub_pos.2 (T.iJ.trans T.J1)
  have fd : 0 < f - d := sub_pos.2 T.df
  have H1 := T.H1
  have nV := T.nV1
  have f0 : 0 < f := T.d0.trans T.df
  have es1 : 0 < (1 - J) * f - (1 - i) * J := by
    rw [← T.es]
    exact mul_pos T.s10 (add_pos (mul_pos j0 i1) (mul_pos d0 j0))
  have hk : 0 < d - a⁻¹ * (1 + 2 * d - i - f) := by
    have a0 : 0 < a := zero_lt_one.trans T.a1
    have e : d - a⁻¹ * (1 + 2 * d - i - f) = a⁻¹ * (f - d - (1 - i - d * (a - 1))) := by
      have := a0.ne'
      field_simp
      ring
    rw [e]
    exact mul_pos (inv_pos.2 a0) (sub_pos.2 T.nU1)
  obtain ⟨t0, t1⟩ := T.t01
  generalize a⁻¹ = t at t0 t1 q hk ⊢
  have u0 : ((1 - J) * s1 + J) * (1 - i) + (1 - J) * s1 * d + (1 - J) * -f = 0 := by linear_combination T.es
  have v0 : H * (1 - i) + s0 * d + 1 * -f = H - 1 := by linear_combination -T.e2
  have u1 : (f - d) * (1 - i) + (1 - i - d * (a - 1) - (a - 1) * (f - d)) * d + (1 - i - d * (a - 1)) * -f = 0 := by ring
  have v1 : (1 - f - d * (a - 1)) * (1 - i) + (1 - f - d * (a - 1) + (1 - a) * (i - d)) * d + (i - d) * -f = 1 - f - d * (a - 1) - (i - d) := by ring
  refine pentagon_of_edges (v := vec x (1, 0, 0)) D hN (i := 0) (j := 1) (k := 2) (l := 3) (n := 4) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine edge_of_forms q T.R.a0 T.R.b0 T.fU0 T.fV0 (f := 5) (g := 6) D ?_
      (.inr ⟨u0, by dsimp only; nlinarith [mul_pos j0 T.s10]⟩) (.inl (by dsimp only; rw [v0]; linarith))
    simp [tieCoords, cdet]; nlinarith [mul_pos (show 0 < 1 - i + d by linarith) (sub_pos.2 T.R1)]
  · refine edge_of_forms q T.R.a1 T.R.b1 T.fU1 T.fV1 (f := 5) (g := 6) D ?_
      (.inr ⟨u1, by dsimp only; linarith⟩) (.inl (by dsimp only; rw [v1]; linarith))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a2 T.R.b2 T.fU2 T.fV2 (f := 5) (g := 6) D ?_ (.inl (by dsimp only; linarith)) (.inl (by dsimp only; linarith))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a3 T.R.b3 T.fU3 T.fV3 (f := 5) (g := 6) D ?_ (.inl (by dsimp only; linarith)) (.inl (by dsimp only; linarith))
    simp [tieCoords, cdet]
  · refine edge_of_forms q T.R.a4 T.R.b4 T.fU4 T.fV4 (f := 5) (g := 6) D ?_ (.inl (by dsimp only; linarith)) (.inl (by dsimp only; linarith))
    simp [tieCoords, cdet]; nlinarith
  all_goals refine turn_of_coords q ?_
  all_goals simp [tieCoords, cdet]
  all_goals nlinarith

/-- The outline `APDQ` near the view `p - e + g`. -/
theorem row456 (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {z : ℝ × ℝ × ℝ} (hz : z = (1 - J, -(1 - J), -J) ∨ z = (-J, -(1 - J), 1 - J) ∨ z = (1, 0, 0)) :
    0 ≤ ⟪vec x (1, -1, 1), vec x z⟫ := by
  have q := T.coords
  have D := T.det0
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i0 := T.i0
  have d0 := T.d0
  have df := T.df
  have iJ := T.iJ
  have di := T.di
  have f1d := T.f1d
  have s0p : 0 < 1 - s0 := sub_pos.2 T.s01
  have H0 := T.H0
  obtain ⟨t0, t1⟩ := T.t01
  generalize a⁻¹ = t at t0 t1 q ⊢
  refine quad_of_edges (v := vec x (0, -1, 0)) D hN (i := 6) (j := 3) (k := 5) (l := 0) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine edge_of_forms q T.R.b2 T.R.b3 T.fV2 T.fV3 (f := 2) (g := 4) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a2 T.R.a3 T.fU2 T.fU3 (f := 2) (g := 4) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a0 T.R.a4 T.fU0 T.fU4 (f := 1) (g := 4) D ?_ (.inl (by dsimp only; linarith)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.b0 T.R.b4 T.fV0 T.fV4 (f := 1) (g := 4) D ?_ (.inl (by dsimp only; linarith)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  all_goals refine turn_of_coords q ?_
  all_goals rcases hz with rfl | rfl | rfl
  all_goals simp [tieCoords, cdet]
  all_goals nlinarith

/-- The outline `EPCQ` near the view `p - e + g`. -/
theorem row78 (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {z : ℝ × ℝ × ℝ} (hz : z = (1 - a⁻¹, a⁻¹, -a⁻¹) ∨ z = (-a⁻¹, a⁻¹, 1 - a⁻¹)) :
    0 ≤ ⟪vec x (1, -1, 1), vec x z⟫ := by
  have q := T.coords
  have D := T.det0
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i0 := T.i0
  have d0 := T.d0
  have df := T.df
  have iJ := T.iJ
  have di := T.di
  have a0 : 0 < a := zero_lt_one.trans T.a1
  have fd : 0 < f - d := sub_pos.2 T.df
  have id0 : 0 < i - d := sub_pos.2 T.di
  obtain ⟨t0, t1⟩ := T.t01
  generalize a⁻¹ = t at t0 t1 q hz ⊢
  have u1 : (f - d) * 1 + (1 - i - d * (a - 1) - (a - 1) * (f - d)) * -1 + (1 - i - d * (a - 1)) * 1 = a * (f - d) := by ring
  have v1 : (1 - f - d * (a - 1)) * 1 + (1 - f - d * (a - 1) + (1 - a) * (i - d)) * -1 + (i - d) * 1 = a * (i - d) := by ring
  refine quad_of_edges (v := vec x (0, 1, 0)) D hN (i := 6) (j := 2) (k := 5) (l := 4) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine edge_of_forms q T.R.b1 T.R.b2 T.fV1 T.fV2 (f := 1) (g := 3) D ?_ (.inl (by dsimp only; rw [v1]; exact mul_pos a0 id0)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a1 T.R.a2 T.fU1 T.fU2 (f := 1) (g := 3) D ?_ (.inl (by dsimp only; rw [u1]; exact mul_pos a0 fd)) (.inr ⟨by norm_num, by norm_num⟩)
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.a4 T.R.a3 T.fU4 T.fU3 (f := 0) (g := 3) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  · refine edge_of_forms q T.R.b4 T.R.b3 T.fV4 T.fV3 (f := 0) (g := 3) D ?_ (.inr ⟨by norm_num, by norm_num⟩) (.inl (by norm_num))
    simp [tieCoords, cdet]; nlinarith
  all_goals refine turn_of_coords q ?_
  all_goals rcases hz with rfl | rfl
  all_goals simp [tieCoords, cdet]; nlinarith

/-- The case `s0 ≤ H`, and the case `a (1 - J) ≤ 1`: the rows have no solution. -/
theorem contra (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h : s0 ≤ H ∨ a * (1 - J) ≤ 1) : False := by
  have J0 : 0 < J := T.i0.trans T.iJ
  have j0 : 0 < 1 - J := sub_pos.2 T.J1
  have i1 : 0 < 1 - i := sub_pos.2 (T.iJ.trans T.J1)
  have d0 := T.d0
  have p0 : 0 < 1 - s0 := sub_pos.2 T.s01
  have p1 : 0 < s0 := T.s00
  have H0 := T.H0
  have H1 := T.H1
  have eH : J * H = (1 - J) * (1 - s0) := by linear_combination T.e1
  have ef : f = 1 + d * s0 - i * H := by linear_combination T.e2
  have pJ : (1 - J) * (1 - s0) < J := by
    have := mul_lt_mul_of_pos_left H1 J0
    linarith
  have iH : i * H < i := by simpa using mul_lt_mul_of_pos_left H1 T.i0
  have iHJ : i + i * H < 1 := by
    have h1 : i * (1 + H) < J * (1 + H) := mul_lt_mul_of_pos_right T.iJ (by linarith)
    have h2 : (1 - J) * (1 - s0) < (1 - J) * 1 := mul_lt_mul_of_pos_left (by linarith) j0
    linarith
  have ds : 0 < d * s0 := mul_pos d0 p1
  have fi : i < f := by linarith
  have star : (1 + d - i - f) * (1 - J) < d * J := by
    have h1 : 1 + d - i - f < d * (1 - s0) := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 j0
    have h3 := mul_lt_mul_of_pos_left pJ d0
    linarith
  have W : 0 < ⟪vec x (1, -1, 1), vec x (1, -1, 1)⟫ := by
    refine real_inner_self_pos.2 fun h => T.det0 ?_
    have e : x 5 - x 3 = (x 4 - x 3) - (x 6 - x 3) := by
      rw [← sub_eq_zero, ← h]; simp [vec]; module
    rw [e]; simp only [det3, PiLp.sub_apply]; ring
  have r3 := T.row3 hN fi
  have r4 := T.row456 hN (.inl rfl)
  have r5 := T.row456 hN (.inr (.inl rfl))
  have r6 := T.row456 hN (.inr (.inr rfl))
  have r7 := T.row78 hN (.inl rfl)
  have r8 := T.row78 hN (.inr rfl)
  have r2 := T.row2 hN
  have r1 := T.row1 hN
  simp only [vec, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at r1 r2 r3 r4 r5 r6 r7 r8 W
  rw [real_inner_comm (x 5 - x 3) (x 4 - x 3), real_inner_comm (x 5 - x 3) (x 6 - x 3), real_inner_comm (x 4 - x 3) (x 6 - x 3)] at r1 r2 r3 r4 r5 r6 r7 r8 W
  generalize ⟪x 5 - x 3, x 5 - x 3⟫ = PP, ⟪x 5 - x 3, x 4 - x 3⟫ = PE, ⟪x 5 - x 3, x 6 - x 3⟫ = PG, ⟪x 4 - x 3, x 4 - x 3⟫ = EE,
    ⟪x 4 - x 3, x 6 - x 3⟫ = EG, ⟪x 6 - x 3, x 6 - x 3⟫ = GG at r1 r2 r3 r4 r5 r6 r7 r8 W
  by_cases p : s0 ≤ H
  · have r1 := r1 p
    have r12 := add_nonneg r1 r2
    rcases le_or_gt 0 (1 + d - i - f) with E | E
    · have sum := add_nonneg (add_nonneg (add_nonneg (mul_nonneg J0.le r3) (mul_nonneg i1.le r12)) (mul_nonneg (mul_nonneg J0.le d0.le) r5))
        (mul_nonneg (mul_nonneg J0.le E) r4)
      have neg := mul_pos (mul_pos J0 (sub_pos.2 star)) W
      linarith only [sum, neg]
    · have fd : 0 ≤ f - d := sub_nonneg.2 T.df.le
      have sum := add_nonneg (add_nonneg (add_nonneg (mul_nonneg J0.le r3) (mul_nonneg fd r12)) (mul_nonneg (mul_nonneg J0.le d0.le) r5))
        (mul_nonneg (mul_nonneg J0.le (neg_nonneg.2 E.le)) r6)
      have neg := mul_pos (mul_pos J0 (mul_pos d0 J0)) W
      linarith only [sum, neg]
  · have q := h.resolve_left p
    have a0 : 0 < a := zero_lt_one.trans T.a1
    have le : 1 - J - a⁻¹ ≤ 0 := by
      rw [sub_nonpos, le_inv_comm₀ j0 a0, ← one_div, le_div_iff₀ j0]; linarith
    have le' := mul_nonpos_of_nonpos_of_nonneg le W.le
    have z4 := le_antisymm (by linarith only [le', r8]) r4
    have z5 := le_antisymm (by linarith only [le', r7]) r5
    have neg := mul_pos (sub_pos.2 star) W
    linarith only [neg, r3, z4, z5, congrArg (fun y => (f - d) * y) z4, congrArg (fun y => (1 + d - i) * y) z5]

end Tie

/-- **The tie** `b = m = 1`, `J + c = 1`, `c + k = 1`, for either sign of `K`. -/
theorem locallyRupert_tie (R : N.Ring x U V) (L : N.Label) (a1 : 1 < N.a) (mb : N.m = N.b) (ck : N.c + N.k = 1) (b1 : N.b = 1)
    (Jc : N.J + N.c = 1) : Loc x := by
  intro A
  have m1 : N.m = 1 := mb.trans b1
  have c1 : N.c = 1 - N.J := by linarith
  have k1 : N.k = N.J := by linarith
  have s01 : N.s0 < 1 := s0_lt_one_of_faces R L
  have s00 : 0 < N.s0 := L.s10.trans L.s01
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have H0 : 0 < N.H := by
    have : 0 < N.J * N.H := by
      have h : N.J * N.H = N.c * (1 - N.s0) := by linear_combination L.e1 - ck
      exact h ▸ mul_pos L.c0 (sub_pos.2 s01)
    exact pos_of_mul_pos_right this J0.le
  by_contra hN
  have e1 : N.J * N.H + (1 - N.J) * N.s0 + N.J = 1 := by have := L.e1; rwa [c1, k1] at this
  have T : Tie (fun i => A (x i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (U i)) (fun i => LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) (V i))
      N.a N.i N.d N.f N.J N.H N.s0 N.s1 := by
    have W := R.map A
    obtain ⟨-, -, -⟩ := vals016 W L
    refine
      { R := by rw [b1, m1, c1, k1] at W; exact W
        a1 := a1, i0 := L.i0, d0 := L.d0, di := by simpa [b1] using L.di, iJ := L.iJ, J1 := L.J1
        df := by simpa [b1, m1] using L.L0
        s00 := s00, s01 := s01, s10 := L.s10, s11 := L.s11, R1 := by have := L.R1; rwa [c1, k1] at this, H0 := H0, H1 := L.H1, e1 := e1, e2 := L.e2
        es := by have := L.es; rwa [c1, k1] at this
        V0g := (vals016 W L).1, V0e := (vals016 W L).2.1, V0p := (vals016 W L).2.2
        U0g := (vals015 W L).1, U0e := (vals015 W L).2.1 }
  rcases le_or_gt N.s0 N.H with p | p
  · exact T.contra hN (.inl p)
  rcases le_or_gt (N.a * (1 - N.J)) 1 with q | q
  · exact T.contra hN (.inr q)
  -- below `s0 ≤ H` the face forms decide: a quadrilateral at a ring edge, or the short edge test
  have pJ : 1 - N.s0 < N.J := by
    have h := mul_lt_mul_of_pos_left p J0
    linarith
  have H1J : N.H < 1 - N.J := by
    have h := mul_lt_mul_of_pos_left pJ (sub_pos.2 L.J1)
    exact lt_of_mul_lt_mul_left (by linarith : N.J * N.H < N.J * (1 - N.J)) J0.le
  have E : 0 < N.i + N.f - 1 - N.d := by
    have h1 : N.d * (1 - N.s0) < N.i * N.J := lt_trans (mul_lt_mul_of_pos_left pJ L.d0)
      (mul_lt_mul_of_pos_right (by simpa [b1] using L.di) J0)
    have h2 : N.i * N.J < N.i * (1 - N.H) := mul_lt_mul_of_pos_left (by linarith) L.i0
    linarith [L.e2]
  rcases lt_or_ge (1 - N.i) (N.f * (N.a - 1)) with u | u
  · have v : 1 - N.f < N.i * (N.a - 1) := by
      by_contra v
      rw [not_lt] at v
      have i1 : N.i < 1 := L.iJ.trans L.J1
      obtain ⟨t, ht⟩ : ∃ t, N.i * t = 1 - N.f := ⟨_, mul_div_cancel₀ _ L.i0.ne'⟩
      have at1 : N.a - 1 ≤ t := le_of_mul_le_mul_left (by linarith) L.i0
      have t0 : 0 < t := lt_of_lt_of_le (sub_pos.2 a1) at1
      have tJ : t < 1 - N.J := by
        have h : t ≤ N.H - N.d * N.s0 / N.i := by
          refine le_of_eq (mul_left_cancel₀ L.i0.ne' ?_)
          have := L.i0.ne'
          field_simp
          linear_combination ht - L.e2
        have := div_pos (mul_pos L.d0 s00) L.i0
        linarith
      have f0 : 0 < N.f := L.f0
      have h1 : N.f * (N.a - 1) ≤ N.f * t := mul_le_mul_of_nonneg_left at1 f0.le
      have h2 : N.i * (1 + t) < 1 := by
        have h3 : N.i * (1 + t) < N.J * (1 + t) := mul_lt_mul_of_pos_right L.iJ (by linarith)
        have h4 : N.J * (1 + t) < N.J * (2 - N.J) := mul_lt_mul_of_pos_left (by linarith) J0
        linarith [mul_self_nonneg (1 - N.J)]
      have h5 := mul_pos (show 0 < 1 - t by linarith) (show 0 < 1 - N.i * (1 + t) by linarith)
      have e : N.f = 1 - N.i * t := by linarith
      rw [e] at h1 u
      linarith
    exact of_ringEdge (R.map A) L (by linarith) (by rw [m1, mul_one]; exact u) (by rw [m1]; exact v) (LinearEquiv.refl ℝ ℝ³) |> hN
  · obtain ⟨r, hr⟩ : ∃ r, (1 - N.J) * r = N.c * N.s1 + N.k := ⟨_, mul_div_cancel₀ _ (sub_pos.2 L.J1).ne'⟩
    have lt : r < N.a - N.m + N.b * N.s1 := by
      rw [m1, b1, one_mul]
      refine lt_of_mul_lt_mul_left (a := 1 - N.J) ?_ (sub_pos.2 L.J1).le
      rw [hr, c1, k1]; linarith
    have X : 0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) := by
      rw [b1, m1, show 1 - N.J - N.c = 0 by linarith]; simp
    have Y : 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b) := by rw [mb, sub_self, mul_zero, add_zero]; linarith
    have K : 0 < N.K := by
      have h1 : (1 - N.i) - N.d * (N.a - 1) ≥ (N.f - N.d) * (N.a - 1) := by linarith
      have h2 := mul_pos (show 0 < N.f - N.d by have := L.L0; rw [b1, m1] at this; linarith) (sub_pos.2 a1)
      rw [Nums.K, b1, one_mul]; linarith
    exact hN (of_shortEdge (R.map A) L K mb.le E Jc.ge b1.le X Y (by rw [m1, mul_one]; exact u) hr lt.le (.inr (.inr lt)) (LinearEquiv.refl ℝ ℝ³))

end MinimalityExtra.PentagonalBipyramid.TwoSeenApexFaces
