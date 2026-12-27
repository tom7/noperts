module

public import MinimalityExtra.ViewAlongAnApexEdge
public import MinimalityExtra.CentersOfABipyramid
public import MinimalityExtra.FiveWrongOrdersAlgebra

/-!
# Labels and coordinates for a bipyramid over a pentagon

- `Five`: A bipyramid with five balanced vertices, without the four views at each. `Five.rot`, `Five.swap`, `Five.mir`: The symmetries.
- `side_of`, `outline_2`, `outline_3`, `outline_4`: From the signs of the faces to an outline.
- `signs_4`, `signs_0`, `signs_1`: From an outline to the signs of all ten faces.
- `Ev`: The products of a normal with a view in coordinates, up to a positive factor.
- `Chart`, `Five.chart`: The coordinates with the origin `3`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FiveWrongOrders

open Minimality.TricappedViews (on off off' Side)
open EdgeViewOfABipyramid (rename)
open ViewAlongAnApexEdge (Strict same_height)
open CentersOfABipyramid (Bal Cen Num Lab τ τ_inj side_comp ev agree opposite cen_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {u v w n : ℝ³}

/-! ### Labels -/

/-- The letters of the solid: The next vertex is the first one. -/
def ς : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 5, 6]

/-- The other direction of the pentagon. `0` and `1` are exchanged. -/
def μ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 5, 6]

theorem ς_inj : Function.Injective ς := by decide
theorem μ_inj : Function.Injective μ := by decide

/-- A bipyramid with five balanced vertices, without the four views at each. -/
structure Five (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
  hU : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)
  hV : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)
  o1 : ∀ k : Fin 5, 0 < det3 (x 5 - x (Fin.castAdd 2 k)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k)) *
    det3 (x 5 - x (Fin.castAdd 2 k)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 k))
  o4 : ∀ k : Fin 5, 0 < det3 (x 5 - x (Fin.castAdd 2 k)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k)) *
    det3 (x 5 - x (Fin.castAdd 2 k)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 3)) - x (Fin.castAdd 2 k))
  n1 : ∀ k : Fin 5, ¬ Lab (U (k + 2)) (V (k + 2)) (V (k + 3)) (U (k + 4)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n2 : ∀ k : Fin 5, ¬ Lab (V (k + 2)) (U (k + 2)) (U (k + 3)) (V (k + 4)) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n3 : ∀ k : Fin 5, ¬ Lab (U (k + 2)) (V (k + 2)) (V (k + 1)) (U k) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))
  n4 : ∀ k : Fin 5, ¬ Lab (V (k + 2)) (U (k + 2)) (U (k + 1)) (V k) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))

theorem Five.rot (F : Five x U V) : Five (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) := by
  refine ⟨fun i => rename (F.hU (i + 1)) ς (by clear * -; revert i; decide +kernel), fun i => rename (F.hV (i + 1)) ς (by clear * -; revert i; decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro k <;> fin_cases k
  exacts [F.o1 1, F.o1 2, F.o1 3, F.o1 4, F.o1 0, F.o4 1, F.o4 2, F.o4 3, F.o4 4, F.o4 0, F.n1 1, F.n1 2, F.n1 3, F.n1 4, F.n1 0, F.n2 1, F.n2 2, F.n2 3, F.n2 4, F.n2 0,
    F.n3 1, F.n3 2, F.n3 3, F.n3 4, F.n3 0, F.n4 1, F.n4 2, F.n4 3, F.n4 4, F.n4 0]

theorem Five.swap (F : Five x U V) : Five (fun i => x (τ i)) V U := by
  have sw : ∀ a b c d : ℝ³, det3 a b c * det3 a b d = det3 b a c * det3 b a d := fun a b c d => by simp only [det3]; ring
  have e : ∀ k : Fin 5, τ (Fin.castAdd 2 k) = Fin.castAdd 2 k := by decide
  refine ⟨fun i => rename (F.hV i) τ (by clear * -; revert i; decide +kernel), fun i => rename (F.hU i) τ (by clear * -; revert i; decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro k <;> simp only [e]
  exacts [(F.o1 k).trans_eq (sw _ _ _ _), (F.o4 k).trans_eq (sw _ _ _ _), F.n2 k, F.n1 k, F.n4 k, F.n3 k]

theorem Five.mir (F : Five x U V) : Five (fun i => x (μ i)) (fun i => U (-i)) (fun i => V (-i)) := by
  refine ⟨fun i => rename (F.hU (-i)) μ (by clear * -; revert i; decide +kernel), fun i => rename (F.hV (-i)) μ (by clear * -; revert i; decide +kernel), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro k <;> fin_cases k
  exacts [F.o4 1, F.o4 0, F.o4 4, F.o4 3, F.o4 2, F.o1 1, F.o1 0, F.o1 4, F.o1 3, F.o1 2, F.n3 1, F.n3 0, F.n3 4, F.n3 3, F.n3 2, F.n4 1, F.n4 0, F.n4 4, F.n4 3, F.n4 2,
    F.n1 1, F.n1 0, F.n1 4, F.n1 3, F.n1 2, F.n2 1, F.n2 0, F.n2 4, F.n2 3, F.n2 2]

theorem Five.bal (F : Five x U V) : Bal x U V :=
  ⟨rename (F.hU 0) id (by decide), rename (F.hU 1) id (by decide), rename (F.hU 2) id (by decide), rename (F.hU 3) id (by decide), rename (F.hU 4) id (by decide),
    rename (F.hV 0) id (by decide), rename (F.hV 1) id (by decide), rename (F.hV 2) id (by decide), rename (F.hV 3) id (by decide), rename (F.hV 4) id (by decide), F.o1 0, F.o4 0⟩

/-! ### Outlines -/

theorem side_of {t t' : Finset (Fin 7)} {F G : ℝ³} (p b : Fin 7) (hF : IsOuterNormal x t F) (hG : IsOuterNormal x t' G) (F0 : 0 < ⟪F, u⟫) (G0 : ⟪G, u⟫ < 0)
    (h : (p ∈ t ∧ b ∈ t ∧ p ∈ t' ∧ b ∈ t') ∧ ∀ j, j ≠ p → j ≠ b → j ∉ t ∨ j ∉ t' := by decide) : Side x u p b := by
  obtain ⟨⟨pt, bt, pt', bt'⟩, h⟩ := h
  refine ⟨-⟪G, u⟫ • F + ⟪F, u⟫ • G, ?_, ?_, fun j jp jb => ?_⟩ <;> simp only [inner_add_left, real_inner_smul_left]
  · ring
  · rw [on hF b p bt pt, on hG b p bt' pt']; ring
  · have k1 := mul_nonneg (neg_pos.2 G0).le (neg_nonneg.2 (Minimality.TricappedViews.le hF j p pt))
    have k2 := mul_nonneg F0.le (neg_nonneg.2 (Minimality.TricappedViews.le hG j p pt'))
    rcases h j jp jb with h | h
    · linarith [mul_pos (neg_pos.2 G0) (neg_pos.2 (off hF j p h pt))]
    · linarith [mul_pos F0 (neg_pos.2 (off hG j p h pt'))]

theorem ne_zero (h : 0 < ⟪n, u⟫) : u ≠ 0 := by rintro rfl; simp at h

theorem outline_2 (W : Bal x U V) (S : Strict U V 1 2 0 3 u) : HasOutline x u ![1, 5, 3, 6] :=
  Minimality.QuadOutline.outline4 (ne_zero S.uk) (side_of 1 5 W.a0 W.a1 S.uk S.ui) (side_of 5 3 W.a3 W.a2 S.ul S.uj) (side_of 3 6 W.b3 W.b2 S.vl S.vj) (side_of 6 1 W.b0 W.b1 S.vk S.vi)

theorem outline_3 (W : Bal x U V) (S : Strict U V 2 3 1 4 u) : HasOutline x u ![2, 5, 4, 6] :=
  Minimality.QuadOutline.outline4 (ne_zero S.uk) (side_of 2 5 W.a1 W.a2 S.uk S.ui) (side_of 5 4 W.a4 W.a3 S.ul S.uj) (side_of 4 6 W.b4 W.b3 S.vl S.vj) (side_of 6 2 W.b1 W.b2 S.vk S.vi)

theorem outline_4 (W : Bal x U V) (S : Strict U V 3 4 2 0 u) : HasOutline x u ![3, 5, 0, 6] :=
  Minimality.QuadOutline.outline4 (ne_zero S.uk) (side_of 3 5 W.a2 W.a3 S.uk S.ui) (side_of 5 0 W.a0 W.a4 S.ul S.uj) (side_of 0 6 W.b0 W.b4 S.vl S.vj) (side_of 6 3 W.b2 W.b3 S.vk S.vi)

/-- The signs of all faces in a view with the outline `3 5 0 6`. -/
theorem signs_4 (W : Bal x U V) (C : Cen x 3 0 5 6 u) : ∃ w, Strict U V 3 4 2 0 w ∧ 0 < ⟪U 1, w⟫ ∧ 0 < ⟪V 1, w⟫ := by
  have key : ∀ {u}, Cen x 3 0 5 6 u → 0 < ⟪U 0, u⟫ → Strict U V 3 4 2 0 u ∧ 0 < ⟪U 1, u⟫ ∧ 0 < ⟪V 1, u⟫ := fun {u} C h0 => by
    have p : ∀ {a b : ℝ}, 0 < a * b → 0 < a → 0 < b := fun h ha => pos_of_mul_pos_right h ha.le
    have n : ∀ {a b : ℝ}, 0 < a * b → a < 0 → b < 0 := fun h ha => neg_of_mul_pos_right h ha.le
    have h1 := p (agree C.u0 C.bp.symm C.dp.symm 1 W.a0 W.a1) h0
    have h2 := p (agree C.u0 C.bp.symm C.dp.symm 2 W.a1 W.a2) h1
    have k0 := p (agree C.u0 C.dp C.dq 1 W.a0 W.b0) h0
    have k1 := p (agree C.u0 C.bq.symm C.dq.symm 1 W.b0 W.b1) k0
    have k2 := p (agree C.u0 C.bq.symm C.dq.symm 2 W.b1 W.b2) k1
    have h4 := opposite W.inj C.dp 1 4 W.a0 W.a4 (F0 := h0)
    have h3 := n (agree C.u0 C.bp.symm C.dp.symm 4 W.a4 W.a3) h4
    have k4 := opposite W.inj C.dq 1 4 W.b0 W.b4 (F0 := k0)
    have k3 := n (agree C.u0 C.bq.symm C.dq.symm 4 W.b4 W.b3) k4
    exact ⟨⟨h3, k3, h4, k4, h2, k2, h0, k0⟩, h1, k1⟩
  rcases lt_trichotomy ⟪U 0, u⟫ 0 with h | h | h
  · exact ⟨-u, key C.neg (by rw [inner_neg_right]; linarith)⟩
  · have := agree C.u0 C.dp C.dq 1 W.a0 W.b0
    rw [h, zero_mul] at this; exact (lt_irrefl _ this).elim
  · exact ⟨u, key C h⟩

/-- The signs in a view with the outline `4 5 1 6`. -/
theorem signs_0 (F : Five x U V) (C : Cen x 4 1 5 6 u) : ∃ w, Strict U V 4 0 1 3 w ∧ 0 < ⟪U 2, w⟫ ∧ 0 < ⟪V 2, w⟫ := by
  obtain ⟨w, S, h, h'⟩ := signs_4 F.rot.bal (Cen.comp ς_inj C)
  exact ⟨w, ⟨S.ui, S.vi, S.uj, S.vj, S.ul, S.vl, S.uk, S.vk⟩, h, h'⟩

/-- The signs in a view with the outline `0 5 2 6`. -/
theorem signs_1 (F : Five x U V) (C : Cen x 0 2 5 6 u) : ∃ w, Strict U V 0 1 2 4 w ∧ 0 < ⟪U 3, w⟫ ∧ 0 < ⟪V 3, w⟫ := by
  obtain ⟨w, S, h, h'⟩ := signs_4 F.rot.rot.bal (Cen.comp ς_inj (Cen.comp ς_inj C))
  exact ⟨w, ⟨S.ui, S.vi, S.uj, S.vj, S.ul, S.vl, S.uk, S.vk⟩, h, h'⟩

/-! ### Coordinates with the origin `3` -/

/-- The point with these coordinates. -/
noncomputable def pt (x : Fin 7 → ℝ³) (α β γ : ℝ) : ℝ³ := α • (x 5 - x 3) + β • (x 4 - x 3) + γ • (x 6 - x 3)

/-- The products with `n` are `X`, `Y`, `Z`, up to a positive factor. -/
def Ev (x : Fin 7 → ℝ³) (n : ℝ³) (X Y Z : ℝ) : Prop := ∃ κ : ℝ, 0 < κ ∧ ∀ α β γ, ⟪n, pt x α β γ⟫ = κ * (α * X + β * Y + γ * Z)

theorem ev_of {κ X Y Z : ℝ} (h : 0 < κ) (hp : ⟪n, x 5 - x 3⟫ = κ * X) (he : ⟪n, x 4 - x 3⟫ = κ * Y) (hq : ⟪n, x 6 - x 3⟫ = κ * Z) : Ev x n X Y Z :=
  ⟨κ, h, fun α β γ => by rw [pt, ev rfl, hp, he, hq]; ring⟩

theorem Ev.pos {X Y Z l α β γ : ℝ} (h : Ev x n X Y Z) (l0 : 0 < l) (hw : l • w = pt x α β γ) : 0 < ⟪n, w⟫ ↔ 0 < α * X + β * Y + γ * Z := by
  obtain ⟨κ, κ0, h⟩ := h
  have := h α β γ
  rw [← hw, real_inner_smul_right] at this
  rw [← mul_pos_iff_of_pos_left l0, this, mul_pos_iff_of_pos_left κ0]

theorem neg_iff {y z : ℝ} (h : 0 < y) : y * z < 0 ↔ z < 0 :=
  ⟨fun g => by by_contra! g'; linarith [mul_nonneg h.le g'], mul_neg_of_pos_of_neg h⟩

theorem Ev.neg {X Y Z l α β γ : ℝ} (h : Ev x n X Y Z) (l0 : 0 < l) (hw : l • w = pt x α β γ) : ⟪n, w⟫ < 0 ↔ α * X + β * Y + γ * Z < 0 := by
  obtain ⟨κ, κ0, h⟩ := h
  have := h α β γ
  rw [← hw, real_inner_smul_right] at this
  rw [← neg_iff l0, this, neg_iff κ0]

theorem Ev.nonneg {X Y Z l α β γ : ℝ} (h : Ev x n X Y Z) (l0 : 0 < l) (hw : l • w = pt x α β γ) : 0 ≤ ⟪n, w⟫ ↔ 0 ≤ α * X + β * Y + γ * Z := by
  rw [← not_lt, ← not_lt, h.neg l0 hw]

theorem Ev.nonpos {X Y Z l α β γ : ℝ} (h : Ev x n X Y Z) (l0 : 0 < l) (hw : l • w = pt x α β γ) : ⟪n, w⟫ ≤ 0 ↔ α * X + β * Y + γ * Z ≤ 0 := by
  rw [← not_lt, ← not_lt, h.pos l0 hw]

theorem Ev.zero {X Y Z l α β γ : ℝ} (h : Ev x n X Y Z) (l0 : 0 < l) (hw : l • w = pt x α β γ) : ⟪n, w⟫ = 0 ↔ α * X + β * Y + γ * Z = 0 := by
  rw [le_antisymm_iff, le_antisymm_iff, h.nonpos l0 hw, h.nonneg l0 hw]

structure Chart (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ : ℝ) : Prop where
  N : Nums J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄
  hA : x 0 - x 3 = pt x J c k
  hB : x 1 - x 3 = pt x i (-d) f
  hC : a • (x 2 - x 3) = pt x 1 (-b) m
  u0 : Ev x (U 0) 1 t G
  v0 : Ev x (V 0) H s 1
  u1 : Ev x (U 1) 1 u₁ G₁
  v1 : Ev x (V 1) H₁ r₁ 1
  u2 : Ev x (U 2) 0 (-m) (-b)
  v2 : Ev x (V 2) (-b) (-1) 0
  u3 : Ev x (U 3) 0 0 (-1)
  v3 : Ev x (V 3) (-1) 0 0
  u4 : Ev x (U 4) 1 1 G₄
  v4 : Ev x (V 4) H₄ 1 1
  uB₄ : i - d + f * G₄ < 1
  bal : b < b * (J + k) + c * (1 + m - a)

theorem ratio {κ : ℝ} (κ0 : 0 < κ) (y : ℝ) : ∃ z, y = κ * z := ⟨y / κ, (mul_div_cancel₀ y κ0.ne').symm⟩

theorem lt_height {t : Finset (Fin 7)} {p : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) : ⟪n, x i - p⟫ < ⟪n, x j - p⟫ := by
  rw [inner_sub_right, inner_sub_right]; linarith [(h j hj i).2 hi]

theorem Five.chart (F : Five x U V) : ∃ J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ : ℝ, Chart x U V J c k i d f a b m t G H s u₁ G₁ H₁ r₁ G₄ H₄ := by
  have W := F.bal
  obtain ⟨J, c, k, i, d, f, α, β, γ, M⟩ := F.rot.rot.rot.bal.num
  obtain ⟨_, _, _, i', d', f', _, _, _, M'⟩ := F.rot.rot.bal.num
  have hA : x 0 - x 3 = pt x J c k := M.hA
  have hB : x 1 - x 3 = pt x i (-d) f := M.hB
  have hC : x 2 - x 3 = pt x α (-β) γ := M.hC
  have hA' : x 0 - x 2 = i' • (x 5 - x 2) + (-d') • (x 3 - x 2) + f' • (x 6 - x 2) := M'.hB
  have d0' := M'.d0
  have ep : ∀ {n : ℝ³} {y : ℝ³} {α β γ : ℝ}, y = pt x α β γ → ⟪n, y⟫ = α * ⟪n, x 5 - x 3⟫ + β * ⟪n, x 4 - x 3⟫ + γ * ⟪n, x 6 - x 3⟫ := fun h => ev h
  have cn : ∀ {κ y z : ℝ}, 0 < κ → κ * y = κ * z → y = z := fun h e => mul_left_cancel₀ h.ne' e
  have cl : ∀ {κ y z : ℝ}, 0 < κ → κ * y < κ * z → y < z := fun h e => lt_of_mul_lt_mul_left e h.le
  -- the faces at `3`
  have κ3 := neg_pos.2 (off W.a3 6 3)
  have κ3' := neg_pos.2 (off W.b3 5 3)
  have α0 : 0 < α := by
    have e := ep (n := V 3) hC
    rw [on W.b3 4 3, on W.b3 6 3] at e
    exact CentersOfABipyramid.pos_of (n := ⟪V 3, x 5 - x 3⟫) (by linarith) (off W.b3 2 3) (off W.b3 5 3)
  have γ0 : 0 < γ := by
    have e := ep (n := U 3) hC
    rw [on W.a3 4 3, on W.a3 5 3] at e
    exact CentersOfABipyramid.pos_of (n := ⟪U 3, x 6 - x 3⟫) (by linarith) (off W.a3 2 3) (off W.a3 6 3)
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / α := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact one_div_pos.2 α0
  have aα : a * α = 1 := by rw [ha]; field_simp
  obtain ⟨b, hb⟩ : ∃ b, b = a * β := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = a * γ := ⟨_, rfl⟩
  have b0 : 0 < b := by rw [hb]; exact mul_pos a0 M.b0
  have m0 : 0 < m := by rw [hm]; exact mul_pos a0 γ0
  have hC' : a • (x 2 - x 3) = pt x 1 (-b) m := by
    rw [hC, pt, pt, smul_add, smul_add, smul_smul, smul_smul, smul_smul, aα, hm, hb, mul_neg]
  have eC : ∀ n : ℝ³, a * ⟪n, x 2 - x 3⟫ = 1 * ⟪n, x 5 - x 3⟫ + -b * ⟪n, x 4 - x 3⟫ + m * ⟪n, x 6 - x 3⟫ := fun n => by rw [← real_inner_smul_right]; exact ep hC'
  -- `015`
  have κ0 := off' W.a0 5 3
  obtain ⟨t, ht⟩ := ratio κ0 ⟪U 0, x 4 - x 3⟫
  obtain ⟨G, hG⟩ := ratio κ0 ⟪U 0, x 6 - x 3⟫
  have p0 := ep (n := U 0) hA
  have p1 := ep (n := U 0) hB
  have p2 := eC (U 0)
  have p3 := same_height (p := x 3) W.a0 0 5
  have p4 := same_height (p := x 3) W.a0 1 5
  have p5 := mul_lt_mul_of_pos_left (lt_height (p := x 3) W.a0 2 5) a0
  have p6 := lt_height (p := x 3) W.a0 4 5
  have p7 := lt_height (p := x 3) W.a0 6 5
  rw [ht, hG] at p0 p1 p2
  rw [ht] at p6
  rw [hG] at p7
  have e0 := ev_of κ0 (mul_one _).symm ht hG
  generalize ⟪U 0, x 5 - x 3⟫ = κ at *
  have uA : J + c * t + k * G = 1 := cn κ0 (by linarith)
  have uB : i - d * t + f * G = 1 := cn κ0 (by linarith)
  have uC : 1 - b * t + m * G < a := cl κ0 (by linarith)
  have G1 : G < 1 := cl κ0 (by linarith)
  clear p0 p1 p2 p3 p4 p5 p6 p7
  -- `016`
  have κ0 := off' W.b0 6 3
  obtain ⟨H, hH⟩ := ratio κ0 ⟪V 0, x 5 - x 3⟫
  obtain ⟨s, hs⟩ := ratio κ0 ⟪V 0, x 4 - x 3⟫
  have p0 := ep (n := V 0) hA
  have p1 := ep (n := V 0) hB
  have p2 := eC (V 0)
  have p3 := same_height (p := x 3) W.b0 0 6
  have p4 := same_height (p := x 3) W.b0 1 6
  have p5 := mul_lt_mul_of_pos_left (lt_height (p := x 3) W.b0 2 6) a0
  have p7 := lt_height (p := x 3) W.b0 5 6
  rw [hs, hH] at p0 p1 p2
  rw [hH] at p7
  have e0' := ev_of κ0 hH hs (mul_one _).symm
  generalize ⟪V 0, x 6 - x 3⟫ = κ at *
  have vA : J * H + c * s + k = 1 := cn κ0 (by linarith)
  have vB : i * H - d * s + f = 1 := cn κ0 (by linarith)
  have vC : H - b * s + m < a := cl κ0 (by linarith)
  have H1 : H < 1 := cl κ0 (by linarith)
  clear p0 p1 p2 p3 p4 p5 p7
  -- `125`
  have κ0 := off' W.a1 5 3
  obtain ⟨u₁, hu⟩ := ratio κ0 ⟪U 1, x 4 - x 3⟫
  obtain ⟨G₁, hG₁⟩ := ratio κ0 ⟪U 1, x 6 - x 3⟫
  have p0 := ep (n := U 1) hA
  have p1 := ep (n := U 1) hB
  have p2 := eC (U 1)
  have p3 := lt_height (p := x 3) W.a1 0 5
  have p4 := same_height (p := x 3) W.a1 1 5
  have p5 := same_height (p := x 3) W.a1 2 5
  have p7 := lt_height (p := x 3) W.a1 6 5
  rw [hu, hG₁] at p0 p1 p2
  rw [hG₁] at p7
  rw [p5] at p2
  have e1 := ev_of κ0 (mul_one _).symm hu hG₁
  generalize ⟪U 1, x 5 - x 3⟫ = κ at *
  have uA₁ : J + c * u₁ + k * G₁ < 1 := cl κ0 (by linarith)
  have uB₁ : i - d * u₁ + f * G₁ = 1 := cn κ0 (by linarith)
  have uC₁ : 1 - b * u₁ + m * G₁ = a := cn κ0 (by linarith)
  have G₁1 : G₁ < 1 := cl κ0 (by linarith)
  clear p0 p1 p2 p3 p4 p5 p7
  -- `126`
  have κ0 := off' W.b1 6 3
  obtain ⟨H₁, hH₁⟩ := ratio κ0 ⟪V 1, x 5 - x 3⟫
  obtain ⟨r₁, hr⟩ := ratio κ0 ⟪V 1, x 4 - x 3⟫
  have p0 := ep (n := V 1) hA
  have p1 := ep (n := V 1) hB
  have p2 := eC (V 1)
  have p3 := lt_height (p := x 3) W.b1 0 6
  have p4 := same_height (p := x 3) W.b1 1 6
  have p5 := same_height (p := x 3) W.b1 2 6
  have p7 := lt_height (p := x 3) W.b1 5 6
  rw [hr, hH₁] at p0 p1 p2
  rw [hH₁] at p7
  rw [p5] at p2
  have e1' := ev_of κ0 hH₁ hr (mul_one _).symm
  generalize ⟪V 1, x 6 - x 3⟫ = κ at *
  have vA₁ : J * H₁ + c * r₁ + k < 1 := cl κ0 (by linarith)
  have vB₁ : i * H₁ - d * r₁ + f = 1 := cn κ0 (by linarith)
  have vC₁ : H₁ - b * r₁ + m = a := cn κ0 (by linarith)
  have H₁1 : H₁ < 1 := cl κ0 (by linarith)
  clear p0 p1 p2 p3 p4 p5 p7
  -- `045`
  have κ0 := off' W.a4 5 3
  obtain ⟨G₄, hG₄⟩ := ratio κ0 ⟪U 4, x 6 - x 3⟫
  have p0 := ep (n := U 4) hA
  have p1 := ep (n := U 4) hB
  have p3 := same_height (p := x 3) W.a4 0 5
  have p4 := lt_height (p := x 3) W.a4 1 5
  have p5 := same_height (p := x 3) W.a4 4 5
  have p7 := lt_height (p := x 3) W.a4 6 5
  rw [hG₄, p5] at p0 p1
  rw [hG₄] at p7
  have e4 := ev_of κ0 (mul_one _).symm (p5.trans (mul_one _).symm) hG₄
  generalize ⟪U 4, x 5 - x 3⟫ = κ at *
  have uA₄ : J + c + k * G₄ = 1 := cn κ0 (by linarith)
  have uB₄ : i - d + f * G₄ < 1 := cl κ0 (by linarith)
  have G₄1 : G₄ < 1 := cl κ0 (by linarith)
  clear p0 p1 p3 p4 p5 p7
  -- `046`
  have κ0 := off' W.b4 6 3
  obtain ⟨H₄, hH₄⟩ := ratio κ0 ⟪V 4, x 5 - x 3⟫
  have p0 := ep (n := V 4) hA
  have p3 := same_height (p := x 3) W.b4 0 6
  have p5 := same_height (p := x 3) W.b4 4 6
  have p7 := lt_height (p := x 3) W.b4 5 6
  rw [hH₄, p5] at p0
  rw [hH₄] at p7
  have e4' := ev_of κ0 hH₄ (p5.trans (mul_one _).symm) (mul_one _).symm
  generalize ⟪V 4, x 6 - x 3⟫ = κ at *
  have vA₄ : J * H₄ + c + k = 1 := cn κ0 (by linarith)
  have H₄1 : H₄ < 1 := cl κ0 (by linarith)
  clear p0 p3 p5 p7
  -- `235` and `236`
  have q0 := eC (U 2)
  rw [on W.a2 2 3, on W.a2 5 3] at q0
  obtain ⟨κ, hκ⟩ := ratio b0 (-⟪U 2, x 6 - x 3⟫)
  have κ0 : 0 < κ := pos_of_mul_pos_right (by rw [← hκ]; exact neg_pos.2 (off W.a2 6 3)) b0.le
  have q1 : ⟪U 2, x 4 - x 3⟫ = κ * -m := cn b0 (by linarith [congrArg (m * ·) hκ])
  have e2 := ev_of κ0 (by rw [on W.a2 5 3, mul_zero]) q1 (show ⟪U 2, x 6 - x 3⟫ = κ * -b by linarith)
  have q2 := ep (n := U 2) hB
  have q3 := off W.a2 1 3
  rw [on W.a2 5 3, q1, show ⟪U 2, x 6 - x 3⟫ = κ * -b by linarith] at q2
  have uB₂ : m * d < b * f := cl κ0 (by linarith)
  have q0' := eC (V 2)
  rw [on W.b2 2 3, on W.b2 6 3] at q0'
  have κ0' := neg_pos.2 (off W.b2 4 3)
  have e2' : Ev x (V 2) (-b) (-1) 0 := ev_of κ0' (by linarith) (by ring) (by rw [on W.b2 6 3, mul_zero])
  have q2' := ep (n := V 2) hB
  have q3' := off W.b2 1 3
  rw [on W.b2 6 3] at q2'
  have vB₂ : d < b * i := cl κ0' (by linarith [congrArg (i * ·) q0'])
  have e3 : Ev x (U 3) 0 0 (-1) := ev_of κ3 (by rw [on W.a3 5 3, mul_zero]) (by rw [on W.a3 4 3, mul_zero]) (by ring)
  have e3' : Ev x (V 3) (-1) 0 0 := ev_of κ3' (by ring) (by rw [on W.b3 4 3, mul_zero]) (by rw [on W.b3 6 3, mul_zero])
  -- `2` is balanced
  have bal : b < b * (J + k) + c * (1 + m - a) := by
    have sp : ∀ (n : ℝ³) (j l : Fin 7), ⟪n, x j - x l⟫ = ⟪n, x j - x 3⟫ - ⟪n, x l - x 3⟫ := fun n j l => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    have g : ∀ n : ℝ³, a * ⟪n, x 0 - x 3⟫ = (1 - i' + d' - f') * (a * ⟪n, x 2 - x 3⟫) + a * i' * ⟪n, x 5 - x 3⟫ + a * f' * ⟪n, x 6 - x 3⟫ := fun n => by
      have e := ev (n := n) hA'
      rw [sp n 0 2, sp n 5 2, sp n 3 2, sp n 6 2, sub_self, inner_zero_right] at e
      linear_combination a * e
    have g' : ∀ n : ℝ³, a * (J * ⟪n, x 5 - x 3⟫ + c * ⟪n, x 4 - x 3⟫ + k * ⟪n, x 6 - x 3⟫) =
        (1 - i' + d' - f') * (1 * ⟪n, x 5 - x 3⟫ + -b * ⟪n, x 4 - x 3⟫ + m * ⟪n, x 6 - x 3⟫) + a * i' * ⟪n, x 5 - x 3⟫ + a * f' * ⟪n, x 6 - x 3⟫ := fun n => by
      rw [← ep hA, ← eC]; exact g n
    have g1 := g' (V 3)
    have g2 := g' (U 3)
    have g3 := g' (V 2)
    rw [on W.b3 4 3, on W.b3 6 3] at g1
    rw [on W.a3 4 3, on W.a3 5 3] at g2
    rw [on W.b2 6 3] at g3
    obtain ⟨S, hS⟩ : ∃ S, S = 1 - i' + d' - f' := ⟨_, rfl⟩
    rw [← hS] at g1 g2 g3
    have r1 : a * J = S + a * i' := cn κ3' (by linarith)
    have r2 : a * k = S * m + a * f' := cn κ3 (by linarith)
    have r3 : a * c = -(S * b) := cn κ0' (by linarith [congrArg (· * ⟪V 2, x 5 - x 3⟫) r1])
    have e : a * (b * (J + k) + c * (1 + m - a) - b) = a * (b * d') := by
      linear_combination b * r1 + b * r2 + (1 + m - a) * r3 + a * b * hS
    have := mul_left_cancel₀ a0.ne' e
    linarith [mul_pos b0 d0']
  exact ⟨J, c, k, i, d, f, a, b, m, t, G, H, s, u₁, G₁, H₁, r₁, G₄, H₄,
    ⟨M.J0, M.c0, M.k0, M.i0, M.d0, M.f0, a0, b0, m0, uA, uB, uC, G1, vA, vB, vC, H1, uB₁, uC₁, uA₁, G₁1, vB₁, vC₁, vA₁, H₁1, uB₂, vB₂, uA₄, G₄1, vA₄, H₄1⟩,
    hA, hB, hC', e0, e0', e1, e1', e2, e2', e3, e3', e4, e4', uB₄, bal⟩

end MinimalityExtra.FiveWrongOrders
