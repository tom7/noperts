module

public import MinimalityExtra.TricappedSideTurn

/-!
# A view along an edge between two opposite vertices

The solid has the type of the Septopert: the tip `6` with the neighbors `0`, `1`, `2`, and the vertices `3`, `4`, `5` opposite to them. We look along the edge from `0` to `4`.

- `orient`: all ten faces have the same sense of rotation.
- `near4`: a small tilt that hides `0` behind `4`. The outline is `4, 5, 1, 6, 2` or `4, 5, 1, 2`.
- `near0`: a small tilt that hides `4` behind `0`. The outline is `3, 2, 0, 5`.
- `oppositeEdgesAtAnAcuteAngleAreLocallyRupert`: the theorem for solids without symmetry.
- `everyTipBeyondTheEdgeWallIsLocallyRupert`: six vertices in a symmetric position, and any tip over them.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra

namespace MinimalityExtra.EdgeWall

open Minimality.TricappedViews (on off off' gram)
open Minimality.SideWall (Turn Edge exists_tilt same_sign cycle4 cycle5)

/-- Outer normals of the ten faces. -/
structure Faces (x : Fin 7 → ℝ³) (n126 n026 n016 n123 n024 n015 n045 n135 n234 n345 : ℝ³) : Prop where
  h126 : IsOuterNormal x {1, 2, 6} n126
  h026 : IsOuterNormal x {0, 2, 6} n026
  h016 : IsOuterNormal x {0, 1, 6} n016
  h123 : IsOuterNormal x {1, 2, 3} n123
  h024 : IsOuterNormal x {0, 2, 4} n024
  h015 : IsOuterNormal x {0, 1, 5} n015
  h045 : IsOuterNormal x {0, 4, 5} n045
  h135 : IsOuterNormal x {1, 3, 5} n135
  h234 : IsOuterNormal x {2, 3, 4} n234
  h345 : IsOuterNormal x {3, 4, 5} n345

section
variable {x : Fin 7 → ℝ³} {n126 n026 n016 n123 n024 n015 n045 n135 n234 n345 : ℝ³}

theorem Faces.injective (H : Faces x n126 n026 n016 n123 n024 n015 n045 n135 n234 n345) : Function.Injective x := by
  have key : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), i ∈ t ∧ j ∉ t := by
    decide
  have h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, H.h126⟩, ⟨_, H.h026⟩, ⟨_, H.h016⟩, ⟨_, H.h123⟩, ⟨_, H.h024⟩, ⟨_, H.h015⟩, ⟨_, H.h045⟩, ⟨_, H.h135⟩, ⟨_, H.h234⟩, _, H.h345⟩
  intro i j e
  by_contra hij
  obtain ⟨t, ht, hi, hj⟩ := key i j hij
  obtain ⟨m, hm⟩ := h t ht
  have := (hm i hi j).2 hj
  rw [e] at this
  exact lt_irrefl _ this

/-- All faces have the same sense of rotation. -/
theorem Faces.orient (H : Faces x n126 n026 n016 n123 n024 n015 n045 n135 n234 n345) :
    ∃ s : ℝ, s ≠ 0 ∧ Turn x s 3 4 5 ∧ Turn x s 5 4 0 ∧ Turn x s 3 5 1 ∧ Turn x s 4 3 2 ∧ Turn x s 0 4 2 ∧ Turn x s 3 1 2 ∧ Turn x s 2 1 6 := by
  set s := -Minimality.det3 (x 4 - x 3) (x 5 - x 3) (x 0 - x 3) with hs
  have s0 : s ≠ 0 := by
    refine neg_ne_zero.2 fun h0 => ?_
    have g := gram n345 n234 n135 (x 4 - x 3) (x 5 - x 3) (x 0 - x 3)
    rw [h0, on H.h345 4 3, on H.h345 5 3, on H.h234 4 3, on H.h135 5 3] at g
    linarith [mul_neg_of_neg_of_pos (off H.h345 0 3) (mul_pos_of_neg_of_neg (off H.h234 5 3) (off H.h135 4 3))]
  have o345 : Turn x s 3 4 5 := fun d hd =>
    same_sign (on H.h345 4 3) (on H.h345 5 3) (off H.h345 0 3) (off H.h345 d 3 (by revert d; decide)) (mul_self_pos.2 s0)
  have o540 := o345.rot.next 0 H.h045
  have o351 := o345.rot.rot.next 1 H.h135
  have o432 := o345.next 2 H.h234
  have o312 := o351.rot.rot.next 2 H.h123
  exact ⟨s, s0, o345, o540, o351, o432, o540.rot.next 2 H.h024, o312, o312.rot.next 6 H.h126⟩

/-- A small tilt that hides `0` behind `4`. -/
theorem Faces.near4 (H : Faces x n126 n026 n016 n123 n024 n015 n045 n135 n234 n345) (h51 : 0 < ⟪x 5 - x 1, x 4 - x 0⟫) (h45 : 0 < ⟪x 4 - x 5, x 4 - x 0⟫)
    (v135 : 0 ≤ ⟪n135, x 4 - x 0⟫) (hc : 0 ≤ ⟪n126, x 4 - x 0⟫ ∧ 0 < ⟪x 2 - x 6, x 4 - x 0⟫ ∨ ⟪n126, x 4 - x 0⟫ < 0 ∧ 0 < ⟪n123, x 4 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  have hx := H.injective
  obtain ⟨s, s0, o345, o540, o351, o432, -, o312, o216⟩ := H.orient
  obtain ⟨u, hu⟩ := exists_tilt {n126, -n126, -n026, -n016, n123, -n024, -n015, -n045, n135, n234, n345, x 5 - x 1, x 4 - x 5, x 2 - x 6, x 4 - x 2} (x 4 - x 0) (x 1 - x 0)
  have neg : ∀ m v : ℝ³, 0 < ⟪-m, v⟫ ↔ ⟪m, v⟫ < 0 := fun m v => by rw [inner_neg_left, neg_pos]
  have neg0 : ∀ m v : ℝ³, ⟪-m, v⟫ = 0 ↔ ⟪m, v⟫ = 0 := fun m v => by rw [inner_neg_left, neg_eq_zero]
  have u024 := (neg _ _).1 ((hu (-n024) (by simp)).2 (.inr ⟨(neg0 _ _).2 (on H.h024 4 0), (neg _ _).2 (off H.h024 1 0)⟩))
  have u045 := (neg _ _).1 ((hu (-n045) (by simp)).2 (.inr ⟨(neg0 _ _).2 (on H.h045 4 0), (neg _ _).2 (off H.h045 1 0)⟩))
  have u026 := (neg _ _).1 ((hu (-n026) (by simp)).2 (.inl ((neg _ _).2 (off H.h026 4 0))))
  have u016 := (neg _ _).1 ((hu (-n016) (by simp)).2 (.inl ((neg _ _).2 (off H.h016 4 0))))
  have u015 := (neg _ _).1 ((hu (-n015) (by simp)).2 (.inl ((neg _ _).2 (off H.h015 4 0))))
  have u345 := (hu n345 (by simp)).2 (.inl (off' H.h345 4 0))
  have u234 := (hu n234 (by simp)).2 (.inl (off' H.h234 4 0))
  have u135 := (hu n135 (by simp)).2 (v135.lt_or_eq.imp id fun h => ⟨h.symm, off' H.h135 1 0⟩)
  have k51 := (hu (x 5 - x 1) (by simp)).2 (.inl h51)
  have k45 := (hu (x 4 - x 5) (by simp)).2 (.inl h45)
  have k42 := (hu (x 4 - x 2) (by simp)).1 (sub_ne_zero.2 (hx.ne (by decide)))
  rw [inner_sub_left] at k51 k45 k42
  have u0 : u ≠ 0 := by rintro rfl; simp at u345
  have e45 := o345.rot.edge hx 0 H.h345 H.h045 u345 u045
  have e51 := o351.rot.edge hx 0 H.h135 H.h015 u135 u015
  have e24 := o432.rot.rot.edge hx 0 H.h234 H.h024 u234 u024
  rcases hc with ⟨v126, h26⟩ | ⟨v126, v123⟩
  · have u126 := (hu n126 (by simp)).2 (v126.lt_or_eq.imp id fun h => ⟨h.symm, off' H.h126 1 0⟩)
    have k26 := (hu (x 2 - x 6) (by simp)).2 (.inl h26)
    rw [inner_sub_left] at k26
    have e16 := o216.rot.edge hx 0 H.h126 H.h016 u126 u016
    have e62 := o216.rot.rot.edge hx 0 H.h126 H.h026 u126 u026
    rcases lt_or_gt_of_ne k42 with k | k
    · exact cycle5 hx s0 u0 e24 e45 e51 e16 e62 (.inl (by linarith)) (.inl (by linarith)) (.inl (by linarith)) (.inr (by linarith))
    · exact cycle5 hx s0 u0 e45 e51 e16 e62 e24 (.inl (by linarith)) (.inl (by linarith)) (.inr (by linarith)) (.inr (by linarith))
  · have u126 := (neg _ _).1 ((hu (-n126) (by simp)).2 (.inl ((neg _ _).2 v126)))
    have u123 := (hu n123 (by simp)).2 (.inl v123)
    have e12 := o312.rot.edge hx 6 H.h123 H.h126 u123 u126
    rcases lt_or_gt_of_ne k42 with k | k
    · exact cycle4 hx s0 u0 e24 e45 e51 e12 (.inl (by linarith)) (.inl (by linarith)) (.inl (by linarith))
    · exact cycle4 hx s0 u0 e45 e51 e12 e24 (.inl (by linarith)) (.inl (by linarith)) (.inr (by linarith))

/-- A small tilt that hides `4` behind `0`. -/
theorem Faces.near0 (H : Faces x n126 n026 n016 n123 n024 n015 n045 n135 n234 n345) (h20 : 0 < ⟪x 2 - x 0, x 4 - x 0⟫) (h35 : 0 < ⟪x 3 - x 5, x 4 - x 0⟫)
    (v135 : ⟪n135, x 4 - x 0⟫ ≤ 0) (v123 : ⟪n123, x 4 - x 0⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  have hx := H.injective
  obtain ⟨s, s0, o345, o540, o351, o432, o042, o312, -⟩ := H.orient
  obtain ⟨u, hu⟩ := exists_tilt {-n026, -n123, n024, -n015, n045, -n135, n234, n345, x 2 - x 0, x 3 - x 5, x 3 - x 2} (x 4 - x 0) (x 0 - x 1)
  have neg : ∀ m v : ℝ³, 0 < ⟪-m, v⟫ ↔ ⟪m, v⟫ < 0 := fun m v => by rw [inner_neg_left, neg_pos]
  have neg0 : ∀ m v : ℝ³, ⟪-m, v⟫ = 0 ↔ ⟪m, v⟫ = 0 := fun m v => by rw [inner_neg_left, neg_eq_zero]
  have u024 := (hu n024 (by simp)).2 (.inr ⟨on H.h024 4 0, off' H.h024 0 1⟩)
  have u045 := (hu n045 (by simp)).2 (.inr ⟨on H.h045 4 0, off' H.h045 0 1⟩)
  have u026 := (neg _ _).1 ((hu (-n026) (by simp)).2 (.inl ((neg _ _).2 (off H.h026 4 0))))
  have u015 := (neg _ _).1 ((hu (-n015) (by simp)).2 (.inl ((neg _ _).2 (off H.h015 4 0))))
  have u345 := (hu n345 (by simp)).2 (.inl (off' H.h345 4 0))
  have u234 := (hu n234 (by simp)).2 (.inl (off' H.h234 4 0))
  have u135 := (neg _ _).1 ((hu (-n135) (by simp)).2 (v135.lt_or_eq.imp (neg _ _).2 fun h => ⟨(neg0 _ _).2 h, (neg _ _).2 (off H.h135 0 1)⟩))
  have u123 := (neg _ _).1 ((hu (-n123) (by simp)).2 (v123.lt_or_eq.imp (neg _ _).2 fun h => ⟨(neg0 _ _).2 h, (neg _ _).2 (off H.h123 0 1)⟩))
  have k20 := (hu (x 2 - x 0) (by simp)).2 (.inl h20)
  have k35 := (hu (x 3 - x 5) (by simp)).2 (.inl h35)
  have k32 := (hu (x 3 - x 2) (by simp)).1 (sub_ne_zero.2 (hx.ne (by decide)))
  rw [inner_sub_left] at k20 k35 k32
  have u0 : u ≠ 0 := by rintro rfl; simp at u345
  have e32 := o432.rot.edge hx 1 H.h234 H.h123 u234 u123
  have e20 := o042.rot.rot.edge hx 6 H.h024 H.h026 u024 u026
  have e05 := o540.rot.rot.edge hx 1 H.h045 H.h015 u045 u015
  have e53 := o345.rot.rot.edge hx 1 H.h345 H.h135 u345 u135
  rcases lt_or_gt_of_ne k32 with k | k
  · exact cycle4 hx s0 u0 e20 e05 e53 e32 (.inl (by linarith)) (.inr (by linarith)) (.inr (by linarith))
  · exact cycle4 hx s0 u0 e32 e20 e05 e53 (.inl (by linarith)) (.inl (by linarith)) (.inr (by linarith))

end

theorem _root_.MinimalityExtra.oppositeEdgesAtAnAcuteAngleAreLocallyRupert : OppositeEdgesAtAnAcuteAngleAreLocallyRupert := by
  intro x m₁ m₂ m₃ h h1 h2 h3 h51 h45 v1 v2 v3
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a4⟩, ⟨_, a5⟩, ⟨_, a6⟩, _, a7⟩ := h
  refine Faces.near4 ⟨h2, a1, a2, h3, a3, a4, a5, h1, a6, a7⟩ h51 h45 v1 ?_
  rcases le_or_gt 0 ⟪m₂, x 4 - x 0⟫ with h | h
  · exact .inl ⟨h, v2 h⟩
  · exact .inr ⟨h, v3 h⟩

/-! ## Six vertices in a symmetric position, and any tip -/

/-- The seven points. -/
noncomputable def pts (d x a b c : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], !₂[a, b, c]]

theorem outer_of {y : Fin 7 → ℝ³} {t : Finset (Fin 7)} {m : ℝ³} (h : ℝ) (hs : ∀ j, (j ∈ t → ⟪m, y j⟫ = h) ∧ (j ∉ t → ⟪m, y j⟫ < h)) : IsOuterNormal y t m :=
  fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩

local macro "coords" : tactic => `(tactic| (intro j; fin_cases j <;> simp [pts, PiLp.inner_apply, Fin.sum_univ_three]))

section
variable {d x a b c : ℝ}

/-- Conditions for the ten faces. -/
structure Shape (d x a b c : ℝ) : Prop where
  hd : 0 < d
  hdx : 0 < x - d
  hn : 0 < 2 * x + d - 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hs : 0 < 1 - a - b - c

/-- Bounds for the faces at the tip. -/
local macro "tip" H:ident : tactic => `(tactic| (
  have hx : 0 < x := by linarith [($H).hd, ($H).hdx]
  coords <;> linarith [($H).ha, ($H).hb, ($H).hc, ($H).hs, mul_pos ($H).hs ($H).hd, mul_pos ($H).hs hx, mul_nonneg ($H).ha ($H).hn.le, mul_nonneg ($H).hb ($H).hn.le, mul_nonneg ($H).hc ($H).hn.le]))

/-- Bounds for the other faces. -/
local macro "low" H:ident : tactic => `(tactic| (
  have hx : 0 < x := by linarith [($H).hd, ($H).hdx]
  coords <;> linarith [($H).ha, ($H).hb, ($H).hc, ($H).hs, ($H).hd, ($H).hn, mul_pos ($H).hs ($H).hd, mul_pos ($H).hs hx, mul_nonneg ($H).ha ($H).hn.le, mul_nonneg ($H).hb ($H).hn.le,
    mul_nonneg ($H).hc ($H).hn.le, mul_pos ($H).hdx ($H).hn]))

theorem Shape.f126 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {1, 2, 6} !₂[-(1 - b - c), -a, -a] :=
  outer_of (-a) (by tip H)
theorem Shape.f026 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {0, 2, 6} !₂[-b, -(1 - a - c), -b] :=
  outer_of (-b) (by tip H)
theorem Shape.f016 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {0, 1, 6} !₂[-c, -c, -(1 - a - b)] :=
  outer_of (-c) (by tip H)
theorem Shape.f123 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {1, 2, 3} !₂[1 - 2 * x, d, d] :=
  outer_of (d) (by low H)
theorem Shape.f024 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {0, 2, 4} !₂[d, 1 - 2 * x, d] :=
  outer_of (d) (by low H)
theorem Shape.f015 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {0, 1, 5} !₂[d, d, 1 - 2 * x] :=
  outer_of (d) (by low H)
theorem Shape.f045 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {0, 4, 5} !₂[d + x, 1 - x, 1 - x] :=
  outer_of (d + x) (by low H)
theorem Shape.f135 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {1, 3, 5} !₂[1 - x, d + x, 1 - x] :=
  outer_of (d + x) (by low H)
theorem Shape.f234 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {2, 3, 4} !₂[1 - x, 1 - x, d + x] :=
  outer_of (d + x) (by low H)
theorem Shape.f345 (H : Shape d x a b c) : IsOuterNormal (pts d x a b c) {3, 4, 5} !₂[1, 1, 1] :=
  outer_of (2 * x + d) (by low H)

/-- The ten faces. -/
theorem Shape.faces (H : Shape d x a b c) :
    Faces (pts d x a b c) !₂[-(1 - b - c), -a, -a] !₂[-b, -(1 - a - c), -b] !₂[-c, -c, -(1 - a - b)] !₂[1 - 2 * x, d, d] !₂[d, 1 - 2 * x, d] !₂[d, d, 1 - 2 * x]
      !₂[d + x, 1 - x, 1 - x] !₂[1 - x, d + x, 1 - x] !₂[1 - x, 1 - x, d + x] !₂[1, 1, 1] :=
  ⟨H.f126, H.f026, H.f016, H.f123, H.f024, H.f015, H.f045, H.f135, H.f234, H.f345⟩

theorem pts_edge : pts d x a b c 4 - pts d x a b c 0 = !₂[x - 1, d, x] := by
  ext l; fin_cases l <;> simp [pts]

/-- **All cases.** -/
theorem pts_isLocallyRupert (hd : 0 < d) (hdx : d < x) (hE : x + d < x ^ 2 + 2 * d * x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c < 1) :
    IsLocallyRupert (univ.image (pts d x a b c)) := by
  have hx := hd.trans hdx
  have hn : 0 < 2 * x + d - 1 := by
    by_contra! h
    linarith only [hE, mul_nonneg hd.le (by linarith : 0 ≤ 1 - 2 * x), mul_pos hx (by linarith : 0 < 1 - x)]
  have H := Shape.faces ⟨hd, sub_pos.2 hdx, hn, ha, hb, hc, (by linarith : 0 < 1 - a - b - c)⟩
  have e1 : ⟪(!₂[1 - x, d + x, 1 - x] : ℝ³), !₂[x - 1, d, x]⟫ = (1 - x) * (2 * x - 1) + d * (d + x) := by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e2 : ⟪(!₂[1 - 2 * x, d, d] : ℝ³), !₂[x - 1, d, x]⟫ = (1 - x) * (2 * x - 1) + d * (d + x) := by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  have e3 : ⟪(!₂[-(1 - b - c), -a, -a] : ℝ³), !₂[x - 1, d, x]⟫ = (1 - b - c) * (1 - x) - a * (d + x) := by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rcases lt_or_ge 0 ((1 - x) * (2 * x - 1) + d * (d + x)) with h | h
  · refine H.near4 ?_ ?_ ?_ ?_
    · rw [pts_edge]; simp [pts, PiLp.inner_apply, Fin.sum_univ_three]; linarith only [hE]
    · rw [pts_edge]; simp [pts, PiLp.inner_apply, Fin.sum_univ_three]; linarith only [mul_pos (sub_pos.2 hdx) (sub_pos.2 hdx)]
    · rw [pts_edge, e1]; exact h.le
    rw [pts_edge, e2, e3]
    rcases lt_or_ge ((1 - b - c) * (1 - x) - a * (d + x)) 0 with k | k
    · exact .inr ⟨k, h⟩
    refine .inl ⟨k, ?_⟩
    have x1 : x ≤ 1 := by
      by_contra! h1
      linarith only [k, mul_pos (by linarith only [ha, hs] : 0 < 1 - b - c) (sub_pos.2 h1), mul_nonneg ha (add_pos hd hx).le]
    simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
    linarith only [mul_nonneg ha (sub_nonneg.2 x1), mul_nonneg hb (sub_pos.2 hdx).le, mul_pos hx (by linarith only [ha,
      hs] : 0 < 1 - b - c)]
  · refine H.near0 ?_ ?_ ?_ ?_
    · rw [pts_edge]; simp [pts, PiLp.inner_apply, Fin.sum_univ_three]
    · rw [pts_edge]; simp [pts, PiLp.inner_apply, Fin.sum_univ_three]; linarith only [hdx]
    · rw [pts_edge, e1]; exact h
    · rw [pts_edge, e2]; exact h

end

theorem _root_.MinimalityExtra.everyTipBeyondTheEdgeWallIsLocallyRupert : EveryTipBeyondTheEdgeWallIsLocallyRupert := by
  intro d x T hd hdx hE hT hs
  convert pts_isLocallyRupert hd hdx hE (hT 0) (hT 1) (hT 2) hs using 1
  have e : T = !₂[T 0, T 1, T 2] := by ext l; fin_cases l <;> rfl
  rw [← show ∀ y : Fin 7 → ℝ³, ({y 0, y 1, y 2, y 3, y 4, y 5, y 6} : Finset ℝ³) = univ.image y from fun y => by ext w; simp [Fin.exists_fin_succ, eq_comm]]
  simp only [pts, ← e]
  rfl

/-! ## An example -/

/-- A solid of the type of the Septopert with obtuse angles at the tip. The 21 distances of its vertices are different, so it has no symmetry. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[100, 3, -2], !₂[1, 98, 4], !₂[-3, 2, 103], !₂[31, 85, 83], !₂[84, 28, 86], !₂[83, 86, 30], !₂[6, 5, 7]]

local macro "face" : tactic => `(tactic| (intro j; fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine oppositeEdgesAtAnAcuteAngleAreLocallyRupert ex !₂[305, 2849, 353] !₂[-2973, -169, -284] !₂[-6297, 3286, 2932] ?_ (outer_of 280919 ?_) (outer_of (-20671) ?_) (outer_of 327459 ?_) ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨⟨!₂[-73, -2981, -100], outer_of (-16043) ?_⟩, ⟨!₂[-843, -327, -8732], outer_of (-67817) ?_⟩, ⟨!₂[2713, -7384, 2591], outer_of 243966 ?_⟩, ⟨!₂[1271, 1533, -3301], outer_of 138301 ?_⟩,
      ⟨!₂[2168, 328, 301], outer_of 217182 ?_⟩, ⟨!₂[891, 1162, 6337], outer_of 652362 ?_⟩, !₂[3018, 2965, 3017], outer_of 595994 ?_⟩ <;> face
  · face
  · face
  · face
  all_goals simp [ex, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The angles at the tip are obtuse. -/
theorem ex_obtuse : ⟪ex 0 - ex 6, ex 1 - ex 6⟫ < 0 ∧ ⟪ex 0 - ex 6, ex 2 - ex 6⟫ < 0 ∧ ⟪ex 1 - ex 6, ex 2 - ex 6⟫ < 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.EdgeWall
