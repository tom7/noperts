module

public import MinimalityExtra.TipGoesDown
public import MinimalityExtra.LevelLine

/-!
# Solids with a lower tip: faces, edges and outlines

The solid has the vertices `p 0`, `p 1`, `p 2`, `A l = ∑ m, q l m • p m` and the tip `∑ l, t l • p l`. All data are for the comparison solid with the tip `0`.

- `Valid`: the solid with the tip `0` has ten faces, and the new tip is on the inner side of the seven faces without the tip. This is true if no `t l` is negative and the sum is below `1` (`Valid.of_nonneg`).
- `Valid.shape_low`, `Valid.top_low`: then the new solid has the same ten faces.
- `T`, `F`, `G`, `M`: the signs of the ten faces, from the coordinates of the direction at the tip `0`.
- `Valid.edges`: the edges between two faces, with their orientation.
- `of_det`, `image_perm`: the choice of the orientation and of the order of the three edges.
- `unimodal`: a unimodal outline. `level_line`: a level line that ends on the opposite side. Both are for a direction in coordinates. -/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter
open scoped Fin.NatCast

namespace MinimalityExtra.LowerTips

open TipPiercing LargeCoordinates
open TipGoesDown (low low_sum low_comb low_top from_tip from_tip_low low_independent)

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c h t v w : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## The solid with a lower tip -/

/-- The solid with the tip `0` has ten faces, and the new tip is on the inner side of the seven faces without the tip. -/
structure Valid (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c h t : Fin 3 → ℝ) : Prop where
  ind : LinearIndependent ℝ p
  shape : Shape q n c
  top : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1
  F0 : ∑ m, t m < 1
  c0 : ∀ l, 0 < (1 - ∑ m, t m) * c l + t l
  n0 : ∀ l, ∑ m, n l m * t m < 1
  h0 : ∑ m, h m * t m < 1

/-- If the coordinates of the new tip are not negative, nothing has to be checked. -/
theorem Valid.of_nonneg (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (h0 : ∀ l, 0 ≤ t l) (ht : ∑ m, t m < 1) : Valid p q n c h t where
  ind := hp
  shape := S
  top := hh
  F0 := ht
  c0 l := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht) (S.c_pos l)) (h0 l)
  n0 l := TipGoesDown.weight_lt h0 ht fun m => by
    by_cases e : l = m
    · rw [← e, S.one]
    · exact (S.face l m e).1.le
  h0 := TipGoesDown.weight_lt h0 ht fun l => (hh l).1.le

/-- The nine faces for the new tip. -/
theorem Valid.shape_low (V : Valid p q n c h t) :
    Shape (low q t) (fun i l => (n i l - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m)) (fun i => (1 - ∑ m, t m) * c i + t i) := by
  have S := V.shape
  have F := sub_pos.2 V.F0
  have E : ∀ i, 0 < (∑ m, q i m - 1) / (1 - ∑ m, t m) := fun i => div_pos (Shape.R_pos S i) F
  have FE : ∀ i, (1 - ∑ m, t m) * ((∑ m, q i m - 1) / (1 - ∑ m, t m)) = ∑ m, q i m - 1 := fun i => mul_div_cancel₀ _ F.ne'
  have N : ∀ i, 0 < 1 - ∑ m, n i m * t m := fun i => sub_pos.2 (V.n0 i)
  have O : ∀ i l, i ≠ l → ((1 - ∑ m, t m) * c i + t i) * (∑ j, low q t l j - 1) < low q t l i := fun i l hil => by
    rw [low_sum V.F0, low]
    linear_combination (exp := 1) S.off i l hil + c i * FE l
  have D : ∀ i, ((1 - ∑ m, t m) * c i + t i) * (∑ j, low q t i j - 1) = low q t i i := fun i => by
    rw [low_sum V.F0, low]
    linear_combination c i * FE i + S.diag i
  have K : ∀ i l, ∑ m, (n i m - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m) * low q t l m = (∑ m, n i m * q l m - ∑ m, n i m * t m) / (1 - ∑ m, n i m * t m) := fun i l => by
    rw [← low_comb V.F0 (n i) l, sum_div]; exact sum_congr rfl fun m _ => by ring
  constructor
  · intro i l
    have e := mul_pos (V.c0 l) (E i)
    rw [← low_sum V.F0] at e
    by_cases il : l = i
    · subst il; rwa [D] at e
    · exact e.trans (O l i il)
  · exact V.c0
  · exact D
  · exact O
  · intro i; rw [S.one, div_self (N i).ne']
  · intro i l hil
    refine ⟨?_, ?_⟩
    · rw [div_lt_one (N i)]; linarith [(S.face i l hil).1]
    · rw [K, (S.face i l hil).2, div_self (N i).ne']
  · intro i
    rw [K, div_lt_one (N i)]; linarith [S.below i]

theorem Valid.top_low (V : Valid p q n c h t) (i : Fin 3) :
    (h i - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) < 1 ∧ ∑ m, (h m - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) * low q t i m = 1 := by
  have N := sub_pos.2 V.h0
  refine ⟨by rw [div_lt_one N]; linarith [(V.top i).1], ?_⟩
  have e := low_comb (q := q) V.F0 h i
  rw [(V.top i).2] at e
  have e' : ∑ m, (h m - ∑ m, h m * t m) / (1 - ∑ m, h m * t m) * low q t i m = (∑ m, (h m - ∑ m, h m * t m) * low q t i m) / (1 - ∑ m, h m * t m) := by
    rw [sum_div]; exact sum_congr rfl fun m _ => by ring
  rw [e', e, div_self N.ne']

/-- The coordinates of the seven vertices. -/
def co (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, t]

/-- The vector with the coordinates `v`. -/
noncomputable def dir (p : Fin 3 → ℝ³) (v : Fin 3 → ℝ) : ℝ³ := ∑ l, v l • p l

/-- The seven vertices. The last one is the new tip. -/
noncomputable def pt (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) : Fin 7 → ℝ³ := fun a => dir p (co q t a)

theorem pt_first : pt p q t 0 = p 0 ∧ pt p q t 1 = p 1 ∧ pt p q t 2 = p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pt, dir, co, Fin.sum_univ_three]

theorem image_pt (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) :
    univ.image (pt p q t) = ({∑ l, t l • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m : Finset ℝ³) := by
  obtain ⟨h0, h1, h2⟩ := pt_first (p := p) (q := q) (t := t)
  have h3 : pt p q t 3 = ∑ m, q 0 m • p m := rfl
  have h4 : pt p q t 4 = ∑ m, q 1 m • p m := rfl
  have h5 : pt p q t 5 = ∑ m, q 2 m • p m := rfl
  have h6 : pt p q t 6 = ∑ m, t m • p m := rfl
  ext y
  simp only [mem_image, mem_univ, true_and, mem_union, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    fin_cases a
    exacts [.inl (.inr (.inl h0)), .inl (.inr (.inr (.inl h1))), .inl (.inr (.inr (.inr h2))), .inr ⟨0, h3.symm⟩, .inr ⟨1, h4.symm⟩, .inr ⟨2, h5.symm⟩, .inl (.inl h6)]
  · rintro ((rfl | rfl | rfl | rfl) | ⟨a, rfl⟩)
    · exact ⟨6, h6⟩
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · fin_cases a
      exacts [⟨3, h3⟩, ⟨4, h4⟩, ⟨5, h5⟩]

theorem dir_neg (v : Fin 3 → ℝ) : dir p (-v) = -dir p v := by simp [dir]

theorem dir_sub (v w : Fin 3 → ℝ) : dir p v - dir p w = dir p (v - w) := by simp [dir, sub_smul]

theorem dir_neg' (v : Fin 3 → ℝ) : dir (fun i => -p i) v = -dir p v := by simp [dir]

/-! ## The order of the edges -/

theorem dir_perm (π : Equiv.Perm (Fin 3)) (v : Fin 3 → ℝ) : dir (p ∘ π) (v ∘ π) = dir p v := Equiv.sum_comp π fun l => v l • p l

theorem image_perm (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) :
    univ.image (pt (p ∘ π) (fun i j => q (π i) (π j)) (t ∘ π)) = univ.image (pt p q t) := by
  have e : ∀ (r : Fin 3 → ℝ³) (y : ℝ³), ({y, r 0, r 1, r 2} : Finset ℝ³) = insert y (univ.image r) := fun r y => by
    ext z; simp [Fin.exists_fin_succ, eq_comm]
  have e2 : (fun i => ∑ j, q (π i) (π j) • (p ∘ π) j) = (fun i => ∑ j, q i j • p j) ∘ π := by
    ext1 i; exact Equiv.sum_comp π fun j => q (π i) j • p j
  have e3 : ∑ l, (t ∘ π) l • (p ∘ π) l = ∑ l, t l • p l := Equiv.sum_comp π fun l => t l • p l
  rw [image_pt, image_pt, e2, e3, e, e, ← image_image, ← image_image, image_univ_of_surjective π.surjective]

theorem Valid.perm (V : Valid p q n c h t) (π : Equiv.Perm (Fin 3)) : Valid (p ∘ π) (fun i j => q (π i) (π j)) (fun i j => n (π i) (π j)) (c ∘ π) (h ∘ π) (t ∘ π) where
  ind := V.ind.comp _ π.injective
  shape := V.shape.perm π
  top i := ⟨(V.top _).1, (Equiv.sum_comp π fun m => h m * q (π i) m).trans (V.top _).2⟩
  F0 := (Equiv.sum_comp π t).trans_lt V.F0
  c0 l := by rw [show ∑ m, (t ∘ π) m = ∑ m, t m from Equiv.sum_comp π t]; exact V.c0 _
  n0 l := (Equiv.sum_comp π fun m => n (π l) m * t m).trans_lt (V.n0 _)
  h0 := (Equiv.sum_comp π fun m => h m * t m).trans_lt V.h0

theorem Valid.neg (V : Valid p q n c h t) : Valid (fun i => -p i) q n c h t where
  ind := by
    convert V.ind.units_smul fun _ => (-1 : ℝˣ) using 1
    ext1 i; simp
  shape := V.shape
  top := V.top
  F0 := V.F0
  c0 := V.c0
  n0 := V.n0
  h0 := V.h0

/-- We can assume that the three edges have a positive determinant. -/
theorem of_det (C : (Fin 3 → ℝ³) → Prop) (hC : ∀ p, C p → C fun i => -p i) (V : Valid p q n c h t) (h0 : C p)
    (main : ∀ p, C p → Valid p q n c h t → 0 < det3 (p 0) (p 1) (p 2) → IsLocallyRupert (univ.image (pt p q t))) : IsLocallyRupert (univ.image (pt p q t)) := by
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct V.ind (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hD with hD | hD
  · have := main _ (hC p h0) V.neg (by rw [det_neg]; linarith)
    refine of_neg ?_
    rwa [show (fun i => -pt p q t i) = pt (fun i => -p i) q t from funext fun i => (dir_neg' _).symm]
  · exact main p h0 V hD

/-! ## The signs of the faces -/

/-- The face at the new tip without `p l`. The numbers `T`, `F`, `G`, `M` are the products of the outer normals with the direction, up to positive factors. -/
def T (t : Fin 3 → ℝ) (l : Fin 3) (v : Fin 3 → ℝ) : ℝ := -((1 - ∑ m, t m) * v l + (∑ m, v m) * t l)

/-- The face with `A l` that is next to the tip. -/
def F (c : Fin 3 → ℝ) (l : Fin 3) (v : Fin 3 → ℝ) : ℝ := c l * ∑ m, v m - v l

/-- The face with `p l` and two of the `A m`. -/
def G (n : Fin 3 → Fin 3 → ℝ) (l : Fin 3) (v : Fin 3 → ℝ) : ℝ := ∑ m, n l m * v m

/-- The face `A 0`, `A 1`, `A 2`. -/
def M (h : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ := ∑ m, h m * v m

/-- The face is visible after a small tilt of `v` toward `w`. -/
abbrev Vis (X : (Fin 3 → ℝ) → ℝ) (v w : Fin 3 → ℝ) : Prop := 0 < X v ∨ X v = 0 ∧ 0 < X w

/-- The face is hidden after a small tilt of `v` toward `w`. -/
abbrev Hid (X : (Fin 3 → ℝ) → ℝ) (v w : Fin 3 → ℝ) : Prop := X v < 0 ∨ X v = 0 ∧ X w < 0

/-- The edge from `a` to `b` is between the faces `X` and `Y`. -/
def Edge (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (X Y : (Fin 3 → ℝ) → ℝ) (a b : Fin 7) : Prop :=
  ∀ v w, (Vis X v w → Hid Y v w → Side (pt p q t) (dir p v) (dir p w) a b) ∧ (Vis Y v w → Hid X v w → Side (pt p q t) (dir p v) (dir p w) b a)

theorem edge_of {X Y : (Fin 3 → ℝ) → ℝ} {a b : Fin 7} (hX : ∀ v, X (-v) = -X v) (hY : ∀ v, Y (-v) = -Y v) (H : ∀ v w, Vis X v w → Hid Y v w → Side (pt p q t) (dir p v) (dir p w) a b) : Edge p q t X Y a b := by
  refine fun v w => ⟨H v w, fun h1 h2 => side_rev ?_⟩
  rw [← dir_neg, ← dir_neg]
  refine H _ _ ?_ ?_
  · rw [Vis, hX, hX]; exact h2.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [Hid, hY, hY]; exact h1.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩

theorem T_neg (l : Fin 3) (v : Fin 3 → ℝ) : T t l (-v) = -T t l v := by simp [T]; ring
theorem F_neg (l : Fin 3) (v : Fin 3 → ℝ) : F c l (-v) = -F c l v := by simp [F]; ring
theorem G_neg (l : Fin 3) (v : Fin 3 → ℝ) : G n l (-v) = -G n l v := by simp [G]
theorem M_neg (v : Fin 3 → ℝ) : M h (-v) = -M h v := by simp [M]

/-- The edges that occur in the outlines below. -/
structure Edges (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c h t : Fin 3 → ℝ) : Prop where
  e01 : Edge p q t (F c 2) (T t 2) 0 1
  e12 : Edge p q t (F c 0) (T t 0) 1 2
  e20 : Edge p q t (F c 1) (T t 1) 2 0
  e13 : Edge p q t (G n 1) (F c 0) 1 3
  e32 : Edge p q t (G n 2) (F c 0) 3 2
  e24 : Edge p q t (G n 2) (F c 1) 2 4
  e40 : Edge p q t (G n 0) (F c 1) 4 0
  e34 : Edge p q t (M h) (G n 2) 3 4
  e61 : Edge p q t (T t 2) (T t 0) 6 1
  e60 : Edge p q t (T t 1) (T t 2) 6 0
  e26 : Edge p q t (T t 1) (T t 0) 2 6

theorem side_shift {x : Fin 7 → ℝ³} {O u v : ℝ³} {r : ℝ} (r0 : 0 < r) {a b : Fin 7} (h : Side (fun i => x i - O) (r • u) (r • v) a b) : Side x u v a b := by
  obtain ⟨N, N', s, s', h1, h2, h3, h4, h5, h6⟩ := h
  have K : ∀ {s m}, IsOuterNormal (fun i => x i - O) s m → IsOuterNormal x s m := fun h i hi j => by
    have := h i hi j
    simp only [inner_sub_right] at this
    exact ⟨fun a => by linarith [this.1 a], fun a => by linarith [this.2 a]⟩
  simp only [real_inner_smul_right] at h5 h6
  refine ⟨N, N', s, s', K h1, K h2, h3, by rwa [sub_sub_sub_cancel_right] at h4, ?_, ?_⟩
  · exact h5.imp (fun h => pos_of_mul_pos_right h r0.le) fun h => ⟨(mul_eq_zero.1 h.1).resolve_left r0.ne', pos_of_mul_pos_right h.2 r0.le⟩
  · refine h6.imp (fun h => ?_) fun h => ⟨(mul_eq_zero.1 h.1).resolve_left r0.ne', ?_⟩
    · by_contra! k; linarith [mul_nonneg r0.le k]
    · by_contra! k; linarith [mul_nonneg r0.le k, h.2]

theorem vis_of {N a b : ℝ³} {X : (Fin 3 → ℝ) → ℝ} (H : ∃ κ : ℝ, 0 < κ ∧ ⟪N, a⟫ = κ * X v ∧ ⟪N, b⟫ = κ * X w) (h : Vis X v w) : 0 < ⟪N, a⟫ ∨ ⟪N, a⟫ = 0 ∧ 0 < ⟪N, b⟫ := by
  obtain ⟨κ, k0, h1, h2⟩ := H
  rw [h1, h2]
  exact h.imp (mul_pos k0) fun h => ⟨by rw [h.1, mul_zero], mul_pos k0 h.2⟩

theorem hid_of {N a b : ℝ³} {X : (Fin 3 → ℝ) → ℝ} (H : ∃ κ : ℝ, 0 < κ ∧ ⟪N, a⟫ = κ * X v ∧ ⟪N, b⟫ = κ * X w) (h : Hid X v w) : ⟪N, a⟫ < 0 ∨ ⟪N, a⟫ = 0 ∧ ⟪N, b⟫ < 0 := by
  obtain ⟨κ, k0, h1, h2⟩ := H
  rw [h1, h2]
  exact h.imp (mul_neg_of_pos_of_neg k0) fun h => ⟨by rw [h.1, mul_zero], mul_neg_of_pos_of_neg k0 h.2⟩

theorem value_F {r C c' t' v' s y₁ y₂ : ℝ} (hC : 0 < C) (e : C = r * c' + t') (hs : r * v' + s * t' + y₁ + y₂ = s) : (r * v' + s * t') * (1 - 1 / C) + y₁ + y₂ = r / C * (c' * s - v') := by
  have : (r * v' + s * t') * (1 - 1 / C) + y₁ + y₂ = s - (r * v' + s * t') / C := by linear_combination hs
  rw [this]; field_simp; rw [e]; ring

theorem value_G {r β s : ℝ} (a t : Fin 3 → ℝ) (v : Fin 3 → ℝ) (hr : r = 1 - ∑ m, t m) (hs : s = ∑ m, v m) (hβ : β = ∑ m, a m * t m) (h1 : 0 < 1 - β) :
    (r * v 0 + s * t 0) * ((a 0 - β) / (1 - β)) + (r * v 1 + s * t 1) * ((a 1 - β) / (1 - β)) + (r * v 2 + s * t 2) * ((a 2 - β) / (1 - β)) = r / (1 - β) * ∑ m, a m * v m := by
  rw [Fin.sum_univ_three] at hr hs hβ ⊢
  field_simp
  rw [hr, hs]
  linear_combination (-(v 0 + v 1 + v 2)) * hβ

theorem Valid.edges (V : Valid p q n c h t) (hD : 0 < det3 (p 0) (p 1) (p 2)) : Edges p q n c h t := by
  have r0 := sub_pos.2 V.F0
  obtain ⟨p', hp'⟩ : ∃ p' : Fin 3 → ℝ³, p' = fun m => p m - ∑ l, t l • p l := ⟨_, rfl⟩
  have hD' : 0 < det3 (p' 0) (p' 1) (p' 2) := by
    have : det3 (p' 0) (p' 1) (p' 2) = (1 - ∑ m, t m) * det3 (p 0) (p 1) (p 2) := by
      rw [hp']; simp only [Fin.sum_univ_three, det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact mul_pos r0 hD
  obtain ⟨τ, f, g, m, Mo⟩ := exists_model V.shape_low V.top_low hD'
  have ex : pts p' (low q t) = fun a => pt p q t a - ∑ l, t l • p l := by
    ext1 a
    obtain ⟨h0, h1, h2⟩ := pt_first (p := p) (q := q) (t := t)
    fin_cases a
    · change p' 0 = pt p q t 0 - _; rw [h0, hp']
    · change p' 1 = pt p q t 1 - _; rw [h1, hp']
    · change p' 2 = pt p q t 2 - _; rw [h2, hp']
    · change ∑ j, low q t 0 j • p' j = _; rw [hp']; exact from_tip_low V.F0 0
    · change ∑ j, low q t 1 j • p' j = _; rw [hp']; exact from_tip_low V.F0 1
    · change ∑ j, low q t 2 j • p' j = _; rw [hp']; exact from_tip_low V.F0 2
    · exact (sub_self _).symm
  have hdet : 0 < det3 (pts p' (low q t) 0 - pts p' (low q t) 6) (pts p' (low q t) 1 - pts p' (low q t) 6) (pts p' (low q t) 2 - pts p' (low q t) 6) := Mo.det
  obtain ⟨H, S, -, htop, ntop, gn, ⟨fn0, fn1, fn2⟩, mn0, mn1, mn2⟩ := Mo
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have hu : ∀ v : Fin 3 → ℝ, (1 - ∑ m, t m) • dir p v = ((1 - ∑ m, t m) * v 0 + (∑ m, v m) * t 0) • (pts p' (low q t) 0 - pts p' (low q t) 6) +
      ((1 - ∑ m, t m) * v 1 + (∑ m, v m) * t 1) • (pts p' (low q t) 1 - pts p' (low q t) 6) + ((1 - ∑ m, t m) * v 2 + (∑ m, v m) * t 2) • (pts p' (low q t) 2 - pts p' (low q t) 6) := fun v => by
    rw [show pts p' (low q t) 0 - pts p' (low q t) 6 = p' 0 from sub_zero _, show pts p' (low q t) 1 - pts p' (low q t) 6 = p' 1 from sub_zero _, show pts p' (low q t) 2 - pts p' (low q t) 6 = p' 2 from sub_zero _, hp', dir]
    simp only [Fin.sum_univ_three]
    module
  have hs : ∀ v : Fin 3 → ℝ, ((1 - ∑ m, t m) * v 0 + (∑ m, v m) * t 0) + ((1 - ∑ m, t m) * v 1 + (∑ m, v m) * t 1) + ((1 - ∑ m, t m) * v 2 + (∑ m, v m) * t 2) = ∑ m, v m := fun v => by
    simp only [Fin.sum_univ_three]; ring
  have vT0 : ∀ v, ⟪τ 0, (1 - ∑ m, t m) • dir p v⟫ = 1 * T t 0 v := fun v => by rw [hu, comb, H.nt0, t1, t2, T]; ring
  have vT1 : ∀ v, ⟪τ 1, (1 - ∑ m, t m) • dir p v⟫ = 1 * T t 1 v := fun v => by rw [hu, comb, H.nt1, t3, t4, T]; ring
  have vT2 : ∀ v, ⟪τ 2, (1 - ∑ m, t m) • dir p v⟫ = 1 * T t 2 v := fun v => by rw [hu, comb, H.nt2, t5, t6, T]; ring
  have vF0 : ∀ v, ⟪f 0, (1 - ∑ m, t m) • dir p v⟫ = (1 - ∑ m, t m) / ((1 - ∑ m, t m) * c 0 + t 0) * F c 0 v := fun v => by
    rw [hu, comb, H.nf0, a1, fn0, mul_one, mul_one]; exact value_F (V.c0 0) rfl (hs v)
  have vF1 : ∀ v, ⟪f 1, (1 - ∑ m, t m) • dir p v⟫ = (1 - ∑ m, t m) / ((1 - ∑ m, t m) * c 1 + t 1) * F c 1 v := fun v => by
    rw [hu, comb, H.nf1, a2, fn1, mul_one, mul_one, F, ← value_F (V.c0 1) rfl (y₁ := (1 - ∑ m, t m) * v 0 + (∑ m, v m) * t 0) (y₂ := (1 - ∑ m, t m) * v 2 + (∑ m, v m) * t 2) (by linarith [hs v])]; ring
  have vF2 : ∀ v, ⟪f 2, (1 - ∑ m, t m) • dir p v⟫ = (1 - ∑ m, t m) / ((1 - ∑ m, t m) * c 2 + t 2) * F c 2 v := fun v => by
    rw [hu, comb, H.nf2, a3, fn2, mul_one, mul_one, F, ← value_F (V.c0 2) rfl (y₁ := (1 - ∑ m, t m) * v 0 + (∑ m, v m) * t 0) (y₂ := (1 - ∑ m, t m) * v 1 + (∑ m, v m) * t 1) (by linarith [hs v])]; ring
  have vG : ∀ l v, ⟪g l, (1 - ∑ m, t m) • dir p v⟫ = (1 - ∑ m, t m) / (1 - ∑ m, n l m * t m) * G n l v := fun l v => by
    rw [hu, comb, (gn l).1, (gn l).2.1, (gn l).2.2]; exact value_G (n l) t v rfl rfl rfl (sub_pos.2 (V.n0 l))
  have vM : ∀ v, ⟪m, (1 - ∑ m, t m) • dir p v⟫ = (1 - ∑ m, t m) / (1 - ∑ m, h m * t m) * M h v := fun v => by
    rw [hu, comb, mn0, mn1, mn2]; exact value_G h t v rfl rfl rfl (sub_pos.2 V.h0)
  have kF : ∀ l, 0 < (1 - ∑ m, t m) / ((1 - ∑ m, t m) * c l + t l) := fun l => div_pos r0 (V.c0 l)
  have kG : ∀ l, 0 < (1 - ∑ m, t m) / (1 - ∑ m, n l m * t m) := fun l => div_pos r0 (sub_pos.2 (V.n0 l))
  have kM : 0 < (1 - ∑ m, t m) / (1 - ∑ m, h m * t m) := div_pos r0 (sub_pos.2 V.h0)
  have b := fun v w : Fin 3 → ℝ => H.sides hdet ((1 - ∑ m, t m) • dir p v) ((1 - ∑ m, t m) • dir p w)
  have b' := fun v w : Fin 3 → ℝ => H.sides' hdet ((1 - ∑ m, t m) • dir p v) ((1 - ∑ m, t m) • dir p w)
  have b2 := fun v w : Fin 3 → ℝ => side34 H hdet htop ntop ((1 - ∑ m, t m) • dir p v) ((1 - ∑ m, t m) • dir p w)
  rw [ex] at b b' b2
  constructor
  · exact edge_of (F_neg 2) (T_neg 2) fun v w h1 h2 => side_shift r0 ((b v w).1 (vis_of ⟨_, kF 2, vF2 v, vF2 w⟩ h1) (hid_of ⟨_, one_pos, vT2 v, vT2 w⟩ h2))
  · exact edge_of (F_neg 0) (T_neg 0) fun v w h1 h2 => side_shift r0 ((b' v w).1 (vis_of ⟨_, kF 0, vF0 v, vF0 w⟩ h1) (hid_of ⟨_, one_pos, vT0 v, vT0 w⟩ h2))
  · exact edge_of (F_neg 1) (T_neg 1) fun v w h1 h2 => side_shift r0 ((b v w).2.2.2.1 (vis_of ⟨_, kF 1, vF1 v, vF1 w⟩ h1) (hid_of ⟨_, one_pos, vT1 v, vT1 w⟩ h2))
  · exact edge_of (G_neg 1) (F_neg 0) fun v w h1 h2 => side_shift r0 ((b v w).2.1 (vis_of ⟨_, kG 1, vG 1 v, vG 1 w⟩ h1) (hid_of ⟨_, kF 0, vF0 v, vF0 w⟩ h2))
  · exact edge_of (G_neg 2) (F_neg 0) fun v w h1 h2 => side_shift r0 ((b v w).2.2.1 (vis_of ⟨_, kG 2, vG 2 v, vG 2 w⟩ h1) (hid_of ⟨_, kF 0, vF0 v, vF0 w⟩ h2))
  · exact edge_of (G_neg 2) (F_neg 1) fun v w h1 h2 => side_shift r0 ((b v w).2.2.2.2.1 (vis_of ⟨_, kG 2, vG 2 v, vG 2 w⟩ h1) (hid_of ⟨_, kF 1, vF1 v, vF1 w⟩ h2))
  · exact edge_of (G_neg 0) (F_neg 1) fun v w h1 h2 => side_shift r0 ((b v w).2.2.2.2.2.1 (vis_of ⟨_, kG 0, vG 0 v, vG 0 w⟩ h1) (hid_of ⟨_, kF 1, vF1 v, vF1 w⟩ h2))
  · exact edge_of M_neg (G_neg 2) fun v w h1 h2 => side_shift r0 (b2 v w (vis_of ⟨_, kM, vM v, vM w⟩ h1) (hid_of ⟨_, kG 2, vG 2 v, vG 2 w⟩ h2))
  · exact edge_of (T_neg 2) (T_neg 0) fun v w h1 h2 => side_shift r0 ((b v w).2.2.2.2.2.2.1 (vis_of ⟨_, one_pos, vT2 v, vT2 w⟩ h1) (hid_of ⟨_, one_pos, vT0 v, vT0 w⟩ h2))
  · exact edge_of (T_neg 1) (T_neg 2) fun v w h1 h2 => side_shift r0 ((b' v w).2.2.2 (vis_of ⟨_, one_pos, vT1 v, vT1 w⟩ h1) (hid_of ⟨_, one_pos, vT2 v, vT2 w⟩ h2))
  · exact edge_of (T_neg 1) (T_neg 0) fun v w h1 h2 => side_shift r0 ((b v w).2.2.2.2.2.2.2 (vis_of ⟨_, one_pos, vT1 v, vT1 w⟩ h1) (hid_of ⟨_, one_pos, vT0 v, vT0 w⟩ h2))

/-! ## Unimodality, and the level line -/

/-- After a small tilt of `v` toward `w`, the vertex `a` is lower than `b`. -/
abbrev Lower (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (t v w : Fin 3 → ℝ) (a b : Fin 7) : Prop :=
  0 < ⟪pt p q t b - pt p q t a, dir p v⟫ ∨ ⟪pt p q t b - pt p q t a, dir p v⟫ = 0 ∧ 0 < ⟪pt p q t b - pt p q t a, dir p w⟫

theorem unimodal {k : ℕ} {l : Fin (k + 3) → Fin 7} (hl : Function.Injective l) (hs : ∀ i, Side (pt p q t) (dir p v) (dir p w) (l i) (l (i + 1))) (m : Fin (k + 3))
    (hp : ∀ i, i ≠ m → i ≠ m + 1 → Lower p q t v w (l i) (l (i - 1)) ∨ Lower p q t v w (l i) (l (i + 1))) : IsLocallyRupert (univ.image (pt p q t)) := by
  have a1 := eventually_all.2 fun i => side_near (hs i)
  have a2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ i, i ≠ m → i ≠ m + 1 → ⟪pt p q t (l i), dir p v + s • dir p w⟫ < ⟪pt p q t (l (i - 1)), dir p v + s • dir p w⟫ ∨
      ⟪pt p q t (l i), dir p v + s • dir p w⟫ < ⟪pt p q t (l (i + 1)), dir p v + s • dir p w⟫ := by
    refine eventually_all.2 fun i => ?_
    by_cases h1 : i = m
    · exact .of_forall fun s h => absurd h1 h
    by_cases h2 : i = m + 1
    · exact .of_forall fun s _ h => absurd h2 h
    rcases hp i h1 h2 with h | h
    · filter_upwards [pos_near h] with s hs _ _
      rw [inner_sub_left] at hs; exact .inl (by linarith)
    · filter_upwards [pos_near h] with s hs _ _
      rw [inner_sub_left] at hs; exact .inr (by linarith)
  obtain ⟨s, h1, h2⟩ := (a1.and a2).exists
  exact LeverPentagon.locallyRupert_of_outline (by omega) hl (outline_of_sides h1) m h2

theorem det_same (a b d u : ℝ³) : det3 (b - a) (d - a) u = det3 (b - a) (d - b) u := by simp only [det3, PiLp.sub_apply]; ring

theorem level_line {k a : ℕ} {l : Fin (k + 4) → Fin 7} (hx : Function.Injective (pt p q t)) (hl : Function.Injective l) (hs : ∀ i, Side (pt p q t) (dir p v) 0 (l i) (l (i + 1)))
    (a1 : 1 ≤ a) (ak : a + 1 < k + 4) (up : ∀ i : Fin (k + 4), 1 ≤ i.val → i.val ≤ a → 0 < ⟪pt p q t (l i) - pt p q t (l 0), dir p v⟫)
    (down : ∀ i : Fin (k + 4), a < i.val → ⟪pt p q t (l i) - pt p q t (l 0), dir p v⟫ < 0)
    (d1 : det3 (pt p q t (l ((a + 1 : ℕ) : Fin (k + 4))) - pt p q t (l ((a : ℕ) : Fin (k + 4)))) (pt p q t (l 1) - pt p q t (l 0)) (dir p v) ≤ 0)
    (d2 : det3 (pt p q t (l ((a + 1 : ℕ) : Fin (k + 4))) - pt p q t (l ((a : ℕ) : Fin (k + 4)))) (pt p q t (l (Fin.last _)) - pt p q t (l 0)) (dir p v) ≤ 0) : IsLocallyRupert (univ.image (pt p q t)) := by
  have val : ∀ i < k + 4, ((i : ℕ) : Fin (k + 4)).val = i := fun i hi => by rw [Fin.val_natCast, Nat.mod_eq_of_lt hi]
  refine levelLineOfRimIsLocallyRupert _ (dir p v) (-1) (k + 4) a (fun i => pt p q t (l ((i : ℕ) : Fin (k + 4)))) a1 ak ?_ (fun i _ => mem_image_of_mem _ (mem_univ _)) (fun i hi j hj e => ?_) (fun i _ y hy h1 h2 => ?_)
    (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ ?_
  · simp only [Fin.natCast_self, Nat.cast_zero]
  · have := congrArg Fin.val (hl (hx e))
    rwa [val i hi, val j hj] at this
  · obtain ⟨b, -, rfl⟩ := mem_image.1 hy
    simp only [Nat.cast_add, Nat.cast_one] at h2 ⊢
    rw [det_same]
    exact turn_pos (hs _) (fun e => h1 (by rw [e])) fun e => h2 (by rw [e])
  · have := up i (by rw [val i (by omega)]; exact h1) (by rw [val i (by omega)]; exact h2)
    simp only [Nat.cast_zero]
    rw [real_inner_comm]; linarith
  · have := down i (by rw [val i (by omega)]; exact h1)
    simp only [Nat.cast_zero]
    rw [real_inner_comm]; linarith
  · simpa only [Nat.cast_zero, Nat.cast_one] using d1
  · have : ((k + 4 - 1 : ℕ) : Fin (k + 4)) = Fin.last _ := Fin.ext (by rw [val _ (by omega)]; rfl)
    simpa only [Nat.cast_zero, this] using d2

/-- For perpendicular edges the height is a sum. -/
theorem height (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (a b : Fin 7) (v : Fin 3 → ℝ) : ⟪pt p q t b - pt p q t a, dir p v⟫ = ∑ l, (co q t b l - co q t a l) * v l * ‖p l‖ ^ 2 := by
  rw [pt, pt, dir_sub, dir, dir]
  simp only [Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr 0 1 (by decide), hr 1 0 (by decide), hr 0 2 (by decide), hr 2 0 (by decide), hr 1 2 (by decide), hr 2 1 (by decide),
    real_inner_self_eq_norm_sq, Pi.sub_apply]
  ring

theorem Valid.injective (V : Valid p q n c h t) : Function.Injective (pt p q t) := by
  have hD := DistortedTriangle.det3_ne_zero_of_distinct (low_independent V.ind V.F0) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨τ, f, g, H, -⟩ := V.shape_low.solid (p := fun m => p m - ∑ l, t l • p l) hD
  intro a b e
  refine H.injective ?_
  have K : ∀ a, pts (fun m => p m - ∑ l, t l • p l) (low q t) a = pt p q t a - ∑ l, t l • p l := fun a => by
    obtain ⟨h0, h1, h2⟩ := pt_first (p := p) (q := q) (t := t)
    fin_cases a
    · change _ = pt p q t 0 - _; rw [h0]; rfl
    · change _ = pt p q t 1 - _; rw [h1]; rfl
    · change _ = pt p q t 2 - _; rw [h2]; rfl
    · exact from_tip_low V.F0 0
    · exact from_tip_low V.F0 1
    · exact from_tip_low V.F0 2
    · exact (sub_self _).symm
  rw [K, K, e]

end MinimalityExtra.LowerTips
