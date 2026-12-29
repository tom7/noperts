module

public import MinimalityExtra.LargeCoordinates
public import MinimalityExtra.TipBelow
public import MinimalityExtra.EdgeViewLevelLine
public import MinimalityExtra.EdgeViewFarCorner

/-!
# Right angles at the tip, and one coefficient larger than one

The solid is `tipAndTwoTriangles p q`, as in `LargeCoordinates.lean`. All conditions are inequalities for the coefficients `q`. The lengths of the edges at the tip do not occur in them.

- `four`: an outline with four corners, where one determinant says which diagonal is higher. Four comparisons of heights follow, or the view is unimodal. The tip is hidden and can be replaced (`Opens`).
- `frame`: all orders of the indices, and both orientations. `Every p q`: every solid between the six other vertices and the hull is locally Rupert.
- `Nine.pierce`, `pierce_row`: the view through two piercing points. `plane_value`: the signs of the faces in this view, as inequalities for `q`.
- `view_row`: any view with the outline `p j`, `p k`, `A j`, `A k` (`LargeCoordinates.View`).
- `large_row`: the view that exists if `q i j` is larger than `1`. It is a limit of views as in `view_row`.
- `piercing_or_view`, `large`, `large_simple`: right angles at the tip.
- `model_edge`, `edge`: the view along an edge of the triangle `p 0`, `p 1`, `p 2`.
- `minor`, `order`, `orientation`: the faces give the signs of some polynomials in `q`. The determinant of `q` is positive.
- `row_and_edge`: the view through two piercing points gives a bound for a ratio of lengths, and this is enough for the view along an edge.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeEntry

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates

variable {x : Fin 7 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {p : Fin 3 → ℝ³} {u v m : ℝ³} {c h r : Fin 3 → ℝ} {i j k : Fin 3}

/-! ## An outline with four corners -/

/-- **The order of the heights on an outline with four corners.** The outline next to `u` is `a`, `b`, `c`, `d`, and the diagonal from `b` to `d` is not below the other one where the two cross. If one of `b`, `d` is lower than one of `a`, `c`, then the view is unimodal. The tip is hidden, so it can be replaced. -/
theorem four (hx : Function.Injective x) {a b c d : Fin 7} (hn : Function.Injective ![a, b, c, d]) (h6 : ∀ i, ![a, b, c, d] i ≠ 6) (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d a)
    (hd : 0 ≤ det3 (x b - x a) (x c - x a) (x d - x a))
    (hs : ⟪x b - x 6, u⟫ < ⟪x a - x 6, u⟫ ∨ ⟪x b - x 6, u⟫ < ⟪x c - x 6, u⟫ ∨ ⟪x d - x 6, u⟫ < ⟪x a - x 6, u⟫ ∨ ⟪x d - x 6, u⟫ < ⟪x c - x 6, u⟫) : Opens x := by
  have near : ∀ m n : Fin 7, ⟪x m - x 6, u⟫ < ⟪x n - x 6, u⟫ → ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪x m - x 6, u + s • v⟫ < ⟪x n - x 6, u + s • v⟫ := fun m n h => by
    have := pos_near (N := (x n - x 6) - (x m - x 6)) (u := u) (v := v) (.inl (by rw [inner_sub_left (x n - x 6)]; linarith))
    filter_upwards [this] with s hs
    rw [inner_sub_left (x n - x 6)] at hs
    linarith
  have near' : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪x b - x 6, u + s • v⟫ < ⟪x a - x 6, u + s • v⟫ ∨ ⟪x b - x 6, u + s • v⟫ < ⟪x c - x 6, u + s • v⟫ ∨ ⟪x d - x 6, u + s • v⟫ < ⟪x a - x 6, u + s • v⟫ ∨ ⟪x d - x 6, u + s • v⟫ < ⟪x c - x 6, u + s • v⟫ := by
    rcases hs with h | h | h | h
    · exact (near _ _ h).mono fun _ => .inl
    · exact (near _ _ h).mono fun _ h => .inr (.inl h)
    · exact (near _ _ h).mono fun _ h => .inr (.inr (.inl h))
    · exact (near _ _ h).mono fun _ h => .inr (.inr (.inr h))
  obtain ⟨s, k1, k2, k3, k4, k5⟩ := (((side_near h1).and ((side_near h2).and ((side_near h3).and ((side_near h4).and near'))))).exists
  have ne : ∀ i j : Fin 4, i ≠ j → ![a, b, c, d] i ≠ ![a, b, c, d] j := fun i j h => hn.ne h
  have T1 := turn_pos k3 (ne 1 2 (by decide)) (ne 1 3 (by decide))
  have T2 := turn_pos k1 (ne 3 0 (by decide)) (ne 3 1 (by decide))
  have T3 := turn_pos k3 (ne 0 2 (by decide)) (ne 0 3 (by decide))
  have T4 := turn_pos k1 (ne 2 0 (by decide)) (ne 2 1 (by decide))
  have hw : u + s • v ≠ 0 := fun h => by rw [h] at T1; simp [det3] at T1
  change 0 < det3 (x d - x c) (x b - x d) _ at T1
  change 0 < det3 (x b - x a) (x d - x b) _ at T2
  change 0 < det3 (x d - x c) (x a - x d) _ at T3
  change 0 < det3 (x b - x a) (x c - x b) _ at T4
  refine fun V hV => rim4_of hx hw a b c d hn (hV.path h6) k1 k2 k3 k4 (fun i1 i2 i3 i4 => ?_) fun i1 i2 i3 i4 => ?_
  swap
  · rcases k5 with h | h | h | h <;> linarith
  have C := crossing (x a - x 6) (x b - x 6) (x c - x 6) (x d - x 6) (u + s • v)
  simp only [sub_sub_sub_cancel_right] at C
  have S : det3 (x d - x c) (x b - x d) (u + s • v) + det3 (x b - x a) (x d - x b) (u + s • v) = det3 (x d - x c) (x a - x d) (u + s • v) + det3 (x b - x a) (x c - x b) (u + s • v) := by
    simp only [det3, PiLp.sub_apply]; ring
  have G := mul_nonneg hd (real_inner_self_nonneg (x := u + s • v))
  generalize det3 (x d - x c) (x b - x d) (u + s • v) = α at *
  generalize det3 (x b - x a) (x d - x b) (u + s • v) = β at *
  generalize det3 (x d - x c) (x a - x d) (u + s • v) = γ at *
  generalize det3 (x b - x a) (x c - x b) (u + s • v) = δ at *
  generalize ⟪x a - x 6, u + s • v⟫ = Ha at *
  generalize ⟪x b - x 6, u + s • v⟫ = Hb at *
  generalize ⟪x c - x 6, u + s • v⟫ = Hc at *
  generalize ⟪x d - x 6, u + s • v⟫ = Hd at *
  have e : (α + β) * (α * Ha + β * Hc - γ * Hb - δ * Hd) = γ * α * (Ha - Hb) + γ * β * (Hc - Hb) + δ * α * (Ha - Hd) + δ * β * (Hc - Hd) := by
    have : α = γ + δ - β := by linarith
    rw [this]; ring
  have p1 := mul_nonneg (mul_pos T3 T1).le (sub_nonneg.2 i1)
  have p2 := mul_nonneg (mul_pos T3 T2).le (sub_nonneg.2 i3)
  have p3 := mul_nonneg (mul_pos T4 T1).le (sub_nonneg.2 i2)
  have p4 := mul_nonneg (mul_pos T4 T2).le (sub_nonneg.2 i4)
  have p5 : (α + β) * (α * Ha + β * Hc - γ * Hb - δ * Hd) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (add_pos T1 T2).le (by rw [C]; linarith)
  rcases k5 with h | h | h | h
  · linarith [mul_pos (mul_pos T3 T1) (sub_pos.2 h)]
  · linarith [mul_pos (mul_pos T3 T2) (sub_pos.2 h)]
  · linarith [mul_pos (mul_pos T4 T1) (sub_pos.2 h)]
  · linarith [mul_pos (mul_pos T4 T2) (sub_pos.2 h)]

theorem sum_vec (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → ℝ³) : ∑ l, F l = F i + F j + F k := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  rw [← Equiv.sum_comp π, Fin.sum_univ_three]

/-! ## The solid with nine faces, for all orders and both orientations -/

/-- The solid with the outer normals of its nine faces, and the values of the normals at the three edges of the tip. -/
structure Nine (x : Fin 7 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (t f g : Fin 3 → ℝ³) : Prop where
  solid : Solid x q t f g
  shape : Shape q n c
  det : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)
  gn : ∀ i, ⟪g i, x 0 - x 6⟫ = n i 0 ∧ ⟪g i, x 1 - x 6⟫ = n i 1 ∧ ⟪g i, x 2 - x 6⟫ = n i 2
  fn : ⟪f 0, x 0 - x 6⟫ = 1 - 1 / c 0 ∧ ⟪f 1, x 1 - x 6⟫ = 1 - 1 / c 1 ∧ ⟪f 2, x 2 - x 6⟫ = 1 - 1 / c 2

/-- The solid is locally Rupert, and the tip can be replaced by any points of the solid. -/
def Every (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ V : Finset ℝ³, (∀ l, p l ∈ V) → (∀ l, ∑ m, q l m • p m ∈ V) → (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³) → IsLocallyRupert V

theorem Every.self (h : Every p q) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  refine h _ (fun l => ?_) (fun l => ?_) (subset_convexHull ℝ _)
  · fin_cases l <;> simp [tipAndTwoTriangles]
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))

theorem every_of_opens (h : Opens (pts p q)) : Every p q := fun V h1 h2 h3 => by
  refine h.between (fun i hi => ?_) ?_
  · fin_cases i
    exacts [h1 0, h1 1, h1 2, h2 0, h2 1, h2 2, absurd rfl hi]
  · rwa [← image_pts, Finset.coe_image, Finset.coe_univ, Set.image_univ] at h3

theorem every_perm (π : Equiv.Perm (Fin 3)) (h : Every (p ∘ π) fun i j => q (π i) (π j)) : Every p q := fun V h1 h2 h3 => by
  refine h V (fun l => h1 _) (fun l => ?_) ?_
  · have := h2 (π l)
    rwa [← Equiv.sum_comp π fun m => q (π l) m • p m] at this
  · rw [points_perm]; exact h3

/-- We can assume that the indices are `0`, `1`, `2` and that the three edges at the tip have a positive determinant. The factor `σ` is `1` or `-1`. -/
theorem frame (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ (π : Equiv.Perm (Fin 3)) (σ : ℝ) (x : Fin 7 → ℝ³) (t f g : Fin 3 → ℝ³), (π 0 = i ∧ π 1 = j ∧ π 2 = k) ∧ σ * σ = 1 ∧ Nine x (fun a b => q (π a) (π b)) (fun a b => n (π a) (π b)) (c ∘ π) t f g ∧
      (x 0 - x 6 = σ • p i ∧ x 1 - x 6 = σ • p j ∧ x 2 - x 6 = σ • p k) ∧ (x 3 - x 6 = σ • ∑ m, q i m • p m ∧ x 4 - x 6 = σ • ∑ m, q j m • p m ∧ x 5 - x 6 = σ • ∑ m, q k m • p m) ∧
      (Opens x → Every p q) ∧ (IsLocallyRupert (Finset.univ.image x) → IsLocallyRupert (tipAndTwoTriangles p q)) ∧
      ∀ h : Fin 3 → ℝ, (∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) → ∃ m, Model x (fun a b => q (π a) (π b)) (fun a b => n (π a) (π b)) (c ∘ π) (h ∘ π) t f g m := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  have hD : det3 (p (π 0)) (p (π 1)) (p (π 2)) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct (hp.comp _ π.injective) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨σ, hσ, pos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < det3 (σ • p (π 0)) (σ • p (π 1)) (σ • p (π 2)) := by
    rcases lt_or_gt_of_ne hD with hD | hD
    · exact ⟨-1, .inr rfl, by simp only [neg_smul, one_smul, det_neg]; linarith⟩
    · exact ⟨1, .inl rfl, by simpa only [one_smul] using hD⟩
  obtain ⟨p', hp'⟩ : ∃ p' : Fin 3 → ℝ³, p' = fun l => σ • p (π l) := ⟨_, rfl⟩
  have pos' : 0 < det3 (p' 0) (p' 1) (p' 2) := by rw [hp']; exact pos
  obtain ⟨t, f, g, H, gn, fn⟩ := (S.perm π).solid pos'.ne'
  have x0 : ∀ i, pts p' (fun a b => q (π a) (π b)) i - pts p' (fun a b => q (π a) (π b)) 6 = pts p' (fun a b => q (π a) (π b)) i := fun i => sub_zero _
  have e : ∀ l, ∑ j, q l (π j) • p' j = σ • ∑ m, q l m • p m := fun l => by
    rw [hp', Equiv.sum_comp π fun j => q l j • σ • p j, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have N : Nine (pts p' fun a b => q (π a) (π b)) (fun a b => q (π a) (π b)) (fun a b => n (π a) (π b)) (c ∘ π) t f g :=
    ⟨H, S.perm π, by rw [x0, x0, x0]; exact pos', fun i => by rw [x0, x0, x0]; exact ⟨gn i 0, gn i 1, gn i 2⟩, by rw [x0, x0, x0]; exact ⟨fn 0, fn 1, fn 2⟩⟩
  refine ⟨π, σ, _, t, f, g, ⟨rfl, rfl, rfl⟩, by rcases hσ with rfl | rfl <;> norm_num, N, ?_, ?_, fun h => every_perm π (every_of_opens ?_), fun h => ?_, fun h hh => ?_⟩
  · rw [x0, x0, x0, hp']; exact ⟨rfl, rfl, rfl⟩
  · rw [x0, x0, x0]; exact ⟨e _, e _, e _⟩
  · rcases hσ with rfl | rfl
    · simp only [one_smul] at hp'
      rw [hp'] at h; exact h
    · refine Opens.of_neg ?_
      rw [← points_neg]
      simp only [neg_smul, one_smul] at hp'
      rw [hp'] at h; exact h
  · rw [← points_perm p q π, ← image_pts]
    rcases hσ with rfl | rfl
    · simp only [one_smul] at hp'
      rw [hp'] at h; exact h
    · refine of_neg ?_
      have k := points_neg (p ∘ π) fun a b => q (π a) (π b)
      simp only [neg_smul, one_smul] at hp'
      rw [hp'] at h
      rw [← k]; exact h
  · obtain ⟨m, h1, h2, h3⟩ := exists_top (h := h ∘ π) (q := fun a b => q (π a) (π b)) pos'.ne' fun i => ⟨(hh _).1, by rw [← (hh (π i)).2]; exact Equiv.sum_comp π fun j => h j * q (π i) j⟩
    exact ⟨m, H, S.perm π, N.det, h1, h2, N.gn, N.fn, by rw [x0, x0, x0]; exact ⟨h3 0, h3 1, h3 2⟩⟩

theorem scale_inner {σ : ℝ} (hσ : σ * σ = 1) (a b : ℝ³) : ⟪σ • a, σ • b⟫ = ⟪a, b⟫ := by
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hσ, one_mul]

/-- The sum of the piercing numbers. -/
theorem sum_le (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hN : ¬ Every p q) : c i + c j + c k ≤ 1 := by
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, -, N, -, -, ho, -⟩ := frame hp S hij hjk hik
  have h := N.solid.toCap.sum_le' fun h => hN (ho h)
  have e : ∀ l, q (π l) (π l) / (q (π l) (π 0) + q (π l) (π 1) + q (π l) (π 2) - 1) = c (π l) := fun l => by
    have d := N.shape.diag l
    have R := Shape.R_pos N.shape l
    rw [Fin.sum_univ_three] at d R
    rw [div_eq_iff R.ne']; exact d.symm
  rw [e 0, e 1, e 2] at h
  exact h

/-! ## The view through two piercing points -/

/-- The outline is `x 1`, `x 2`, `x 0`, `x 5`, and the diagonal from `x 2` to `x 5` is always the higher one. -/
theorem Nine.pierce (N : Nine x q n c t f g) (hs : c 0 + c 1 + c 2 ≤ 1) (hu : u = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + (1 - c 0 - c 1) • (x 2 - x 6)) (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫)
    (h : ⟪x 2 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ ⟪x 2 - x 6, u⟫ < ⟪x 0 - x 6, u⟫ ∨ ⟪x 5 - x 6, u⟫ < ⟪x 1 - x 6, u⟫ ∨ ⟪x 5 - x 6, u⟫ < ⟪x 0 - x 6, u⟫) : Opens x := by
  obtain ⟨H, S, hD, -, f0, f1, f2⟩ := N
  have c0 := S.c_pos 0
  have c1 := S.c_pos 1
  have c2 := S.c_pos 2
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, -⟩ := H.tip
  have i0 : c 0 * (1 / c 0) = 1 := mul_one_div_cancel c0.ne'
  have i1 : c 1 * (1 / c 1) = 1 := mul_one_div_cancel c1.ne'
  have i2 : 1 < 1 / c 2 := by rw [lt_div_iff₀ c2]; linarith
  have F0 : ⟪f 0, u⟫ = 0 := by rw [hu, comb, H.nf0, a1, f0]; linarith
  have F1 : ⟪f 1, u⟫ = 0 := by rw [hu, comb, H.nf1, a2, f1]; linarith
  have F2 : ⟪f 2, u⟫ ≤ 0 := by
    have : 1 ≤ (1 - c 0 - c 1) * (1 / c 2) := by rw [mul_one_div, le_div_iff₀ c2]; linarith
    rw [hu, comb, H.nf2, a3, f2]; linarith
  have T0 : ⟪t 0, u⟫ < 0 := by rw [hu, comb, H.nt0, t1, t2]; linarith
  have T1 : ⟪t 1, u⟫ < 0 := by rw [hu, comb, H.nt1, t3, t4]; linarith
  have F2' : ⟪f 2, u⟫ < 0 ∨ ⟪f 2, u⟫ = 0 ∧ ⟪f 2, x 2 - x 6⟫ < 0 := lex_neg F2 (by rw [f2]; linarith)
  obtain ⟨-, -, -, m20, -⟩ := H.sides hD u (x 2 - x 6)
  obtain ⟨m12, m51, m05, -⟩ := H.sides' hD u (x 2 - x 6)
  refine four H.injective (a := 1) (b := 2) (c := 0) (d := 5) (by decide) (by decide) (m12 (.inr ⟨F0, by rw [a1]; exact one_pos⟩) (.inl T0)) (m20 (.inr ⟨F1, by rw [H.nf1]; exact one_pos⟩) (.inl T1)) (m05 (.inl g0) F2') (m51 (.inl g1) F2') ?_ h
  have e1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have e2 : x 0 - x 1 = (1 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (0 : ℝ) • (x 2 - x 6) := by module
  have e3 : x 5 - x 1 = q 2 0 • (x 0 - x 6) + (q 2 1 - 1) • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, H.a2]; module
  rw [e1, e2, e3, det_lin]
  refine mul_nonneg ?_ hD.le
  have := Shape.R_pos S 2
  rw [Fin.sum_univ_three] at this
  linarith

/-- The value of a plane through `A j` at the view through the piercing points of the edges `i` and `j`. -/
theorem plane_value (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {F : Fin 3 → ℝ} (hF : ∑ m, F m * q j m = 1) :
    (∑ m, q j m - 1) * (c i * F i + c j * F j + (1 - c i - c j) * F k) = (1 - F i) * (q j i - c i * (∑ m, q j m - 1)) + (1 - F k) * (q j k - (1 - c i - c j) * (∑ m, q j m - 1)) := by
  have d := S.diag j
  rw [sum_three hij hjk hik fun m => F m * q j m] at hF
  have e : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
  rw [e] at d ⊢
  linear_combination (F j - 1) * d + hF

/-- **The view through two piercing points.** -/
theorem pierce_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hN : ¬ Every p q) (g1 : (1 - c i - c j) * (∑ m, q j m - 1) < q j k) (g2 : (1 - c i - c j) * (∑ m, q i m - 1) < q i k)
    (hu : u = c i • p i + c j • p j + (1 - c i - c j) • p k) :
    (⟪p i, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪p k, u⟫) ∧ ⟪p i, u⟫ ≤ ⟪∑ m, q k m • p m, u⟫ ∧ ⟪p j, u⟫ ≤ ⟪∑ m, q k m • p m, u⟫ := by
  have hs := sum_le hp S hij hjk hik hN
  have v1 : 0 < c i * n i i + c j * n i j + (1 - c i - c j) * n i k := by
    have := plane_value S hij hjk hik (S.face i j hij).2
    refine pos_of_mul_pos_right (a := ∑ m, q j m - 1) ?_ (Shape.R_pos S j).le
    rw [this, S.one, sub_self, zero_mul, zero_add]
    exact mul_pos (sub_pos.2 (S.face i k hik).1) (sub_pos.2 g1)
  have v2 : 0 < c i * n j i + c j * n j j + (1 - c i - c j) * n j k := by
    have := plane_value S hij.symm hik hjk (S.face j i hij.symm).2
    refine pos_of_mul_pos_right (a := ∑ m, q i m - 1) ?_ (Shape.R_pos S i).le
    have e : (∑ m, q i m - 1) * (c i * n j i + c j * n j j + (1 - c i - c j) * n j k) = (1 - n j k) * (q i k - (1 - c i - c j) * (∑ m, q i m - 1)) := by
      rw [S.one] at this ⊢; linear_combination this
    rw [e]
    exact mul_pos (sub_pos.2 (S.face j k hjk).1) (sub_pos.2 g2)
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨-, -, x5⟩, ho, -⟩ := frame hp S hij hjk hik
  have eu : σ • u = (c ∘ π) 0 • (x 0 - x 6) + (c ∘ π) 1 • (x 1 - x 6) + (1 - (c ∘ π) 0 - (c ∘ π) 1) • (x 2 - x 6) := by
    rw [hu, x0, x1, x2]; simp only [Function.comp]; module
  have key := N.pierce hs eu (by rw [eu, comb, (N.gn 0).1, (N.gn 0).2.1, (N.gn 0).2.2]; exact v1) (by rw [eu, comb, (N.gn 1).1, (N.gn 1).2.1, (N.gn 1).2.2]; exact v2)
  rw [x0, x1, x2, x5] at key
  simp only [scale_inner hσ] at key
  by_contra! C
  refine hN (ho (key ?_))
  by_contra! D
  obtain ⟨d1, d2, d3, d4⟩ := D
  exact absurd (C ⟨d2, d1⟩ d4) (not_lt.2 d3)

/-! ## Views with the outline `p j`, `p k`, `A j`, `A k` -/

/-- The determinant that compares the two diagonals. -/
theorem model_high (M : Model x q n c h t f g m) : det3 (x 2 - x 1) (x 4 - x 1) (x 5 - x 1) = (q 1 0 * (q 2 2 + q 2 1 - 1) - q 2 0 * (q 1 2 + q 1 1 - 1)) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
  have H := M.solid
  have e1 : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have e2 : x 4 - x 1 = q 1 0 • (x 0 - x 6) + (q 1 1 - 1) • (x 1 - x 6) + q 1 2 • (x 2 - x 6) := by rw [show x 4 - x 1 = (x 4 - x 6) - (x 1 - x 6) by abel, H.a1]; module
  have e3 : x 5 - x 1 = q 2 0 • (x 0 - x 6) + (q 2 1 - 1) • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by rw [show x 5 - x 1 = (x 5 - x 6) - (x 1 - x 6) by abel, H.a2]; module
  rw [e1, e2, e3, det_lin]; ring

/-- **The heights at a view with the outline `p j`, `p k`, `A j`, `A k`.** One inequality for the coefficients decides which two of the four corners are higher. -/
theorem view_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hN : ¬ Every p q) (V : View n c h i j k r) (ri : 0 < r i) (hu : u = ∑ l, r l • p l) :
    (q k i * (q j k + q j j - 1) ≤ q j i * (q k k + q k j - 1) →
      (⟪p j, u⟫ ≤ ⟪p k, u⟫ ∧ ⟪∑ m, q j m • p m, u⟫ ≤ ⟪p k, u⟫) ∧ ⟪p j, u⟫ ≤ ⟪∑ m, q k m • p m, u⟫ ∧ ⟪∑ m, q j m • p m, u⟫ ≤ ⟪∑ m, q k m • p m, u⟫) ∧
    (q j i * (q k k + q k j - 1) ≤ q k i * (q j k + q j j - 1) →
      (⟪p k, u⟫ ≤ ⟪p j, u⟫ ∧ ⟪∑ m, q k m • p m, u⟫ ≤ ⟪p j, u⟫) ∧ ⟪p k, u⟫ ≤ ⟪∑ m, q j m • p m, u⟫ ∧ ⟪∑ m, q k m • p m, u⟫ ≤ ⟪∑ m, q j m • p m, u⟫) := by
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨-, x4, x5⟩, ho, -, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  have eu : σ • u = (r ∘ π) 0 • (x 0 - x 6) + (r ∘ π) 1 • (x 1 - x 6) + (r ∘ π) 2 • (x 2 - x 6) := by
    rw [hu, sum_vec hij hjk hik fun l => r l • p l, x0, x1, x2]; simp only [Function.comp]; module
  obtain ⟨w, s1, s2, s3, s4, -⟩ := V.perm.outlines M eu
  have H := M.solid
  have d := model_high M
  constructor <;> intro hd
  · have key := four H.injective (a := 1) (b := 2) (c := 4) (d := 5) (by decide) (by decide) (s4 ri) s1 s2 s3 (by rw [d]; exact mul_nonneg (sub_nonneg.2 hd) M.det.le)
    rw [x1, x2, x4, x5] at key
    simp only [scale_inner hσ] at key
    have key := not_or.1 fun h => hN (ho (key h))
    simp only [not_or, not_lt] at key
    obtain ⟨a1, a2, a3, a4⟩ := key
    exact ⟨⟨a1, a2⟩, a3, a4⟩
  · have d' : det3 (x 4 - x 2) (x 5 - x 2) (x 1 - x 2) = -det3 (x 2 - x 1) (x 4 - x 1) (x 5 - x 1) := by simp only [det3, PiLp.sub_apply]; ring
    have key := four H.injective (a := 2) (b := 4) (c := 5) (d := 1) (by decide) (by decide) s1 s2 s3 (s4 ri) (by
      rw [d', d, ← neg_mul]; exact mul_nonneg (by have : q (π 1) (π 0) * (q (π 2) (π 2) + q (π 2) (π 1) - 1) ≤ q (π 2) (π 0) * (q (π 1) (π 2) + q (π 1) (π 1) - 1) := hd
                                                  linarith) M.det.le)
    rw [x1, x2, x4, x5] at key
    simp only [scale_inner hσ] at key
    have key := not_or.1 fun h => hN (ho (key h))
    simp only [not_or, not_lt] at key
    obtain ⟨a1, a2, a3, a4⟩ := key
    exact ⟨⟨a3, a4⟩, a1, a2⟩

/-! ## Right angles at the tip, and one large coefficient -/

theorem exists_three (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b e : ℝ) : ∃ r : Fin 3 → ℝ, r i = a ∧ r j = b ∧ r k = e :=
  ⟨fun l => if l = i then a else if l = j then b else e, by simp, by simp [hij.symm], by simp [hik.symm, hjk.symm]⟩

theorem limit {a b v w : ℝ³} (h : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪a, v + s • w⟫ ≤ ⟪b, v + s • w⟫) : ⟪a, v⟫ ≤ ⟪b, v⟫ := by
  by_contra! k
  obtain ⟨s, h1, h2⟩ := (h.and (pos_near (N := a - b) (u := v) (v := w) (.inl (by rw [inner_sub_left]; linarith)))).exists
  rw [inner_sub_left] at h2
  linarith

theorem near_pos {A : ℝ} (B : ℝ) (h : 0 < A) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < A + s * B := by
  have : Continuous fun s : ℝ => A + s * B := by fun_prop
  exact nhdsWithin_le_nhds ((this.tendsto 0).eventually (lt_mem_nhds (by simpa using h)))

/-- **The view that exists because of a large coefficient.** It is in the plane of the tip, `p i` and `p k`. -/
theorem large_row (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hN : ¬ Every p q) (q1 : 1 < q i j)
    (v1 : 0 ≤ q i i + n i k * (q i j + q i k - 1)) (v2 : 0 < h i * q i i + h k * (q i j + q i k - 1)) (hv : v = q i i • p i + (q i j + q i k - 1) • p k) :
    (q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1) → ⟪∑ m, q i m • p m, v⟫ ≤ ⟪∑ m, q k m • p m, v⟫) ∧
    (q i j * (q k k + q k i - 1) ≤ q k j * (q i k + q i i - 1) → ⟪p k, v⟫ ≤ ⟪p i, v⟫) := by
  have hs := sum_le hp S hij hjk hik hN
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have R := Shape.R_pos S i
  have d := S.diag i
  have f1 := (S.face j i hij.symm).2
  have f2 := (S.face k i hik.symm).2
  have b1 := (S.face j k hjk).1
  have b2 := (S.face k j hjk.symm).1
  have o1 := S.one i
  have o2 := S.one j
  have o3 := S.one k
  have qij := S.pos i j
  rw [sum_three hij hjk hik fun m => n j m * q i m] at f1
  rw [sum_three hij hjk hik fun m => n k m * q i m] at f2
  have eR : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = q i i + q i j + q i k - 1 := ⟨_, rfl⟩
  rw [eR, ← hρ] at R d
  obtain ⟨y, hy⟩ : ∃ y, y = q i j + q i k - 1 := ⟨_, rfl⟩
  have ey : y = ρ * (1 - c i) := by linarith
  rw [← hy] at v1 v2 hv
  -- the tilt
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ c i * (1 + ε) ≤ 1 ∧ 0 ≤ 1 + ε * n i j := by
    have a := abs_nonneg (n i j)
    refine ⟨(1 - c i) / (1 + |n i j|), div_pos (by linarith) (by linarith), ?_, ?_⟩
    · have : (1 - c i) / (1 + |n i j|) ≤ 1 - c i := div_le_self (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left this ci.le, mul_pos ci ci, mul_nonneg (by linarith : 0 ≤ 1 - c i) (by linarith : 0 ≤ 1 - c i)]
    · have h1 : (1 - c i) / (1 + |n i j|) * |n i j| ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by linarith)]
        linarith [mul_nonneg ci.le a]
      have h2 := mul_le_mul_of_nonneg_left (neg_abs_le (n i j)) (div_pos (by linarith : 0 < 1 - c i) (by linarith : 0 < 1 + |n i j|)).le
      linarith
  have views : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ r : Fin 3 → ℝ, View n c h j i k r ∧ 0 < r j ∧ v + s • (p i + ε • p j) = ∑ l, r l • p l := by
    have k1 : 0 < c j * ρ := mul_pos cj R
    have k2 : 0 < y - c k * ρ := by rw [ey]; linarith [mul_pos R (by linarith : 0 < 1 - c i - c k)]
    have k3 : 0 < (q i j - 1) * (1 - n j k) := mul_pos (by linarith) (by linarith)
    have k4 : 0 < q i j * (1 - n k j) := mul_pos qij (by linarith)
    filter_upwards [self_mem_nhdsWithin, near_pos (-ε) k1, near_pos (-(c k * (1 + ε))) k2, near_pos (-(n j i + ε)) k3, near_pos (n k i + ε * n k j) k4, near_pos (h i + ε * h j) v2] with s s0 a1 a2 a3 a4 a5
    have s0 : 0 < s := s0
    obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (q i i + s) (s * ε) y
    have er : ∑ l, r l = ρ + s * (1 + ε) := by rw [sum_three hij hjk hik r, ri, rj, rk]; linarith
    have eF : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = F i * (q i i + s) + F j * (s * ε) + F k * y := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]
    refine ⟨r, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [rj]; positivity
    · rw [rj, er]; linarith [mul_pos cj (mul_pos s0 (by linarith : 0 < 1 + ε))]
    · rw [ri, er]; linarith [mul_nonneg s0.le (sub_nonneg.2 e1)]
    · rw [rk, er]; linarith
    · rw [eF, o2]
      have : n j i * q i i + n j k * y = -((q i j - 1) * (1 - n j k)) := by rw [hy]; rw [o2] at f1; linear_combination f1
      linarith
    · rw [eF, o1]; linarith [mul_nonneg s0.le e2]
    · rw [eF, o3]
      have : n k i * q i i + y = q i j * (1 - n k j) := by rw [hy]; rw [o3] at f2; linear_combination f2
      linarith
    · rw [eF]; linarith
    · rw [rj]; exact mul_pos s0 e0
    · rw [sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk, hv]; module
  constructor <;> intro D <;> refine limit (w := p i + ε • p j) ?_
  · filter_upwards [views] with s ⟨r, V, r0, e⟩
    exact ((view_row hp S hh hij.symm hik hjk hN V r0 e).1 D).2.2
  · filter_upwards [views] with s ⟨r, V, r0, e⟩
    exact ((view_row hp S hh hij.symm hik hjk hN V r0 e).2 D).1.1

/-- With right angles at the tip. -/
theorem right (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (r : Fin 3 → ℝ) (l : Fin 3) : ⟪p l, ∑ m, r m • p m⟫ = r l * ⟪p l, p l⟫ := by
  rw [inner_sum, Finset.sum_eq_single l (fun m _ hm => by rw [real_inner_smul_right, hr l m hm.symm, mul_zero]) (by simp), real_inner_smul_right]

theorem right_three (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b e : ℝ) :
    ⟪p i, a • p i + b • p j + e • p k⟫ = a * ⟪p i, p i⟫ ∧ ⟪p j, a • p i + b • p j + e • p k⟫ = b * ⟪p j, p j⟫ ∧ ⟪p k, a • p i + b • p j + e • p k⟫ = e * ⟪p k, p k⟫ := by
  simp only [inner_add_right, real_inner_smul_right, hr i j hij, hr i k hik, hr j i hij.symm, hr j k hjk, hr k i hik.symm, hr k j hjk.symm]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- In the view through two piercing points, `p i` is not higher than `p k`, if the outline is one of two quadrilaterals. -/
theorem piercing_or_view (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hN : ¬ Every p q) (g1 : (1 - c i - c j) * (∑ m, q j m - 1) < q j k)
    (C : (1 - c i - c j) * (∑ m, q i m - 1) < q i k ∨ q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1)) (hu : u = c i • p i + c j • p j + (1 - c i - c j) • p k) : ⟪p i, u⟫ ≤ ⟪p k, u⟫ := by
  rcases lt_or_ge ((1 - c i - c j) * (∑ m, q i m - 1)) (q i k) with g2 | g2
  · exact (pierce_row hp S hij hjk hik hN g1 g2 hu).1.1
  have D := C.resolve_left g2.not_gt
  have hs := sum_le hp S hij hjk hik hN
  have ci := S.c_pos i
  have cj := S.c_pos j
  have Ri := Shape.R_pos S i
  have Rj := Shape.R_pos S j
  obtain ⟨r, ri, rj, rk⟩ := exists_three hij hjk hik (c i) (c j) (1 - c i - c j)
  have er : ∑ l, r l = 1 := by rw [sum_three hij hjk hik r, ri, rj, rk]; ring
  have eF : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = c i * F i + c j * F j + (1 - c i - c j) * F k := fun F => by rw [sum_three hij hjk hik fun l => F l * r l, ri, rj, rk]; ring
  have V : View n c h j i k r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rj]; exact cj.le
    · rw [rj, er, mul_one]
    · rw [ri, er, mul_one]
    · rw [rk, er]; linarith
    · rw [eF]
      have := plane_value S hij.symm hik hjk (S.face j i hij.symm).2
      refine nonpos_of_mul_nonpos_right (a := ∑ m, q i m - 1) ?_ Ri
      have e : (∑ m, q i m - 1) * (c i * n j i + c j * n j j + (1 - c i - c j) * n j k) = -((1 - n j k) * ((1 - c i - c j) * (∑ m, q i m - 1) - q i k)) := by
        rw [S.one] at this ⊢; linear_combination this
      rw [e, neg_nonpos]
      exact mul_nonneg (sub_pos.2 (S.face j k hjk).1).le (sub_nonneg.2 g2)
    · rw [eF]
      have := plane_value S hij hjk hik (S.face i j hij).2
      refine nonneg_of_mul_nonneg_right (a := ∑ m, q j m - 1) ?_ Rj
      rw [this, S.one, sub_self, zero_mul, zero_add]
      exact mul_nonneg (sub_pos.2 (S.face i k hik).1).le (sub_pos.2 g1).le
    · rw [eF]
      have := plane_value S hij.symm hik hjk (S.face k i hik.symm).2
      refine nonneg_of_mul_nonneg_right (a := ∑ m, q i m - 1) ?_ Ri
      have e : (∑ m, q i m - 1) * (c i * n k i + c j * n k j + (1 - c i - c j) * n k k) = (1 - n k j) * (q i j - c j * (∑ m, q i m - 1)) := by
        rw [S.one] at this ⊢; linear_combination this
      rw [e]
      exact mul_nonneg (sub_pos.2 (S.face k j hjk.symm).1).le (sub_pos.2 (S.off j i hij.symm)).le
    · rw [eF]
      have := plane_value S hij hjk hik (hh j).2
      refine pos_of_mul_pos_right (a := ∑ m, q j m - 1) ?_ Rj.le
      rw [this]
      exact add_pos (mul_pos (sub_pos.2 (hh i).1) (sub_pos.2 (S.off i j hij))) (mul_pos (sub_pos.2 (hh k).1) (sub_pos.2 g1))
  exact ((view_row hp S hh hij.symm hik hjk hN V (by rw [rj]; exact cj) (by rw [sum_vec hij hjk hik fun l => r l • p l, ri, rj, rk, hu])).1 D).1.1

/-- **Right angles at the tip, and a coefficient larger than one.** -/
theorem large (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 < q i j)
    (v1 : 0 ≤ q i i + n i k * (q i j + q i k - 1)) (v2 : 0 < h i * q i i + h k * (q i j + q i k - 1)) (g1 : (1 - c i - c j) * (∑ m, q j m - 1) < q j k)
    (C : (1 - c i - c j) * (∑ m, q i m - 1) < q i k ∨ q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1))
    (E : q i j * (q k k + q k i - 1) < q k j * (q i k + q i i - 1) ∨ q k k ≤ q i k ∧ (1 - c i - c j) * (q k i - q i i) < (1 - c i) * (q i k - q k k)) : Every p q := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik hN
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have R := Shape.R_pos S i
  have d := S.diag i
  have eR : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have W : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (hp.ne_zero l)
  have a := piercing_or_view hp S hh hij hjk hik hN g1 C rfl
  obtain ⟨a1, -, a2⟩ := right_three hr hij hjk hik (c i) (c j) (1 - c i - c j)
  rw [a1, a2] at a
  obtain ⟨b1, b2⟩ := large_row hp S hh hij hjk hik hN q1 v1 v2 rfl
  have ey : q i j + q i k - 1 = (∑ m, q i m - 1) * (1 - c i) := by linarith
  have ev : q i i • p i + (q i j + q i k - 1) • p k = q i i • p i + (0 : ℝ) • p j + (q i j + q i k - 1) • p k := by module
  obtain ⟨h1, h2, h3⟩ := right_three hr hij hjk hik (q i i) 0 (q i j + q i k - 1)
  have hA : ∀ l, ⟪∑ m, q l m • p m, q i i • p i + (q i j + q i k - 1) • p k⟫ = (∑ m, q i m - 1) * (q l i * (c i * ⟪p i, p i⟫) + q l k * ((1 - c i) * ⟪p k, p k⟫)) := fun l => by
    rw [sum_vec hij hjk hik fun m => q l m • p m, ev]
    simp only [inner_add_left, real_inner_smul_left]
    rw [h1, h2, h3, ey, ← d]; ring
  rw [hA, hA] at b1
  rw [ev, h1, h3, ey] at b2
  have b2 := fun D => (b2 D).trans_eq (congrArg (· * ⟪p i, p i⟫) d.symm)
  have Wi0 := W i
  have Wk0 := W k
  generalize ⟪p i, p i⟫ = Wi at *
  generalize ⟪p k, p k⟫ = Wk at *
  generalize ∑ m, q i m - 1 = ρ at *
  rcases lt_or_ge (q i j * (q k k + q k i - 1)) (q k j * (q i k + q i i - 1)) with D | D
  · have b := le_of_mul_le_mul_left (by linarith [b2 D.le] : ρ * ((1 - c i) * Wk) ≤ ρ * (c i * Wi)) R
    linarith [mul_pos cj Wk0]
  · have b := le_of_mul_le_mul_left (b1 D) R
    obtain ⟨E1, E2⟩ := E.resolve_left D.not_gt
    have E3 := mul_pos (sub_pos.2 E2) Wk0
    rcases le_or_gt (q k i) (q i i) with F | F
    · have h4 := mul_nonneg (sub_nonneg.2 F) (mul_pos ci Wi0).le
      have h5 := mul_nonneg (sub_nonneg.2 E1) (mul_pos (by linarith : 0 < 1 - c i) Wk0).le
      have h6 : (1 - c i) * (q i k - q k k) = 0 := by
        refine (mul_eq_zero.1 (?_ : (1 - c i) * (q i k - q k k) * Wk = 0)).resolve_right Wk0.ne'
        linarith
      have h7 : (q i i - q k i) * (c i * Wi) = 0 := by linarith [congrArg (· * Wk) h6]
      have h8 : q i i - q k i = 0 := (mul_eq_zero.1 h7).resolve_right (mul_pos ci Wi0).ne'
      rw [h6, show q k i - q i i = 0 by linarith, mul_zero] at E2
      exact lt_irrefl _ E2
    · linarith [mul_le_mul_of_nonneg_left a (sub_pos.2 F).le]

/-- Two simple inequalities are enough for the last condition of `large`. -/
theorem large_simple (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 < q i j)
    (v1 : 0 ≤ q i i + n i k * (q i j + q i k - 1)) (v2 : 0 < h i * q i i + h k * (q i j + q i k - 1)) (g1 : (1 - c i - c j) * (∑ m, q j m - 1) < q j k)
    (C : (1 - c i - c j) * (∑ m, q i m - 1) < q i k ∨ q k j * (q i k + q i i - 1) ≤ q i j * (q k k + q k i - 1)) (E1 : q k k < q i k) (E2 : q k k + q k i ≤ q i i + q i k) : Every p q := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik hN
  have cj := S.c_pos j
  have ck := S.c_pos k
  refine hN (large hp S hh hr hij hjk hik q1 v1 v2 g1 C (.inr ⟨E1.le, ?_⟩))
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - c i - c j) (by linarith : 0 ≤ q i k - q k k - (q k i - q i i)), mul_pos cj (sub_pos.2 E1)]

/-! ## The view along an edge of the triangle -/

/-- The outline is `x 6`, `x 0`, `x 4`, `x 3`, `x 2`. -/
theorem model_edge (M : Model x q n c h t f g m) (c1 : c 0 < 1) (hn : n 0 2 < n 0 1) (hH : h 2 < h 1) (hu : u = (x 2 - x 6) - (x 1 - x 6)) (p1 : 0 < ⟪x 2 - x 6, u⟫) (p2 : ⟪x 0 - x 6, u⟫ < ⟪x 4 - x 6, u⟫)
    (p3 : ⟪x 4 - x 6, u⟫ < ⟪x 3 - x 6, u⟫ ∨ ⟪x 2 - x 6, u⟫ < ⟪x 3 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨H, S, hD, hm, -, gn, ⟨f0, f1, -⟩, m0, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  have hu' : ∀ N : ℝ³, ⟪N, u⟫ = ⟪N, x 2 - x 6⟫ - ⟪N, x 1 - x 6⟫ := fun N => by rw [hu, inner_sub_right N (x 2 - x 6)]
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at p1; exact lt_irrefl _ p1
  have T0 : ⟪t 0, u⟫ < 0 ∨ ⟪t 0, u⟫ = 0 ∧ ⟪t 0, x 0 - x 6⟫ < 0 := .inr ⟨by rw [hu', t1, t2, sub_zero], by rw [H.nt0]; norm_num⟩
  have F0 : ⟪f 0, u⟫ < 0 ∨ ⟪f 0, u⟫ = 0 ∧ ⟪f 0, x 0 - x 6⟫ < 0 := .inr ⟨by rw [hu', a1, H.nf0, sub_self], by
    rw [f0]; have : 1 < 1 / c 0 := by rw [lt_div_iff₀ (S.c_pos 0)]; linarith
    linarith⟩
  have T1 : 0 < ⟪t 1, u⟫ := by rw [hu', t4, H.nt1]; norm_num
  have T2 : ⟪t 2, u⟫ < 0 := by rw [hu', t6, H.nt2]; norm_num
  have F1 : 0 < ⟪f 1, u⟫ := by rw [hu', H.nf1, f1]; linarith [one_div_pos.2 (S.c_pos 1)]
  have G0 : ⟪g 0, u⟫ < 0 := by rw [hu', (gn 0).2.1, (gn 0).2.2]; linarith
  have G2 : 0 < ⟪g 2, u⟫ := by rw [hu', (gn 2).2.1, (gn 2).2.2, S.one]; linarith [(S.face 2 1 (by decide)).1]
  have M0 : ⟪m, u⟫ < 0 := by rw [hu', m1, m2]; linarith
  obtain ⟨-, -, m32, -, -, -, -, m26⟩ := H.sides hD u (x 0 - x 6)
  obtain ⟨-, -, -, -, -, m40, -⟩ := H.sides hD (-u) (-(x 0 - x 6))
  obtain ⟨-, -, -, m60⟩ := H.sides' hD u (x 0 - x 6)
  obtain ⟨-, -, -, m43⟩ := H.top_sides hD hm u (x 0 - x 6)
  have s04 : Side x u (x 0 - x 6) 0 4 := side_rev (m40 (.inl (by rw [inner_neg_right]; linarith)) (.inl (by rw [inner_neg_right]; linarith)))
  refine unimodal5 H.injective hu0 6 0 4 3 2 (by decide) (m60 (.inl T1) (.inl T2)) s04 (m43 (.inl G2) (.inl M0)) (m32 (.inl G2) F0) (m26 (.inl T1) T0) (by rw [sub_self, inner_zero_left]; exact p1) (fun _ a => not_lt.2 a p2) fun a b => ?_
  exact p3.elim (not_lt.2 a) (not_lt.2 b)

/-- **Unimodal at the view along an edge of the triangle**, for all orders of the indices. No angle is needed. -/
theorem edge (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hn : n i k < n i j) (hH : h k < h j) (hu : u = p k - p j)
    (p1 : 0 < ⟪p k, u⟫) (p2 : ⟪p i, u⟫ < ⟪∑ m, q j m • p m, u⟫) (p3 : ⟪∑ m, q j m • p m, u⟫ < ⟪∑ m, q i m • p m, u⟫ ∨ ⟪p k, u⟫ < ⟪∑ m, q i m • p m, u⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hs := sum_le hp S hij hjk hik fun h => hN h.self
  have cj := S.c_pos j
  have ck := S.c_pos k
  obtain ⟨π, σ, x, t, f, g, ⟨rfl, rfl, rfl⟩, hσ, N, ⟨x0, x1, x2⟩, ⟨x3, x4, x5⟩, -, ho, hM⟩ := frame hp S hij hjk hik
  obtain ⟨m, M⟩ := hM h hh
  refine hN (ho (model_edge M (u := σ • u) (by change c (π 0) < 1; linarith) hn hH (by rw [hu, x1, x2, smul_sub]) ?_ ?_ ?_))
  · rw [x2, scale_inner hσ]; exact p1
  · rw [x0, x4, scale_inner hσ, scale_inner hσ]; exact p2
  · rw [x2, x3, x4, scale_inner hσ, scale_inner hσ, scale_inner hσ]; exact p3

theorem minor (S : Shape q n c) (hjk : j ≠ k) : q j j * q k k < q j k * q k j := by
  have k1 := S.off j k hjk
  have k2 := S.off k j hjk.symm
  have R0 := Shape.R_pos S j
  have R2 := Shape.R_pos S k
  have := mul_lt_mul'' k1 k2 (mul_pos (S.c_pos j) R2).le (mul_pos (S.c_pos k) R0).le
  rw [← S.diag j, ← S.diag k]; linarith

/-- The plane of the second triangle decides on which side of the line through `A i` and `A j` the point `A k` is, seen along the edge from `p k` to `p j`. -/
theorem orientation (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hH : h k < h j) :
    (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k) := by
  have e1 := (hh i).2
  have e2 := (hh j).2
  have e3 := (hh k).2
  have b := S.below i
  have f1 := (S.face i j hij).2
  have f2 := (S.face i k hik).2
  have o := S.one i
  rw [sum_three hij hjk hik fun m => h m * q i m] at e1
  rw [sum_three hij hjk hik fun m => h m * q j m] at e2
  rw [sum_three hij hjk hik fun m => h m * q k m] at e3
  rw [sum_three hij hjk hik fun m => n i m * q i m, o] at b
  rw [sum_three hij hjk hik fun m => n i m * q j m, o] at f1
  rw [sum_three hij hjk hik fun m => n i m * q k m, o] at f2
  have k0 := minor S hjk
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i) := ⟨_, rfl⟩
  have pos : 0 < Δ := by
    have e : Δ * (1 - h i) = (q j k * q k j - q j j * q k k) * (1 - (1 * q i i + n i j * q i j + n i k * q i k)) := by
      rw [hΔ]
      linear_combination -(q j j * q k k - q j k * q k j) * e1 + (q i j * q k k - q i k * q k j) * (e2 - f1) - (q i j * q j k - q i k * q j j) * (e3 - f2)
    refine pos_of_mul_pos_left ?_ (sub_pos.2 (hh i).1).le
    rw [e]; exact mul_pos (by linarith) (by linarith)
  have e : (q i i - q j i) * (q k j + q k k - q j j - q j k) - (q i j + q i k - q j j - q j k) * (q k i - q j i) = Δ * (h j - h k) := by
    have a1 : Δ * h j = (q i k - q j k) * (q k i - q j i) * (-1) + (q i i - q j i) * (q k k - q j k) := by
      rw [hΔ]
      linear_combination (q j k * q k i - q j i * q k k) * e1 + (q i i * q k k - q i k * q k i) * e2 + (q i k * q j i - q i i * q j k) * e3
    have a2 : Δ * h k = -((q i i - q j i) * (q k j - q j j) - (q i j - q j j) * (q k i - q j i)) := by
      rw [hΔ]
      linear_combination (q j i * q k j - q j j * q k i) * e1 + (q i j * q k i - q i i * q k j) * e2 + (q i i * q j j - q i j * q j i) * e3
    rw [mul_sub Δ, a1, a2]; ring
  linarith [mul_pos pos (sub_pos.2 hH)]

theorem order (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hn : n i k < n i j) : (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k) := by
  have f1 := (S.face i j hij).2
  have f2 := (S.face i k hik).2
  have o := S.one i
  rw [sum_three hij hjk hik fun m => n i m * q j m, o] at f1
  rw [sum_three hij hjk hik fun m => n i m * q k m, o] at f2
  have e : (1 - q k i) * (q j j + q j k) - (1 - q j i) * (q k j + q k k) = (n i j - n i k) * (q j k * q k j - q j j * q k k) := by
    linear_combination (q k j + q k k) * f1 - (q j j + q j k) * f2
  linarith [mul_pos (sub_pos.2 hn) (sub_pos.2 (minor S hjk))]

/-- **A row of heights and the view along an edge.** -/
theorem row_and_edge (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (g1 : (1 - c i - c j) * (∑ m, q j m - 1) < q j k) (g2 : (1 - c i - c j) * (∑ m, q i m - 1) < q i k) (hn : n i k < n i j) (hH : h k < h j)
    (a1 : q i j * (1 - c i - c j) < q i k * c j) (a2 : q j j * (1 - c i - c j) < q j k * c j)
    (C : q j i < 1 ∨ q j k ≤ q i k ∧ (q i j - q j j) * (1 - c i - c j) < (q i k - q j k) * c j ∨
      q i i < q j i ∧ ∀ y, y = 0 ∨ y = 1 - c i - c j → (q j k * c j - q j j * y) * q i i < (q i k * c j - q i j * y) * q j i ∧
        (q j k * c j - q j j * y) * (q j i - 1) * (q i j * (q i j + q i k - 1)) < (q i k * c j - q i j * y) * q i i * (q j j * (q j j + q j k))) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hN
  have hN' : ¬ Every p q := fun h => hN h.self
  have hs := sum_le hp S hij hjk hik hN'
  have ci := S.c_pos i
  have cj := S.c_pos j
  have ck := S.c_pos k
  have W : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (hp.ne_zero l)
  have a := (pierce_row hp S hij hjk hik hN' g1 g2 rfl).1.2
  obtain ⟨-, b1, b2⟩ := right_three hr hij hjk hik (c i) (c j) (1 - c i - c j)
  rw [b1, b2] at a
  have Wi := W i
  have Wj := W j
  have Wk := W k
  have w0 : 0 < 1 - c i - c j := by linarith
  -- an inequality at both ends of the interval for the ratio
  have key : ∀ A B : ℝ, 0 < A → B * (1 - c i - c j) < A * c j → 0 < A * ⟪p k, p k⟫ - B * ⟪p j, p j⟫ := fun A B hA hB => by
    refine pos_of_mul_pos_right (a := c j) ?_ cj.le
    rcases le_or_gt B 0 with b | b
    · linarith [mul_pos cj (mul_pos hA Wk), mul_nonneg cj.le (mul_nonneg (neg_nonneg.2 b) Wj.le)]
    · linarith [mul_le_mul_of_nonneg_left a b.le, mul_pos (sub_pos.2 hB) Wk]
  have k1 := key _ _ (S.pos i k) a1
  have k2 := key _ _ (S.pos j k) a2
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨t, f, g, H, -, -⟩ := S.solid hD
  have faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (pts p q) s m := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, H.t0⟩, ⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f0⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g1⟩, ⟨_, H.g2⟩]
  have B : ∀ l, ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6 = p l := fun l => by fin_cases l <;> exact sub_zero _
  have A : ∀ l, ![pts p q 3, pts p q 4, pts p q 5] l - pts p q 6 = ∑ m, q l m • (![pts p q 0, pts p q 1, pts p q 2] m - pts p q 6) := fun l => by
    simp only [B]; fin_cases l <;> exact sub_zero _
  have R : ∀ a b, a ≠ b → ⟪![pts p q 0, pts p q 1, pts p q 2] a - pts p q 6, ![pts p q 0, pts p q 1, pts p q 2] b - pts p q 6⟫ = 0 := fun a b h => by rw [B, B]; exact hr a b h
  have L : ∀ l, ⟪p l, p l⟫ = ‖![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6‖ ^ 2 := fun l => by rw [B, real_inner_self_eq_norm_sq]
  have o1 := order S hij hjk hik hn
  have o2 := orientation S hh hij hjk hik hH
  have s1 : 1 < q i j + q i k := by
    have d := S.diag i
    have := mul_pos (Shape.R_pos S i) (by linarith : 0 < 1 - c i)
    rw [sum_three hij hjk hik fun m => q i m] at d this
    linarith
  rcases lt_or_ge (q j i) 1 with q1 | q1
  · refine hN ?_
    rw [← image_pts]
    exact edgeViewOfRightAngledTipIsLocallyRupert _ q faces A R i j k hij hjk hik (fun l => ⟪p l, p l⟫) L q1 s1 o1 o2 (by linarith) (by linarith)
  have hA : ∀ l, ⟪∑ m, q l m • p m, p k - p j⟫ = q l k * ⟪p k, p k⟫ - q l j * ⟪p j, p j⟫ := fun l => by
    rw [inner_sub_right, real_inner_comm, right hr, real_inner_comm (p j), right hr]
  have hk : ⟪p k, p k - p j⟫ = ⟪p k, p k⟫ := by rw [inner_sub_right, hr k j hjk.symm, sub_zero]
  have hi : ⟪p i, p k - p j⟫ = 0 := by rw [inner_sub_right, hr i k hik, hr i j hij, sub_zero]
  rcases C.resolve_left q1.not_gt with ⟨C1, C2⟩ | ⟨C1, C2⟩
  · refine hN (edge hp S hh hij hjk hik hn hH rfl (by rw [hk]; exact Wk) (by rw [hi, hA]; exact k2) (.inl ?_))
    rw [hA, hA]
    rcases C1.lt_or_eq with C1 | C1
    · linarith [key (q i k - q j k) (q i j - q j j) (by linarith) C2]
    · rw [← C1, sub_self, zero_mul] at C2
      have := mul_pos (neg_pos.2 (neg_of_mul_neg_left C2 w0.le)) Wj
      rw [← C1]; linarith
  · refine hN ?_
    obtain ⟨z1, z2⟩ := C2 0 (.inl rfl)
    obtain ⟨y1, y2⟩ := C2 _ (.inr rfl)
    have ends : ∀ X Y : ℝ, 0 < X * c j → Y * (1 - c i - c j) < X * c j → 0 < X * ⟪p k, p k⟫ - Y * ⟪p j, p j⟫ := fun X Y h1 h2 => key X Y (pos_of_mul_pos_left h1 cj.le) h2
    have I1 := ends (q i k * q j i - q j k * q i i) (q i j * q j i - q j j * q i i) (by linarith) (by linarith)
    have I2 := ends (q i k * (q i i * (q j j * (q j j + q j k))) - q j k * ((q j i - 1) * (q i j * (q i j + q i k - 1)))) (q i j * (q i i * (q j j * (q j j + q j k))) - q j j * ((q j i - 1) * (q i j * (q i j + q i k - 1)))) (by linarith) (by linarith)
    rw [← image_pts]
    refine edgeViewWithAFarCornerIsLocallyRupert _ q faces A R i j k hij hjk hik (fun l => ⟪p l, p l⟫) L q1 C1 o1 (.inl o2) (by linarith) (by linarith) ?_
    have J1 := mul_nonneg (mul_nonneg Wi.le (mul_nonneg (S.pos i i).le (sub_nonneg.2 q1))) I1.le
    have J2 := mul_pos Wj I2
    linarith

/-! ## The statements -/

/-- A solid between that is not locally Rupert. -/
theorem not_every {V : Finset ℝ³} (h1 : ∀ l, p l ∈ V) (h2 : ∀ l, ∑ m, q l m • p m ∈ V) (h3 : (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³)) (hN : ¬ IsLocallyRupert V) : ¬ Every p q := fun h => hN (h V h1 h2 h3)

theorem _root_.MinimalityExtra.heightsInTheViewThroughTwoPiercingPoints : HeightsInTheViewThroughTwoPiercingPoints := by
  intro p q b c i j k V hp S hij hjk hik h1 h2 h3 hN g1 g2 A u
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := pierce_row hp (shape_of S) hij hjk hik (not_every h1 h2 h3 hN) g1 g2 rfl
  exact ⟨a1, a2, a3, a4⟩

theorem _root_.MinimalityExtra.heightsInAQuadrilateralView : HeightsInAQuadrilateralView := by
  intro p q b c H i j k r V hp S hH hij hjk hik h1 h2 h3 hN A u e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨a, a'⟩ := view_row hp (shape_of S) hH hij hjk hik (not_every h1 h2 h3 hN) ⟨e1.le, e2, e3, e4, e5, e6, e7, e8⟩ e1 rfl
  exact ⟨fun D => ⟨(a D).1.1, (a D).1.2, (a D).2.1, (a D).2.2⟩, fun D => ⟨(a' D).1.1, (a' D).1.2, (a' D).2.1, (a' D).2.2⟩⟩

theorem _root_.MinimalityExtra.rightAngledTipWithALargeCoefficientIsLocallyRupert : RightAngledTipWithALargeCoefficientIsLocallyRupert := by
  intro p q b c H i j k V hp S hH hr hij hjk hik h1 h2 h3 q1 v1 v2 g1 C E
  exact large hp (shape_of S) hH hr hij hjk hik q1 v1 v2 g1 C E V h1 h2 h3

theorem _root_.MinimalityExtra.unimodalViewAlongAnEdgeIsLocallyRupert : UnimodalViewAlongAnEdgeIsLocallyRupert := by
  intro p q b c H i j k hp S hH hij hjk hik h1 h2 A u p1 p2 p3
  exact edge hp (shape_of S) hH hij hjk hik h1 h2 rfl p1 p2 p3

theorem _root_.MinimalityExtra.rightAngledTipWithARowAndAnEdgeViewIsLocallyRupert : RightAngledTipWithARowAndAnEdgeViewIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik w g1 g2 h1 h2 a1 a2 C
  exact row_and_edge hp (shape_of S) hH hr hij hjk hik g1 g2 h1 h2 a1 a2 C

/-! ## Examples -/

/-- Checks `HasFacesAroundTheTip` for numbers. -/
local macro "faces" s:ident : tactic => `(tactic| (refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> first
  | (intro l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [$s:ident, Fin.sum_univ_three])
  | (intro l; fin_cases i <;> fin_cases l <;> norm_num [$s:ident])
  | (fin_cases i <;> norm_num [$s:ident, Fin.sum_univ_three])))

/-- One coefficient is larger than `1`, and the first diagonal is the higher one. -/
noncomputable def low : Fin 3 → Fin 3 → ℝ := ![![1 / 3, 4 / 3, 4 / 3], ![2 / 3, 1 / 3, 4 / 3], ![2 / 3, 1, 1 / 3]]

theorem low_faces : HasFacesAroundTheTip low ![![1, 3 / 11, 2 / 11], ![1 / 7, 1, -(2 / 7)], ![-(3 / 7), -(1 / 7), 1]] ![1 / 6, 1 / 4, 1 / 3] := by faces low

/-- The solid with the coefficients `low` is locally Rupert for all lengths of the three edges, and the tip can be moved into the solid. -/
theorem low_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) {V : Finset ℝ³} (h1 : ∀ l, p l ∈ V) (h2 : ∀ l, ∑ m, low l m • p m ∈ V) (h3 : (V : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p low : Set ℝ³)) : IsLocallyRupert V := by
  refine rightAngledTipWithALargeCoefficientIsLocallyRupert p low _ _ ![27 / 29, 9 / 29, 6 / 29] 0 1 2 V hp low_faces (fun l => ?_) hr (by decide) (by decide) (by decide) h1 h2 h3 ?_ ?_ ?_ ?_ (.inl ?_) (.inl ?_)
  · fin_cases l <;> norm_num [low, Fin.sum_univ_three]
  all_goals norm_num [low, Fin.sum_univ_three]

/-- One coefficient is larger than `1`, and the second diagonal is the higher one. -/
noncomputable def high : Fin 3 → Fin 3 → ℝ := ![![1 / 3, 4 / 3, 2 / 3], ![2 / 3, 1 / 3, 4 / 3], ![2 / 3, 4 / 3, 1 / 3]]

theorem high_faces : HasFacesAroundTheTip high ![![1, 1 / 5, 1 / 5], ![-(1 / 3), 1, -(1 / 3)], ![-(5 / 7), 3 / 7, 1]] ![1 / 4, 1 / 4, 1 / 4] := by faces high

theorem high_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p high) := by
  refine (large_simple hp (shape_of high_faces) (h := fun _ => 3 / 7) (fun l => ?_) hr (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (.inr ?_) ?_ ?_).self
  · fin_cases l <;> norm_num [high, Fin.sum_univ_three]
  all_goals norm_num [high, Fin.sum_univ_three]

/-- All coefficients are smaller than `1`. -/
noncomputable def small : Fin 3 → Fin 3 → ℝ := ![![1 / 6, 2 / 3, 5 / 6], ![2 / 3, 1 / 3, 5 / 6], ![1 / 2, 5 / 6, 1 / 6]]

theorem small_faces : HasFacesAroundTheTip small ![![1, 13 / 23, 4 / 23], ![3 / 14, 1, 5 / 14], ![1 / 7, 3 / 14, 1]] ![1 / 4, 2 / 5, 1 / 3] := by faces small

theorem small_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p small) := by
  refine rightAngledTipWithARowAndAnEdgeViewIsLocallyRupert p small _ _ ![48 / 91, 72 / 91, 6 / 13] 0 1 2 hp small_faces (fun l => ?_) hr (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_)
  · fin_cases l <;> norm_num [small, Fin.sum_univ_three]
  all_goals norm_num [small, Fin.sum_univ_three]

/-- An example for the second case. -/
noncomputable def second : Fin 3 → Fin 3 → ℝ := ![![1 / 3, 7 / 6, 3 / 2], ![7 / 6, 1 / 2, 2 / 3], ![1 / 2, 3 / 2, 1 / 2]]

theorem second_faces : HasFacesAroundTheTip second ![![1, 5 / 9, -(2 / 3)], ![-(8 / 7), 1, 1 / 7], ![23 / 43, -(25 / 43), 1]] ![1 / 6, 3 / 8, 1 / 3] := by faces second

theorem second_top (l : Fin 3) : (![68 / 123, 50 / 123, 28 / 123] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![68 / 123, 50 / 123, 28 / 123] : Fin 3 → ℝ) m * second l m = 1 := by
  fin_cases l <;> norm_num [second, Fin.sum_univ_three]

theorem second_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p second) := by
  refine rightAngledTipWithARowAndAnEdgeViewIsLocallyRupert p second _ _ _ 0 1 2 hp second_faces second_top hr (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ (.inr (.inl ⟨?_, ?_⟩))
  all_goals norm_num [second, Fin.sum_univ_three]

/-- An example for the view along an edge: three edges of the same length. -/
theorem second_view (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then 1 else 0) : IsLocallyRupert (tipAndTwoTriangles p second) := by
  refine unimodalViewAlongAnEdgeIsLocallyRupert p second _ _ _ 0 1 2 hp second_faces second_top (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (.inl ?_)
  · norm_num
  · norm_num
  all_goals simp only [inner_sub_right, inner_add_left, real_inner_smul_left, hr, Fin.sum_univ_three]
  all_goals norm_num [second]

/-- An example for the third case. -/
noncomputable def third : Fin 3 → Fin 3 → ℝ := ![![1 / 3, 1 / 3, 4 / 3], ![4 / 3, 1 / 3, 4 / 3], ![1 / 3, 1, 1 / 3]]

theorem third_faces : HasFacesAroundTheTip third ![![1, 9 / 11, -(5 / 11)], ![-(2 / 3), 1, 2 / 3], ![0, -1, 1]] ![1 / 3, 1 / 6, 1 / 2] := by faces third

theorem third_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p third) := by
  refine rightAngledTipWithARowAndAnEdgeViewIsLocallyRupert p third _ _ ![0, 9 / 11, 6 / 11] 0 1 2 hp third_faces (fun l => ?_) hr (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ (.inr (.inr ⟨?_, ?_⟩))
  · fin_cases l <;> norm_num [third, Fin.sum_univ_three]
  on_goal 8 => rintro y (rfl | rfl)
  all_goals norm_num [third, Fin.sum_univ_three]

/-- An example for `heightsInTheViewThroughTwoPiercingPoints`: The edge `p 0` is long. -/
theorem low_long (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then ![100, 1, 1] l else 0) : IsLocallyRupert (tipAndTwoTriangles p low) := by
  by_contra hN
  obtain ⟨h1, h2, h3⟩ : (∀ l, p l ∈ tipAndTwoTriangles p low) ∧ (∀ l, ∑ m, low l m • p m ∈ tipAndTwoTriangles p low) ∧ (tipAndTwoTriangles p low : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p low : Set ℝ³) :=
    ⟨fun l => by fin_cases l <;> simp [tipAndTwoTriangles], fun l => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)), subset_convexHull ℝ _⟩
  have h := (heightsInTheViewThroughTwoPiercingPoints p low _ _ 0 1 2 _ hp low_faces (by decide) (by decide) (by decide) h1 h2 h3 hN (by norm_num [low, Fin.sum_univ_three]) (by norm_num [low, Fin.sum_univ_three])).1
  simp only [inner_add_right, real_inner_smul_right, hr] at h
  norm_num at h

/-- An example for `heightsInAQuadrilateralView`: All six coefficients outside the diagonal are large, and the edge `p 2` is longer than `p 1`. -/
theorem sixLarge_long (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then ![1, 1, 4] l else 0) : IsLocallyRupert (tipAndTwoTriangles p sixLarge) := by
  by_contra hN
  obtain ⟨h1, h2, h3⟩ : (∀ l, p l ∈ tipAndTwoTriangles p sixLarge) ∧ (∀ l, ∑ m, sixLarge l m • p m ∈ tipAndTwoTriangles p sixLarge) ∧ (tipAndTwoTriangles p sixLarge : Set ℝ³) ⊆ convexHull ℝ (tipAndTwoTriangles p sixLarge : Set ℝ³) :=
    ⟨fun l => by fin_cases l <;> simp [tipAndTwoTriangles], fun l => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)), subset_convexHull ℝ _⟩
  have h := ((heightsInAQuadrilateralView p sixLarge _ _ _ 0 1 2 ![2, 7, 7] _ hp sixLarge_faces sixLarge_top (by decide) (by decide) (by decide) h1 h2 h3 hN (by norm_num) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])
    (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three]) (by norm_num [Fin.sum_univ_three])).2 (by norm_num [sixLarge])).1
  simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right, hr] at h
  norm_num at h

end MinimalityExtra.LargeEntry
