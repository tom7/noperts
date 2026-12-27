module

public import MinimalityExtra.SkewAxes
public import MinimalityExtra.MirrorSlidePassage

/-!
# A slide along one side, for any two copies

Take two copies of a solid, and three vertices of each: `a'`, `b'`, `c'` of the inner copy and `a`, `b`, `c` of the outer one. On the screen, the side `a' b'` lies inside the side `a b`, and `c'` is at the same place as `c`.
There is a family of such pairs of screens with one parameter `t`: The inner side slides along the outer one, and the third contact stays where it is. No symmetry, no right angle and no equality of lengths is used. The three
vertices of the inner copy can be the same as those of the outer copy, in another order, or other vertices.

Each copy has its own coordinates: The origin is `a`, the vertex `b` is on the first axis, and `c` is in the plane of the first two axes (`exists_frame`).

* `pic`: The screen, with the parameters `p`, `q` (the view), `κ` (it repairs a difference of the heights of `c` and `c'`) and `t` (the slide). The outer copy is seen with `(κ, t)` and the inner copy with `(-κ, -t)`. The two screens have
  the same products (`screen_products`), so no square roots are needed.
* `pic_affine`, `area_affine`: The slide moves all points horizontally, with constant speed. So all conditions of the theorem are affine in `t`: Each has the form `0 < α + β t`.
* `mem_interior_of_path`: A point on the left of all sides of a closed polygon is an inner point.
* `isRupert_of_slide`: If the side `a' b'` is strictly inside the side `a b`, and all other points of the inner copy are strictly inside the outer polygon, then the solid is Rupert. The polygon can have any number of corners.
* `isRupert_of_slide_pentagon`: The same for a pentagon, with explicit formulas for `κ` and the shift.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Matrix Minimality Filter
open SlideCore (area mem_of_triangle)
open MinimalityExtra.SkewAxes (picture picture_apply)

namespace ContactSlide

/-! ## The inside of a polygon -/

/-- **A point strictly on the left of all sides of a closed polygon** is in the interior of each convex set that contains the corners. The corners are `v 0`, `v 1`, ..., and the last one is `v 0` again. The diagonals from `v 0` cut the
polygon into triangles, and one of them contains the point. -/
theorem mem_interior_of_path {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K) {M : ℕ} {v : Fin (M + 2) → Fin 2 → ℝ} (hv : ∀ k, v k ∈ K) (hl : v (Fin.last _) = v 0) {s : Fin 2 → ℝ}
    (h : ∀ k : Fin (M + 1), 0 < area (v k.castSucc) (v k.succ) s) : s ∈ interior K := by
  have ho : ∀ a b, IsOpen {s : Fin 2 → ℝ | 0 < area a b s} := fun a b => isOpen_lt (by fun_prop) (by unfold area; fun_prop)
  have hU : IsOpen (⋂ k : Fin (M + 1), {s : Fin 2 → ℝ | 0 < area (v k.castSucc) (v k.succ) s}) := isOpen_iInter_of_finite fun k => ho _ _
  refine interior_maximal ?_ hU (Set.mem_iInter.2 h)
  intro s hs
  have hs : ∀ k : Fin (M + 1), 0 < area (v k.castSucc) (v k.succ) s := Set.mem_iInter.1 hs
  by_contra hn
  have key : ∀ k : Fin (M + 1), 0 < area (v 0) (v k.succ) s := by
    intro k
    induction k using Fin.induction with
    | zero => exact hs 0
    | succ k ih =>
      by_contra hk
      have flip : ∀ a b, area a b s = -area b a s := fun a b => by simp only [area]; ring
      rw [Fin.succ_castSucc] at ih
      exact hn (mem_of_triangle hK (hv 0) (hv _) (hv _) ih.le (hs k.succ) (by rw [flip]; linarith))
  have h1 := key (Fin.last M)
  rw [Fin.succ_last, hl] at h1
  simp [area] at h1

theorem area_left (a b : Fin 2 → ℝ) : area a b a = 0 := by simp [area]
theorem area_right (a b : Fin 2 → ℝ) : area a b b = 0 := by simp only [area]; ring
theorem area_add_smul (a b s r : Fin 2 → ℝ) (ε : ℝ) : area a b (s + ε • r) = area a b s + ε * ((b 0 - a 0) * r 1 - (b 1 - a 1) * r 0) := by
  simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## Two screens for two frames -/

/-- **A passage with two frames.** The inner copy has the coordinates `cin` in the frame `f` with the origin `x₀`, and the outer copy has the coordinates `cout` in the frame `g` with the origin `y₀`. The axes of a frame are perpendicular, and
all have the same length. -/
theorem isRupert_of_frames {ι : Type*} [Fintype ι] {v : ι → ℝ³} {f g : Fin 3 → ℝ³} {r : ℝ} (hf : ∀ i j, ⟪f i, f j⟫ = if i = j then r else 0) (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then r else 0)
    {x₀ y₀ : ℝ³} {cin cout : ι → Fin 3 → ℝ} (hin : ∀ i k, ⟪f k, v i - x₀⟫ = cin i k) (hout : ∀ i k, ⟪g k, v i - y₀⟫ = cout i k) {P₁ P₂ : Matrix (Fin 2) (Fin 3) ℝ} (hP : P₁ * P₁ᵀ = P₂ * P₂ᵀ)
    (b : Fin 2 → ℝ) (h : ∀ i, P₂ *ᵥ cin i + b ∈ interior (convexHull ℝ (Set.range fun j => P₁ *ᵥ cout j))) : IsRupert (univ.image v) := by
  let w : (Fin 3 → ℝ³) → Matrix (Fin 2) (Fin 3) ℝ → Fin 2 → ℝ³ := fun f P k => ∑ m, P k m • f m
  have hw : ∀ (f : Fin 3 → ℝ³) (P : Matrix (Fin 2) (Fin 3) ℝ) x, picture (w f P) x = P *ᵥ fun k => ⟪f k, x⟫ := by
    intro f P x; ext k
    rw [picture_apply]; simp only [w, sum_inner, real_inner_smul_left, mulVec, dotProduct]
  have hww : ∀ {f : Fin 3 → ℝ³}, (∀ i j, ⟪f i, f j⟫ = if i = j then r else 0) → ∀ P k l, ⟪w f P k, w f P l⟫ = r * (P * Pᵀ) k l := by
    intro f hf P k l
    simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hf, Matrix.mul_apply, transpose_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  have e1 : ∀ i, picture (w f P₂) (v i) = P₂ *ᵥ cin i + P₂ *ᵥ fun k => ⟪f k, x₀⟫ := fun i => by
    rw [hw, ← mulVec_add]; congr 1; ext k; rw [Pi.add_apply, ← hin, inner_sub_right]; ring
  have e2 : ∀ i, picture (w g P₁) (v i) = P₁ *ᵥ cout i + P₁ *ᵥ fun k => ⟪g k, y₀⟫ := fun i => by
    rw [hw, ← mulVec_add]; congr 1; ext k; rw [Pi.add_apply, ← hout, inner_sub_right]; ring
  set c₁ := P₁ *ᵥ fun k => ⟪g k, y₀⟫
  set c₂ := P₂ *ᵥ fun k => ⟪f k, x₀⟫
  refine MinimalityExtra.SkewAxes.isRupert_of_pictures (p := w g P₁) (q := w f P₂) (b + c₁ - c₂) (fun i j => by rw [hww hg, hww hf, hP]) fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  have hK : Convex ℝ (picture (w g P₁) '' convexHull ℝ (((univ.image v : Finset ℝ³)) : Set ℝ³)) := (convex_convexHull ℝ _).linear_image _
  have hsub : convexHull ℝ (Set.range fun j => P₁ *ᵥ cout j) ⊆ (fun y => y + c₁) ⁻¹' (picture (w g P₁) '' convexHull ℝ (((univ.image v : Finset ℝ³)) : Set ℝ³)) := by
    refine convexHull_min ?_ (hK.translate_preimage_left c₁)
    rintro _ ⟨j, rfl⟩
    exact ⟨v j, subset_convexHull ℝ _ (by simp), e2 j⟩
  have h1 := interior_mono hsub (h i)
  have h2 := (Homeomorph.addRight c₁).preimage_interior (picture (w g P₁) '' convexHull ℝ (((univ.image v : Finset ℝ³)) : Set ℝ³))
  have h3 : P₂ *ᵥ cin i + b + c₁ ∈ interior (picture (w g P₁) '' convexHull ℝ (((univ.image v : Finset ℝ³)) : Set ℝ³)) := h2.symm.subset h1
  convert h3 using 1
  rw [e1]; abel

/-- **A frame for three points.** If `a`, `b`, `c` are not on a line, then there are perpendicular unit vectors such that `b - a` is on the first axis and `c - a` is in the plane of the first two axes. -/
theorem exists_frame {x y : ℝ³} (h : LinearIndependent ℝ ![x, y]) :
    ∃ g : Fin 3 → ℝ³, (∀ i j, ⟪g i, g j⟫ = if i = j then 1 else 0) ∧ 0 < ⟪g 0, x⟫ ∧ ⟪g 1, x⟫ = 0 ∧ ⟪g 2, x⟫ = 0 ∧ 0 < ⟪g 1, y⟫ ∧ ⟪g 2, y⟫ = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, LinearIndependent ℝ ![x, y, z] := by
    have h1 : (1 + 1) < Module.finrank ℝ ℝ³ := by simp
    obtain ⟨z, hz⟩ := exists_linearIndependent_snoc_of_lt_finrank h h1
    refine ⟨z, ?_⟩
    convert hz using 1
    ext i; fin_cases i <;> rfl
  let e := InnerProductSpace.gramSchmidtNormed ℝ ![x, y, z]
  have he : Orthonormal ℝ e := InnerProductSpace.gramSchmidtNormed_orthonormal hz
  have hlow : ∀ i j : Fin 3, j < i → ⟪e i, ![x, y, z] j⟫ = 0 := fun i j hij => by
    simp only [e, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ _ hij, mul_zero]
  have hdiag : ∀ i : Fin 3, 0 < ⟪e i, ![x, y, z] i⟫ := fun i => by
    have h0 : InnerProductSpace.gramSchmidt ℝ ![x, y, z] i ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero i hz
    have h1 : ⟪InnerProductSpace.gramSchmidt ℝ ![x, y, z] i, ![x, y, z] i⟫ = ‖InnerProductSpace.gramSchmidt ℝ ![x, y, z] i‖ ^ 2 := by
      conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ ![x, y, z] i]
      rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq, add_eq_left]
      refine sum_eq_zero fun j hj => ?_
      rw [real_inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ _ (mem_Iio.1 hj).ne', mul_zero]
    simp only [e, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left]
    rw [h1]
    have := norm_pos_iff.2 h0
    simp only [RCLike.ofReal_real_eq_id, id]
    positivity
  exact ⟨e, fun i j => orthonormal_iff_ite.1 he i j, hdiag 0, hlow 1 0 (by decide), hlow 2 0 (by decide), hdiag 1, hlow 2 1 (by decide)⟩

/-! ## The screens of the slide -/

/-- The screen as a matrix. -/
def screen (p q κ t : ℝ) : Matrix (Fin 2) (Fin 3) ℝ := !![1 + p * t, q * t + p * κ, p - t; 0, 1 + q * κ, q - κ]

/-- The picture of the point with the coordinates `w`. The rows of the screen are `(1, 0, p) + (p t, q t + p κ, -t)` and `(0, 1, q) + (0, q κ, -κ)`. -/
def pic (p q κ t : ℝ) (w : Fin 3 → ℝ) : Fin 2 → ℝ := ![(1 + p * t) * w 0 + (q * t + p * κ) * w 1 + (p - t) * w 2, (1 + q * κ) * w 1 + (q - κ) * w 2]

theorem screen_mulVec (p q κ t : ℝ) (w : Fin 3 → ℝ) : screen p q κ t *ᵥ w = pic p q κ t w := by
  ext k; fin_cases k <;> simp [screen, pic, mulVec, dotProduct, Fin.sum_univ_three]

/-- The two screens have the same products. -/
theorem screen_products (p q κ t : ℝ) : screen p q κ t * (screen p q κ t)ᵀ = screen p q (-κ) (-t) * (screen p q (-κ) (-t))ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [screen, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The slide moves each point horizontally, with constant speed. -/
theorem pic_affine (p q κ t : ℝ) (w : Fin 3 → ℝ) : pic p q κ t w = pic p q κ 0 w + t • ![p * w 0 + q * w 1 - w 2, 0] := by
  ext k; fin_cases k <;> simp [pic]; ring

/-- If three points move horizontally with constant speed, then the test for the side is affine in the time. So each condition of `isRupert_of_slide` is affine in `t`. -/
theorem area_affine (a b s : Fin 2 → ℝ) (x y z t : ℝ) :
    area (a + t • ![x, 0]) (b + t • ![y, 0]) (s + t • ![z, 0]) = area a b s + t * ((y - x) * (s 1 - a 1) - (b 1 - a 1) * (z - x)) := by
  simp [area]; ring

/-! ## The slide -/

theorem eventually_pos {F : ℝ → ℝ} (hF : Continuous F) (h : 0 < F 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε :=
  (hF.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem continuous_area {A B S : ℝ → Fin 2 → ℝ} (hA : Continuous A) (hB : Continuous B) (hS : Continuous S) : Continuous fun ε => area (A ε) (B ε) (S ε) := by
  unfold area; fun_prop

theorem continuous_pic {Q K : ℝ → ℝ} (hQ : Continuous Q) (hK : Continuous K) (p t : ℝ) (w : Fin 3 → ℝ) : Continuous fun ε => pic p (Q ε) (K ε) t w := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> simp only [pic, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one] <;> fun_prop

/-- The two contacts on the side `a b`: a point strictly between two points that are weakly on the left is strictly on the left. -/
theorem area_between {a b x y s : Fin 2 → ℝ} {L m : ℝ} (hx : x = 0) (hy : y = ![L, 0]) (hs : s = ![m, 0]) (h0 : 0 < m) (h1 : m < L) (hxa : 0 ≤ area a b x) (hya : 0 ≤ area a b y) (h : 0 < area a b x + area a b y) :
    0 < area a b s := by
  have e : L * area a b s = (L - m) * area a b x + m * area a b y := by
    subst hx hy hs; simp [area]; ring
  refine pos_of_mul_pos_right (a := L) ?_ (h0.trans h1).le
  rw [e]
  rcases hxa.eq_or_lt with h2 | h2
  · have := mul_pos h0 (by linarith : 0 < area a b y)
    rw [← h2]; linarith
  · have := mul_pos (sub_pos.2 h1) h2
    have := mul_nonneg h0.le hya
    linarith

/-- **The slide along one side.** The vertices `a'`, `b'`, `c'` of the inner copy touch the outer copy: `a'` and `b'` on the side from `a` to `b`, and `c'` at the corner `c`. The inner copy has the coordinates `cin` in the frame `f` with the
origin `a'`, and the outer copy has the coordinates `cout` in the frame `g` with the origin `a`. The pictures are `pic p q κ t (cout i)` and `pic p q (-κ) (-t) (cin i) + (u, 0)`.

The corners of the outer polygon are `o 0 = a`, `o 1 = b`, `o 2`, and so on, and the last one is `a` again. The hypotheses are:
* `meet`: The pictures of `c` and `c'` are the same.
* `ha0`, ..., `hb1`: The points `a'` and `b'` are strictly between `a` and `b`.
* `ha`, `hb`, `hab`, `hc`: The points `a`, `b` and `c` are on the left of the sides of the polygon. This is true for each strictly convex polygon.
* `inside`: The other points of the inner copy are strictly on the left of all sides.

For a slide with a given view, all these conditions are affine in `t` (`area_affine`). The condition `q ≠ 0 ∨ κ ≠ 0` says that the second row of the screen is not `(0, 1, 0)` for both copies.

Why: Change the view a little, from `(q, κ)` to `(q + ε θ κ, κ + ε θ q)`. This moves `c'` down with respect to `c`. Then a shift of the inner copy moves all three contacts into the inside. -/
theorem isRupert_of_slide {ι : Type*} [Fintype ι] {v : ι → ℝ³} {f g : Fin 3 → ℝ³} {r : ℝ} (hf : ∀ i j, ⟪f i, f j⟫ = if i = j then r else 0) (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then r else 0)
    {a b c a' b' c' : ι} {cin cout : ι → Fin 3 → ℝ} (hin : ∀ i k, ⟪f k, v i - v a'⟫ = cin i k) (hout : ∀ i k, ⟪g k, v i - v a⟫ = cout i k)
    (b1' : cin b' 1 = 0) (b2' : cin b' 2 = 0) (c2' : cin c' 2 = 0) (b1 : cout b 1 = 0) (b2 : cout b 2 = 0) (c2 : cout c 2 = 0) (n' : 0 < cin c' 1) (n : 0 < cout c 1)
    {p q κ t u : ℝ} (hq : q ≠ 0 ∨ κ ≠ 0) (meet : pic p q κ t (cout c) = pic p q (-κ) (-t) (cin c') + ![u, 0])
    (ha0 : 0 < u) (ha1 : u < (1 + p * t) * cout b 0) (hb0 : 0 < u + (1 - p * t) * cin b' 0) (hb1 : u + (1 - p * t) * cin b' 0 < (1 + p * t) * cout b 0)
    {M : ℕ} (o : Fin (M + 2) → ι) (o0 : o 0 = a) (o1 : o 1 = b) (ol : o (Fin.last _) = a)
    (ha : ∀ k : Fin M, 0 ≤ area (pic p q κ t (cout (o k.succ.castSucc))) (pic p q κ t (cout (o k.succ.succ))) (pic p q κ t (cout a)))
    (hb : ∀ k : Fin M, 0 ≤ area (pic p q κ t (cout (o k.succ.castSucc))) (pic p q κ t (cout (o k.succ.succ))) (pic p q κ t (cout b)))
    (hab : ∀ k : Fin M, 0 < area (pic p q κ t (cout (o k.succ.castSucc))) (pic p q κ t (cout (o k.succ.succ))) (pic p q κ t (cout a)) +
      area (pic p q κ t (cout (o k.succ.castSucc))) (pic p q κ t (cout (o k.succ.succ))) (pic p q κ t (cout b)))
    (hc : ∀ k : Fin M, o k.succ.castSucc = c ∨ o k.succ.succ = c ∨ 0 < area (pic p q κ t (cout (o k.succ.castSucc))) (pic p q κ t (cout (o k.succ.succ))) (pic p q κ t (cout c)))
    (inside : ∀ i, i ≠ a' → i ≠ b' → i ≠ c' → ∀ k : Fin (M + 1), 0 < area (pic p q κ t (cout (o k.castSucc))) (pic p q κ t (cout (o k.succ))) (pic p q (-κ) (-t) (cin i) + ![u, 0])) :
    IsRupert (univ.image v) := by
  have za' : cin a' = 0 := by ext k; rw [← hin, sub_self, inner_zero_right]; rfl
  have za : cout a = 0 := by ext k; rw [← hout, sub_self, inner_zero_right]; rfl
  have m0 := congrFun meet 0
  have m1 := congrFun meet 1
  simp [pic, c2, c2'] at m0 m1
  -- the height of the third contact
  have hN : 0 < cin c' 1 + cout c 1 := by linarith
  have hS : 0 < q ^ 2 + κ ^ 2 := by rcases hq with h | h <;> positivity
  obtain ⟨y, hy⟩ : ∃ y, y = (1 + q * κ) * cout c 1 := ⟨_, rfl⟩
  have y0 : 0 < y := by
    rw [hy]
    rcases le_total 0 (q * κ) with h | h
    · exact mul_pos (by linarith) n
    · rw [m1]; exact mul_pos (by linarith) n'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ * ((cin c' 1 + cout c 1) * (q ^ 2 + κ ^ 2)) = 2 * y := ⟨2 * y / _, div_mul_cancel₀ _ (mul_pos hN hS).ne'⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (1 + p * t) * cout b 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = θ * (κ * t + p * q) * (cin c' 1 + cout c 1) + L / 2 - pic p q κ t (cout c) 0 := ⟨_, rfl⟩
  rw [← hL] at ha1 hb1
  let Q : ℝ → ℝ := fun ε => q + ε * (θ * κ)
  let K : ℝ → ℝ := fun ε => κ + ε * (θ * q)
  let O : ℝ → ι → Fin 2 → ℝ := fun ε i => pic p (Q ε) (K ε) t (cout i)
  let I : ℝ → ι → Fin 2 → ℝ := fun ε i => pic p (Q ε) (-K ε) (-t) (cin i) + ![u + ε * h, ε * y]
  have hQ : Continuous Q := by fun_prop
  have hK : Continuous K := by fun_prop
  have cO : ∀ i, Continuous fun ε => O ε i := fun i => continuous_pic hQ hK p t _
  have cI : ∀ i, Continuous fun ε => I ε i := fun i => by
    refine (continuous_pic hQ hK.neg p (-t) _).add (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  have O0 : ∀ i, O 0 i = pic p q κ t (cout i) := fun i => by simp [O, Q, K]
  have I0 : ∀ i, I 0 i = pic p q (-κ) (-t) (cin i) + ![u, 0] := fun i => by simp [I, Q, K]
  have Oa : ∀ ε, O ε a = 0 := fun ε => by ext k; fin_cases k <;> simp [O, pic, za]
  have Ob : ∀ ε, O ε b = ![L, 0] := fun ε => by ext k; fin_cases k <;> simp [O, pic, b1, b2, hL]
  have Ia : ∀ ε, I ε a' = ![u + ε * h, ε * y] := fun ε => by ext k; fin_cases k <;> simp [I, pic, za']
  have Ib : ∀ ε, I ε b' = ![u + (1 - p * t) * cin b' 0 + ε * h, ε * y] := fun ε => by ext k; fin_cases k <;> simp [I, pic, b1', b2']; ring
  let R : ℝ → Fin 2 → ℝ := fun ε => ![L / 2 - pic p q κ t (cout c) 0, -y - ε * (θ ^ 2 * (κ * q) * (cin c' 1 + cout c 1))]
  have cR : Continuous R := continuous_pi fun k => by fin_cases k <;> simp [R] <;> fun_prop
  have Ic : ∀ ε, I ε c' = O ε c + ε • R ε := fun ε => by
    ext k; fin_cases k
    · simp [I, O, R, Q, K, pic, c2, c2'] at hh ⊢
      linear_combination -m0 + ε * hh
    · simp [I, O, R, Q, K, pic, c2, c2']
      linear_combination -m1 - ε * hθ
  -- all points are on the left of all sides, for small `ε`
  have main : ∀ i, ∀ k : Fin (M + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < area (O ε (o k.castSucc)) (O ε (o k.succ)) (I ε i) := by
    intro i k
    have cont := continuous_area (cO (o k.castSucc)) (cO (o k.succ)) (cI i)
    by_cases h1 : i ≠ a' ∧ i ≠ b' ∧ i ≠ c'
    · refine eventually_pos cont ?_
      simp only [O0, I0]
      exact inside i h1.1 h1.2.1 h1.2.2 k
    have h1 : i = a' ∨ i = b' ∨ i = c' := by clear * - hq h1; tauto
    induction k using Fin.cases with
    | zero =>
      have side : ∀ ε, area (O ε (o (0 : Fin (M + 1)).castSucc)) (O ε (o (0 : Fin (M + 1)).succ)) (I ε i) = L * I ε i 1 := fun ε => by
        rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, o0, o1, Oa, Ob]; simp [area]
      have L0 : 0 < L := ha0.trans ha1
      rcases h1 with rfl | rfl | rfl
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [side, Ia]; exact mul_pos L0 (mul_pos hε y0)
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [side, Ib]; exact mul_pos L0 (mul_pos hε y0)
      · refine eventually_pos cont ?_
        rw [side, Ic]
        refine mul_pos L0 ?_
        simp [O0, pic, c2]
        rwa [← hy]
    | succ k =>
      have ha := ha k
      have hb := hb k
      have hab := hab k
      simp only [← O0] at ha hb hab
      have Ob0 := Ob 0
      rcases h1 with rfl | rfl | rfl
      · exact eventually_pos cont (area_between (Oa 0) (Ob 0) (by rw [Ia]; simp) ha0 ha1 ha hb hab)
      · exact eventually_pos cont (area_between (Oa 0) (Ob 0) (by rw [Ib]; simp) hb0 hb1 ha hb hab)
      · by_cases h2 : 0 < area (O 0 (o k.succ.castSucc)) (O 0 (o k.succ.succ)) (O 0 c)
        · refine eventually_pos cont ?_
          simpa only [Ic, zero_smul, add_zero] using h2
        have h3 : ∀ ε, area (O ε (o k.succ.castSucc)) (O ε (o k.succ.succ)) (O ε c) = 0 := fun ε => by
          rcases hc k with h | h | h
          · rw [h]; exact area_left _ _
          · rw [h]; exact area_right _ _
          · simp only [← O0] at h; exact absurd h h2
        have cP := cO (o k.succ.castSucc)
        have cS := cO (o k.succ.succ)
        have h4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (O ε (o k.succ.succ) 0 - O ε (o k.succ.castSucc) 0) * R ε 1 - (O ε (o k.succ.succ) 1 - O ε (o k.succ.castSucc) 1) * R ε 0 := by
          refine eventually_pos (F := fun ε => (O ε (o k.succ.succ) 0 - O ε (o k.succ.castSucc) 0) * R ε 1 - (O ε (o k.succ.succ) 1 - O ε (o k.succ.castSucc) 1) * R ε 0) (by fun_prop) ?_
          have h5 := h3 0
          have hOc : O 0 c 1 = y := by rw [O0, hy]; simp [pic, c2]
          have hOc0 : pic p q κ t (cout c) 0 = O 0 c 0 := by rw [O0]
          rw [Oa, Ob] at hab
          simp only [area, hOc, cons_val_zero, cons_val_one, Pi.zero_apply] at hab h5
          simp only [R, hOc0, cons_val_zero, cons_val_one, zero_mul, sub_zero]
          linarith
        filter_upwards [h4, self_mem_nhdsWithin] with ε h5 (hε : 0 < ε)
        rw [Ic, area_add_smul, h3, zero_add]
        exact mul_pos hε h5
  obtain ⟨ε, hε⟩ := (eventually_all.2 fun i => eventually_all.2 (main i)).exists
  refine isRupert_of_frames hf hg hin hout (screen_products p (Q ε) (K ε) t) ![u + ε * h, ε * y] fun i => ?_
  simp only [screen_mulVec]
  exact mem_interior_of_path (convex_convexHull ℝ _) (v := fun k => O ε (o k)) (fun k => subset_convexHull ℝ _ (Set.mem_range_self (o k))) (by rw [ol, o0]) (hε i)

/-- **The slide for a pentagon, with explicit formulas.** The outer pentagon has the corners `a`, `b`, `d`, `e`, `c`. The number `κ` is given by the heights of `c'` and `c` over the side, and the shift `u` by the third contact. The four inequalities
`ha0`, ..., `hb1` say that the inner side is strictly inside the outer one. They are affine in `t`, and so are all rows. -/
theorem isRupert_of_slide_pentagon {ι : Type*} [Fintype ι] {v : ι → ℝ³} {f g : Fin 3 → ℝ³} {r : ℝ} (hf : ∀ i j, ⟪f i, f j⟫ = if i = j then r else 0) (hg : ∀ i j, ⟪g i, g j⟫ = if i = j then r else 0)
    {a b c d e a' b' c' : ι} {cin cout : ι → Fin 3 → ℝ} (hin : ∀ i k, ⟪f k, v i - v a'⟫ = cin i k) (hout : ∀ i k, ⟪g k, v i - v a⟫ = cout i k)
    (b1' : cin b' 1 = 0) (b2' : cin b' 2 = 0) (c2' : cin c' 2 = 0) (b1 : cout b 1 = 0) (b2 : cout b 2 = 0) (c2 : cout c 2 = 0) (n' : 0 < cin c' 1) (n : 0 < cout c 1)
    {p q κ t u : ℝ} (hq : q ≠ 0 ∨ κ ≠ 0) (hκ : κ * q * (cin c' 1 + cout c 1) = cin c' 1 - cout c 1)
    (hu : u = (1 + p * t) * cout c 0 - (1 - p * t) * cin c' 0 + (q * t + p * κ) * (cin c' 1 + cout c 1))
    (ha0 : 0 < u) (ha1 : u < (1 + p * t) * cout b 0) (hb0 : 0 < u + (1 - p * t) * cin b' 0) (hb1 : u + (1 - p * t) * cin b' 0 < (1 + p * t) * cout b 0)
    (bd : 0 < area (pic p q κ t (cout b)) (pic p q κ t (cout d)) (pic p q κ t (cout a)) ∧ 0 < area (pic p q κ t (cout b)) (pic p q κ t (cout d)) (pic p q κ t (cout c)))
    (de : 0 < area (pic p q κ t (cout d)) (pic p q κ t (cout e)) (pic p q κ t (cout a)) ∧ 0 < area (pic p q κ t (cout d)) (pic p q κ t (cout e)) (pic p q κ t (cout b)) ∧
      0 < area (pic p q κ t (cout d)) (pic p q κ t (cout e)) (pic p q κ t (cout c)))
    (ec : 0 < area (pic p q κ t (cout e)) (pic p q κ t (cout c)) (pic p q κ t (cout a)) ∧ 0 < area (pic p q κ t (cout e)) (pic p q κ t (cout c)) (pic p q κ t (cout b)))
    (inside : ∀ i, i ≠ a' → i ≠ b' → i ≠ c' →
      0 < area (pic p q κ t (cout a)) (pic p q κ t (cout b)) (pic p q (-κ) (-t) (cin i) + ![u, 0]) ∧ 0 < area (pic p q κ t (cout b)) (pic p q κ t (cout d)) (pic p q (-κ) (-t) (cin i) + ![u, 0]) ∧
      0 < area (pic p q κ t (cout d)) (pic p q κ t (cout e)) (pic p q (-κ) (-t) (cin i) + ![u, 0]) ∧ 0 < area (pic p q κ t (cout e)) (pic p q κ t (cout c)) (pic p q (-κ) (-t) (cin i) + ![u, 0]) ∧
      0 < area (pic p q κ t (cout c)) (pic p q κ t (cout a)) (pic p q (-κ) (-t) (cin i) + ![u, 0])) : IsRupert (univ.image v) := by
  have za : pic p q κ t (cout a) = 0 := by
    have : cout a = 0 := by ext k; rw [← hout, sub_self, inner_zero_right]; rfl
    rw [this]; ext k; fin_cases k <;> simp [pic]
  have meet : pic p q κ t (cout c) = pic p q (-κ) (-t) (cin c') + ![u, 0] := by
    ext k; fin_cases k <;> simp [pic, c2, c2']
    · rw [hu]; ring
    · linear_combination hκ
  have hy : 0 < pic p q κ t (cout c) 1 := by
    rcases le_total 0 (q * κ) with h | h
    · simp only [pic, c2, cons_val_one, mul_zero, add_zero]
      exact mul_pos (by linarith) n
    · have e : pic p q κ t (cout c) 1 = (1 - q * κ) * cin c' 1 := by rw [meet]; simp [pic, c2', sub_eq_add_neg]
      rw [e]
      exact mul_pos (by linarith) n'
  have ca : 0 < area (pic p q κ t (cout c)) (pic p q κ t (cout a)) (pic p q κ t (cout b)) := by
    have hb : pic p q κ t (cout b) = ![(1 + p * t) * cout b 0, 0] := by ext k; fin_cases k <;> simp [pic, b1, b2]
    rw [za, hb]
    have := mul_pos hy (ha0.trans ha1)
    simp only [area, Pi.zero_apply, cons_val_zero, cons_val_one]
    linarith
  refine isRupert_of_slide hf hg hin hout b1' b2' c2' b1 b2 c2 n' n hq meet ha0 ha1 hb0 hb1 (M := 4) ![a, b, d, e, c, a] rfl rfl rfl ?_ ?_ ?_ ?_ ?_
  · intro k; fin_cases k
    exacts [bd.1.le, de.1.le, ec.1.le, (area_right _ _).ge]
  · intro k; fin_cases k
    exacts [(area_left _ _).ge, de.2.1.le, ec.2.le, ca.le]
  · intro k; fin_cases k
    · exact add_pos_of_pos_of_nonneg bd.1 (area_left _ _).ge
    · exact add_pos de.1 de.2.1
    · exact add_pos ec.1 ec.2
    · exact add_pos_of_nonneg_of_pos (area_right _ _).ge ca
  · intro k; fin_cases k
    exacts [.inr (.inr bd.2), .inr (.inr de.2.2), .inr (.inl rfl), .inl rfl]
  · intro i h1 h2 h3 k
    obtain ⟨r0, r1, r2, r3, r4⟩ := inside i h1 h2 h3
    fin_cases k
    exacts [r0, r1, r2, r3, r4]

end ContactSlide
