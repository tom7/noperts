module

public import MinimalityExtra
public import MinimalityExtra.NearSeptopert
public import MinimalityExtra.SlidingSides
public import MinimalityExtra.ThreefoldEdge

/-!
# The view in the plane of a face at the apex

The solid `cap x z p` has the apex `0`, the unit vectors `p k` with the product `g` for any two of them, and the vertices
`w k = z p k + x (p i + p j)`. We look along `u = p 0 + r p 1`, in the plane of the face `0, p 0, p 1`, and tilt the view a little toward `p 2`,
such that the apex is hidden behind the edge from `p 0` to `p 1`. If `z < r (2 x - 1)` and `r ≤ 1`, the shadow is the pentagon `p 0, p 1, w 0, p 2, w 1`.
There are two results.

* `r = 1`: If `w 0` and `w 1` are lower than `p 0` and `p 1` (`faceK x z g < 0`), then the view is unimodal.
* `r < 1`: If they are not lower, consider the motion for which the lines `p 0 p 1` and `p 2 w 1` slide along themselves on the screen. The solid gets a
  passage (`FiveSidedShadowWithSlidingSidesIsFree`) if two inequalities hold. One is `faceF x z g r < 0`: The point `w 0` moves to the inner side of the
  line `w 0 p 2`. The other is `0 < faceT x z g r`: `p 1` is above the least steep plane through `p 2` and `w 1`. The other conditions follow.

`isLocallyRupert_cap_face` puts the two together. The polynomials that have to be positive are written with the nonnegative numbers `x - z - 1 / 2`,
`1 - x`, `faceK x z g` and `-g (3 x + z - 1)`. Then all coefficients are positive.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace ThreefoldFace

open Robust ArcCap ThreefoldNear ThreefoldEdge MinimalityExtra

/-! ## A shadow with five sides after a small tilt -/

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [heightAboveSide, MinimalityExtra.det3, MinimalityExtra.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

/-- A strict inequality for a function that is linear in the view holds at all views next to `u`, if it holds at `u`, or if there is
equality at `u` and it holds for the direction `w` of the tilt. -/
theorem eventually_pos {f : ℝ³ → ℝ} {u w : ℝ³} (hf : ∀ t : ℝ, f (u + t • w) = f u + t * f w) (h : 0 < f u ∨ f u = 0 ∧ 0 < f w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f (u + t • w) := by
  rcases h with h | ⟨h, h'⟩
  · have hc : Continuous fun t : ℝ => f u + t * f w := by fun_prop
    filter_upwards [nhdsWithin_le_nhds ((hc.continuousAt (x := 0)).eventually_const_lt (by simpa using h))] with t ht
    rw [hf]; exact ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hf, h, zero_add]; exact mul_pos ht h'

/-- As `SlidingSidesNextToAViewIsLocallyRupert`, but at `u` itself `e` may also be on the least steep plane through `a` and `b`, if the tilt brings
it above this plane. -/
theorem isLocallyRupert_of_tilt {V : Finset ℝ³} {a b c d e u w : ℝ³} {σ : ℝ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (hside : ∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ v ∈ V, v ≠ s.1 → v ≠ s.2 →
      0 < det3 (s.2 - s.1) (v - s.1) u ∨ det3 (s.2 - s.1) (v - s.1) u = 0 ∧ 0 < det3 (s.2 - s.1) (v - s.1) w)
    (hdet : 0 < det3 (e - d) (b - a) u)
    (hp : 0 < σ * ⟪u, a - b⟫) (hh : 0 < σ * ⟪u, c - b⟫) (hs : 0 < σ * ⟪u, b - d⟫) (hk : 0 < σ * ⟪u, e - d⟫)
    (hT : 0 < σ * heightAboveSide d e u b) (ha' : σ * heightAboveSide d e u a < 0)
    (he' : 0 < σ * heightAboveSide a b u e ∨ σ * heightAboveSide a b u e = 0 ∧ 0 < σ * heightAboveSide a b w e)
    (hF : det3 (d - c) (e - d) u * ⟪u, e - d⟫ * heightAboveSide a b u c < det3 (b - a) (d - c) u * ⟪u, a - b⟫ * heightAboveSide d e u c) :
    IsLocallyRupert V := by
  have side : ∀ s ∈ [(a, b), (b, c), (c, d), (d, e), (e, a)], ∀ᶠ t : ℝ in 𝓝[>] 0, IsStrictSide V s.1 s.2 (u + t • w) := fun s hs => by
    refine (Finset.eventually_all V).2 fun v hv => ?_
    by_cases h1 : v = s.1
    · exact Eventually.of_forall fun _ h => absurd h1 h
    by_cases h2 : v = s.2
    · exact Eventually.of_forall fun _ _ h => absurd h2 h
    filter_upwards [eventually_pos (f := fun y => det3 (s.2 - s.1) (v - s.1) y) (fun t => by coords) (hside s hs v hv h1 h2)] with t ht _ _
    exact ht
  simp only [List.forall_mem_cons] at side
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := side
  have li : ∀ x : ℝ³, ∀ t : ℝ, σ * ⟪u + t • w, x⟫ = σ * ⟪u, x⟫ + t * (σ * ⟪w, x⟫) := fun x t => by coords
  have lh : ∀ x y z : ℝ³, ∀ t : ℝ, σ * heightAboveSide x y (u + t • w) z = σ * heightAboveSide x y u z + t * (σ * heightAboveSide x y w z) :=
    fun x y z t => by coords
  have hF' : ∀ᶠ t : ℝ in 𝓝[>] 0, det3 (d - c) (e - d) (u + t • w) * ⟪u + t • w, e - d⟫ * heightAboveSide a b (u + t • w) c <
      det3 (b - a) (d - c) (u + t • w) * ⟪u + t • w, a - b⟫ * heightAboveSide d e (u + t • w) c := by
    have cd : ∀ x y : ℝ³, Continuous fun t : ℝ => det3 x y (u + t • w) := fun x y => by
      have : ∀ t : ℝ, det3 x y (u + t • w) = det3 x y u + t * det3 x y w := fun t => by coords
      simp only [this]; fun_prop
    have ci : ∀ x : ℝ³, Continuous fun t : ℝ => ⟪u + t • w, x⟫ := fun x => by fun_prop
    have ch : ∀ x y z : ℝ³, Continuous fun t : ℝ => heightAboveSide x y (u + t • w) z := fun x y z => by
      have : ∀ t : ℝ, heightAboveSide x y (u + t • w) z = heightAboveSide x y u z + t * heightAboveSide x y w z := fun t => by coords
      simp only [this]; fun_prop
    have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ t : ℝ in 𝓝[>] 0, f t < g t :=
      fun f g hf hg h0 => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h0)
    refine key _ _ (((cd _ _).mul (ci _)).mul (ch _ _ _)) (((cd _ _).mul (ci _)).mul (ch _ _ _)) ?_
    simpa only [Pi.mul_apply, zero_smul, add_zero] using hF
  obtain ⟨t, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩ :=
    (s1.and (s2.and (s3.and (s4.and (s5.and
      ((eventually_pos (w := w) (f := fun y => det3 (e - d) (b - a) y) (fun t => by coords) (Or.inl hdet)).and
      ((eventually_pos (w := w) (f := fun y => σ * ⟪y, a - b⟫) (li _) (Or.inl hp)).and
      ((eventually_pos (w := w) (f := fun y => σ * ⟪y, c - b⟫) (li _) (Or.inl hh)).and
      ((eventually_pos (w := w) (f := fun y => σ * ⟪y, b - d⟫) (li _) (Or.inl hs)).and
      ((eventually_pos (w := w) (f := fun y => σ * ⟪y, e - d⟫) (li _) (Or.inl hk)).and
      ((eventually_pos (w := w) (f := fun y => σ * heightAboveSide d e y b) (lh _ _ _) (Or.inl hT)).and
      ((eventually_pos (w := w) (f := fun y => -(σ * heightAboveSide d e y a)) (fun t => by rw [lh]; ring) (Or.inl (neg_pos.2 ha'))).and
      ((eventually_pos (w := w) (f := fun y => σ * heightAboveSide a b y e) (lh _ _ _) he').and hF'))))))))))))).exists
  exact (fiveSidedShadowWithSlidingSidesIsFree V a b c d e _ σ ha hb hc hd he t1 t2 t3 t4 t5
    ⟨t6, ⟨t7, t8, t9, t10⟩, t11, neg_pos.1 t12, t13, t14⟩).2

/-! ## The polynomials -/

/-- `⟪w 1 - p 0, p 0 + p 1⟫`: how much higher `w 0` and `w 1` are than `p 0` and `p 1`, at the view `p 0 + p 1`. -/
def faceK (x z g : ℝ) : ℝ := (x + z - 1) + g * (3 * x + z - 1)

/-- The coefficients of `faceF`. -/
def faceA (x z g : ℝ) : ℝ := g ^ 2 * (2 * x ^ 2 - 3 * x + z + 1) + g * (4 * x ^ 2 + 6 * x * z - 2 * x + z ^ 2 - 5 * z) +
  (2 * x ^ 2 + 2 * x * z - 3 * x + z ^ 2 + 1)
@[inherit_doc faceA] def faceB (x z g : ℝ) : ℝ := g ^ 2 * (14 * x ^ 2 + 12 * x * z - 13 * x + 2 * z ^ 2 - 7 * z + 2) +
  g * (4 * x ^ 2 + 4 * x * z - 6 * x + 2 * z ^ 2 + 4) + (-2 * x ^ 2 + 3 * x - z - 2)
@[inherit_doc faceA] def faceC (x z g : ℝ) : ℝ := g ^ 2 * (2 * x ^ 2 - 2 * x + 1) + g * (4 * x ^ 2 + 6 * x * z - 4 * x + z ^ 2 - 3 * z) +
  (2 * x ^ 2 + 2 * x * z - 2 * x + z ^ 2 - z + 1)

/-- Negative if, at the view `p 0 + r p 1`, `w 0` moves to the inner side of the line `w 0 p 2` in the motion for which the lines `p 0 p 1` and
`p 2 w 1` slide along themselves. Zero if it moves along the line. -/
def faceF (x z g r : ℝ) : ℝ := faceA x z g + faceB x z g * r + faceC x z g * r ^ 2

/-- The coefficients of `faceT`. -/
def faceα (x z g : ℝ) : ℝ := (1 + g) * (x * (1 - x)) + x * z - g * (1 - x - z ^ 2)
@[inherit_doc faceα] def faceβ (x z g : ℝ) : ℝ := 2 * x ^ 2 - 2 * x + 1 + x * z - z + g * (4 * x ^ 2 + 2 * x * z - 5 * x - z + 1)

/-- Positive if, at the view `p 0 + r p 1`, the point `p 1` is above the least steep plane through `p 2` and `w 1`. -/
def faceT (x z g r : ℝ) : ℝ := faceβ x z g * r - faceα x z g

/-- The inequalities that the other walls leave, with `0 ≤ faceK`. -/
structure Region (x z g : ℝ) : Prop where
  hz : 0 < z
  hxz : 1 / 2 ≤ x - z
  hx1 : x < 1
  hg : g ≤ 0
  hK : 0 ≤ faceK x z g

namespace Region

variable {x z g : ℝ} (H : Region x z g)
include H

theorem hs : 0 ≤ x - z - 1 / 2 := by linarith [H.hxz]
theorem hw : 0 < 1 - x := sub_pos.2 H.hx1
theorem hD : 0 < 3 * x + z - 1 := by linarith [H.hxz, H.hz]
theorem hn : 0 ≤ -g * (3 * x + z - 1) := mul_nonneg (neg_nonneg.2 H.hg) H.hD.le

theorem pos_of_mul {P : ℝ} (h : 0 < (3 * x + z - 1) * P) : 0 < P := (mul_pos_iff_of_pos_left H.hD).1 h
theorem pos_of_mul_sq {P : ℝ} (h : 0 < (3 * x + z - 1) ^ 2 * P) : 0 < P := (mul_pos_iff_of_pos_left (pow_pos H.hD 2)).1 h

end Region

section Inequalities

variable {x z g r : ℝ}

/-- `F (1) = K * (this factor)`. -/
theorem faceF_one_pos (H : Region x z g) : 0 < 2 * (x + z) + g * (6 * x + 2 * z - 4) := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 30 * k ^ 2 + 54 * k * n + 44 * k * s + 76 * k * w + 24 * n ^ 2 + 40 * n * s +
      72 * n * w + 16 * s ^ 2 + 56 * s * w + 48 * w ^ 2 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

/-- The slope of `F` at `r = 1`. -/
theorem faceF_slope_pos (H : Region x z g) : 0 < faceB x z g + 2 * faceC x z g := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 200 * k ^ 4 + 640 * k ^ 3 * n + 570 * k ^ 3 * s + 880 * k ^ 3 * w +
      752 * k ^ 2 * n ^ 2 + 1402 * k ^ 2 * n * s + 2128 * k ^ 2 * n * w + 628 * k ^ 2 * s ^ 2 + 1924 * k ^ 2 * s * w + 1448 * k ^ 2 * w ^ 2 +
      384 * k * n ^ 3 + 1144 * k * n ^ 2 * s + 1680 * k * n ^ 2 * w + 1072 * k * n * s ^ 2 + 3216 * k * n * s * w + 2352 * k * n * w ^ 2 +
      320 * k * s ^ 3 + 1456 * k * s ^ 2 * w + 2168 * k * s * w ^ 2 + 1056 * k * w ^ 3 + 72 * n ^ 4 + 312 * n ^ 3 * s + 432 * n ^ 3 * w +
      464 * n ^ 2 * s ^ 2 + 1344 * n ^ 2 * s * w + 936 * n ^ 2 * w ^ 2 + 288 * n * s ^ 3 + 1280 * n * s ^ 2 * w + 1848 * n * s * w ^ 2 +
      864 * n * w ^ 3 + 64 * s ^ 4 + 384 * s ^ 3 * w + 848 * s ^ 2 * w ^ 2 + 816 * s * w ^ 3 + 288 * w ^ 4 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul_sq (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK, faceB, faceC]; ring

/-- `F` is convex. -/
theorem faceC_pos (H : Region x z g) : 0 < faceC x z g := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 175 * k ^ 4 + 665 * k ^ 3 * n + 530 * k ^ 3 * s + 870 * k ^ 3 * w +
      949 * k ^ 2 * n ^ 2 + 1532 * k ^ 2 * n * s + 2538 * k ^ 2 * n * w + 612 * k ^ 2 * s ^ 2 + 2006 * k ^ 2 * s * w + 1657 * k ^ 2 * w ^ 2 +
      603 * k * n ^ 3 + 1482 * k * n ^ 2 * s + 2478 * k * n ^ 2 * w + 1200 * k * n * s ^ 2 + 3962 * k * n * s * w + 3303 * k * n * w ^ 2 +
      320 * k * s ^ 3 + 1568 * k * s ^ 2 * w + 2584 * k * s * w ^ 2 + 1428 * k * w ^ 3 + 144 * n ^ 4 + 480 * n ^ 3 * s + 810 * n ^ 3 * w +
      592 * n ^ 2 * s ^ 2 + 1968 * n ^ 2 * s * w + 1656 * n ^ 2 * w ^ 2 + 320 * n * s ^ 3 + 1576 * n * s ^ 2 * w + 2616 * n * s * w ^ 2 +
      1458 * n * w ^ 3 + 64 * s ^ 4 + 416 * s ^ 3 * w + 1024 * s ^ 2 * w ^ 2 + 1128 * s * w ^ 3 + 468 * w ^ 4 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul_sq (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK, faceC]; ring

/-- `T` is increasing. -/
theorem faceβ_pos (H : Region x z g) : 0 < faceβ x z g := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 20 * k ^ 3 + 58 * k ^ 2 * n + 56 * k ^ 2 * s + 79 * k ^ 2 * w + 56 * k * n ^ 2 +
      110 * k * n * s + 160 * k * n * w + 52 * k * s ^ 2 + 152 * k * s * w + 111 * k * w ^ 2 + 18 * n ^ 3 + 54 * n ^ 2 * s + 81 * n ^ 2 * w +
      52 * n * s ^ 2 + 156 * n * s * w + 117 * n * w ^ 2 + 16 * s ^ 3 + 72 * s ^ 2 * w + 108 * s * w ^ 2 + 54 * w ^ 3 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK, faceβ]; ring

/-- `T (1)` is positive. -/
theorem faceT_one_pos (H : Region x z g) : 0 < faceβ x z g - faceα x z g := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 10 * k ^ 3 + 29 * k ^ 2 * n + 38 * k ^ 2 * s + 32 * k ^ 2 * w + 28 * k * n ^ 2 +
      74 * k * n * s + 68 * k * n * w + 44 * k * s ^ 2 + 92 * k * s * w + 39 * k * w ^ 2 + 9 * n ^ 3 + 36 * n ^ 2 * s + 36 * n ^ 2 * w +
      44 * n * s ^ 2 + 96 * n * s * w + 45 * n * w ^ 2 + 16 * s ^ 3 + 56 * s ^ 2 * w + 60 * s * w ^ 2 + 18 * w ^ 3 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK, faceα, faceβ]; ring

/-- The root of `T` is larger than `z / (2 x - 1)`. The number is `(α (2 x - 1) - z β) / (1 - x)`. -/
theorem root_pos (H : Region x z g) : 0 < 2 * g * x ^ 2 + 4 * g * x * z - 3 * g * x - g * z + g + 2 * x ^ 2 - x + z ^ 2 - z := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 15 * k ^ 3 + 39 * k ^ 2 * n + 42 * k ^ 2 * s + 48 * k ^ 2 * w + 33 * k * n ^ 2 +
      78 * k * n * s + 84 * k * n * w + 44 * k * s ^ 2 + 100 * k * s * w + 51 * k * w ^ 2 + 9 * n ^ 3 + 36 * n ^ 2 * s + 36 * n ^ 2 * w +
      44 * n * s ^ 2 + 96 * n * s * w + 45 * n * w ^ 2 + 16 * s ^ 3 + 56 * s ^ 2 * w + 60 * s * w ^ 2 + 18 * w ^ 3 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

/-- For the condition that `p 0` is below the plane at `p 2`, `w 1`. -/
theorem ka_pos (H : Region x z g) : 0 < 4 * g * x ^ 2 + 8 * g * x * z - 4 * g * x - 4 * g * z + g + 4 * x ^ 2 - 4 * x + 2 * z ^ 2 + 1 := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 30 * k ^ 3 + 78 * k ^ 2 * n + 64 * k ^ 2 * s + 96 * k ^ 2 * w + 66 * k * n ^ 2 +
      112 * k * n * s + 168 * k * n * w + 52 * k * s ^ 2 + 136 * k * s * w + 102 * k * w ^ 2 + 18 * n ^ 3 + 48 * n ^ 2 * s + 72 * n ^ 2 * w +
      48 * n * s ^ 2 + 120 * n * s * w + 90 * n * w ^ 2 + 16 * s ^ 3 + 56 * s ^ 2 * w + 72 * s * w ^ 2 + 36 * w ^ 3 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

/-- The product of `w 2 - p 0` and `p 2` is positive. -/
theorem kb_pos (H : Region x z g) : 0 < z + g * (2 * x - 1) := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 5 * k ^ 2 + 8 * k * n + 4 * k * s + 11 * k * w + 3 * n ^ 2 + 2 * n * s + 9 * n * w +
      4 * s * w + 6 * w ^ 2 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

/-- After the tilt, `w 1` is above the least steep plane through `p 0` and `p 1`, also if `faceK = 0`. -/
theorem tilt_pos (H : Region x z g) : 0 < x + g * (x + z - 1) := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 10 * k ^ 2 + 19 * k * n + 18 * k * s + 27 * k * w + 9 * n ^ 2 + 18 * n * s +
      27 * n * w + 8 * s ^ 2 + 24 * s * w + 18 * w ^ 2 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

/-- `w 0` and `w 1` are higher than `p 2`, at the view `p 0 + p 1`. -/
theorem rise_pos (H : Region x z g) : 0 < x + z + g * (3 * x + z - 2) := by
  have q : ∀ s w k n : ℝ, 0 ≤ s → 0 < w → 0 ≤ k → 0 ≤ n → 0 < 15 * k ^ 2 + 27 * k * n + 22 * k * s + 38 * k * w + 12 * n ^ 2 + 20 * n * s +
      36 * n * w + 8 * s ^ 2 + 28 * s * w + 24 * w ^ 2 := by
    intro s w k n hs hw hk hn; positivity
  refine H.pos_of_mul (lt_of_lt_of_eq (q _ _ _ _ H.hs H.hw H.hK H.hn) ?_)
  simp only [faceK]; ring

end Inequalities

/-- What follows from the two inequalities for the ratio `r`. -/
theorem ratio {x z g r : ℝ} (H : Region x z g) (hF : faceF x z g r < 0) (hT : 0 < faceT x z g r) : r < 1 ∧ z < r * (2 * x - 1) := by
  constructor
  · by_contra! h
    have h1 : faceF x z g r = faceK x z g * (2 * (x + z) + g * (6 * x + 2 * z - 4)) + (faceB x z g + 2 * faceC x z g) * (r - 1) +
        faceC x z g * (r - 1) ^ 2 := by simp only [faceF, faceK, faceA, faceB, faceC]; ring
    have h2 := mul_nonneg H.hK (faceF_one_pos H).le
    have h3 := mul_nonneg (faceF_slope_pos H).le (sub_nonneg.2 h)
    have h4 := mul_nonneg (faceC_pos H).le (sq_nonneg (r - 1))
    linarith
  · have hx : 0 < 2 * x - 1 := by linarith [H.hz, H.hxz]
    have h1 := mul_pos hx hT
    have h2 := mul_pos H.hw (root_pos H)
    refine sub_pos.1 ((mul_pos_iff_of_pos_left (faceβ_pos H)).1 (lt_of_lt_of_eq (add_pos h1 h2) ?_))
    simp only [faceT, faceα, faceβ]; ring

/-! ## Coordinates in the basis of the three edges -/

/-- The determinant of three coordinate vectors. -/
def dd (a b c : Fin 3 → ℝ) : ℝ := (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2

theorem comb_sub (p : Fin 3 → ℝ³) (c d : Fin 3 → ℝ) : comb p c - comb p d = comb p (c - d) := by
  simp only [comb, Pi.sub_apply]; module

theorem det3_comb (p : Fin 3 → ℝ³) (a b c : Fin 3 → ℝ) : det3 (comb p a) (comb p b) (comb p c) = det3 (p 0) (p 1) (p 2) * dd a b c := by
  simp [comb, MinimalityExtra.det3, dd]; ring

/-- `heightAboveSide` in coordinates. -/
def hd (g : ℝ) (a b u v : Fin 3 → ℝ) : ℝ := ht g u (v - a) * ht g (b - a) (b - a) - ht g u (b - a) * ht g (b - a) (v - a)

theorem height_comb {g : ℝ} {p : Fin 3 → ℝ³} (hp : Sym g p) (a b u v : Fin 3 → ℝ) :
    heightAboveSide (comb p a) (comb p b) (comb p u) (comb p v) = hd g a b u v := by
  have h : ∀ a b u v : ℝ³, heightAboveSide a b u v = ⟪u, v - a⟫ * ⟪b - a, b - a⟫ - ⟪u, b - a⟫ * ⟪b - a, v - a⟫ := fun a b u v => by coords
  rw [h]; simp only [comb_sub, inner_comb hp, hd]

/-- The vertex `k` is to the left of the line from `i` to `j`, after a small tilt toward `p 2`. -/
def Left (x z r : ℝ) (i j k : Fin 7) : Prop :=
  0 < dd (cv x z j - cv x z i) (cv x z k - cv x z i) ![1, r, 0] ∨
    dd (cv x z j - cv x z i) (cv x z k - cv x z i) ![1, r, 0] = 0 ∧ 0 < dd (cv x z j - cv x z i) (cv x z k - cv x z i) ![0, 0, 1]

/-- Writes out the coordinates. -/
local macro "vals" : tactic => `(tactic|
  simp only [hd, ht, dd, cv0, cv1, cv2, cv3, cv4, cv5, cv6, dt, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- The value at the side is the given positive number. -/
local macro "val" h:term : tactic => `(tactic|
  exact fun _ _ => Or.inl (lt_of_lt_of_eq $h (by vals; ring)))

section Sides

variable {x z r : ℝ}

theorem side12 (hz : 0 < z) (hx : 0 < x) (hr : 0 < 1 + r) : ∀ k, k ≠ 1 → k ≠ 2 → Left x z r 1 2 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => Or.inr ⟨by vals; ring, by vals; norm_num⟩
  · exact fun h _ => absurd rfl h
  · exact fun _ h => absurd rfl h
  · val hr
  · val (mul_pos hx hr)
  · val (mul_pos hx hr)
  · val (mul_pos hz hr)

theorem side24 (hx : 0 < x) (hd : 0 < x - z) (hx1 : 0 < 1 - x) (hz : 0 < z) (hr0 : 0 < r) (hr : 0 < 1 + r) (h1 : 0 < 2 * x - 1 - z * r) :
    ∀ k, k ≠ 2 → k ≠ 4 → Left x z r 2 4 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val hx
  · val (mul_pos hx hr)
  · exact fun h _ => absurd rfl h
  · val h1
  · exact fun _ h => absurd rfl h
  · val (mul_pos (mul_pos hx hd) hr)
  · val (add_pos (mul_pos hd hx1) (mul_pos hr0 (mul_pos hd (add_pos hx hz))))

theorem side43 (hd : 0 < x - z) (hx1 : 0 < 1 - x) (hr : 0 < 1 + r) (h1 : 0 < 2 * x - 1 - z * r) (h2 : 0 < x - r * (x + z - 1))
    (h3 : 0 < x - z * r) : ∀ k, k ≠ 4 → k ≠ 3 → Left x z r 4 3 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val h3
  · val h2
  · val h1
  · exact fun _ h => absurd rfl h
  · exact fun h _ => absurd rfl h
  · val (mul_pos (mul_pos hd hx1) hr)
  · val (mul_pos hd h2)

theorem side35 (hd : 0 < x - z) (hx1 : 0 < 1 - x) (hr : 0 < 1 + r) (h4 : 0 < r * (2 * x - 1) - z) (h5 : 0 < r * x - (x + z - 1))
    (h6 : 0 < r * x - z) : ∀ k, k ≠ 3 → k ≠ 5 → Left x z r 3 5 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val h6
  · val h4
  · val h5
  · exact fun h _ => absurd rfl h
  · val (mul_pos (mul_pos hd hx1) hr)
  · exact fun _ h => absurd rfl h
  · val (mul_pos hd h5)

theorem side51 (hx : 0 < x) (hd : 0 < x - z) (hx1 : 0 < 1 - x) (hz : 0 < z) (hr0 : 0 < r) (hr : 0 < 1 + r) (h4 : 0 < r * (2 * x - 1) - z) :
    ∀ k, k ≠ 5 → k ≠ 1 → Left x z r 5 1 k := by
  refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · val (mul_pos hx hr0)
  · exact fun _ h => absurd rfl h
  · val (mul_pos hx hr)
  · val h4
  · val (mul_pos (mul_pos hx hd) hr)
  · exact fun h _ => absurd rfl h
  · val (add_pos (mul_pos hd (add_pos hx hz)) (mul_pos hr0 (mul_pos hd hx1)))

end Sides

/-! ## Two sides slide -/

section Solid

variable {x z g : ℝ} {p : Fin 3 → ℝ³}

/-- Two sides of the shadow slide, for a basis of positive orientation. -/
theorem of_slide (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (H : Region x z g) {r : ℝ} (hF : faceF x z g r < 0) (hT : 0 < faceT x z g r) :
    IsLocallyRupert (Finset.univ.image fun i => cap x z p i) := by
  obtain ⟨hr1, h4⟩ := ratio H hF hT
  have hz := H.hz
  have hd : 0 < x - z := by linarith [H.hxz]
  have hx : 0 < x := by linarith
  have hw := H.hw
  have h2x : 0 < 2 * x - 1 := by linarith [H.hxz]
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right h2x).1 (hz.trans h4)
  have h4 := sub_pos.2 h4
  have hr : 0 < 1 + r := by linarith
  have hr1' : 0 < 1 - r := sub_pos.2 hr1
  have hg1 : 0 < 1 - g := by linarith [H.hg]
  have zr := mul_pos hz hr1'
  have h1 : 0 < 2 * x - 1 - z * r := by linarith [H.hxz]
  have h3 : 0 < x - z * r := by linarith
  have h2 : 0 < x - r * (x + z - 1) := by
    have := mul_pos hr0 hw
    linarith
  have h6 : 0 < r * x - z := by
    have := mul_pos hr0 hw
    linarith
  have h5 : 0 < r * x - (x + z - 1) := by
    -- `r x (2 x - 1) > x z = (2 x - 1) (x + z - 1) + (1 - x) (2 x + z - 1)`
    refine (mul_pos_iff_of_pos_left h2x).1 (lt_of_lt_of_eq (add_pos (mul_pos hx h4) (mul_pos hw (by linarith : 0 < 2 * x + z - 1))) ?_)
    ring
  have hm : ∀ i, cap x z p i ∈ Finset.univ.image fun i => cap x z p i := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hinj : ∀ i j, cap x z p i ≠ cap x z p j → i ≠ j := fun i j h e => h (e ▸ rfl)
  have side : ∀ i j, (∀ k, k ≠ i → k ≠ j → Left x z r i j k) → ∀ v ∈ Finset.univ.image fun i => cap x z p i,
      v ≠ cap x z p i → v ≠ cap x z p j → 0 < det3 (cap x z p j - cap x z p i) (v - cap x z p i) (comb p ![1, r, 0]) ∨
        det3 (cap x z p j - cap x z p i) (v - cap x z p i) (comb p ![1, r, 0]) = 0 ∧
          0 < det3 (cap x z p j - cap x z p i) (v - cap x z p i) (comb p ![0, 0, 1]) := by
    intro i j h v hv v1 v2
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    simp only [cap_eq_comb, comb_sub, det3_comb]
    exact (h k (hinj _ _ v1) (hinj _ _ v2)).imp (mul_pos hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos hD h.2⟩
  have hKr := mul_nonneg H.hK hr0.le
  refine isLocallyRupert_of_tilt (a := cap x z p 1) (b := cap x z p 2) (c := cap x z p 4) (d := cap x z p 3) (e := cap x z p 5)
    (u := comb p ![1, r, 0]) (w := comb p ![0, 0, 1]) (σ := 1) (hm 1) (hm 2) (hm 4) (hm 3) (hm 5) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.forall_mem_cons]
    exact ⟨side 1 2 (side12 hz hx hr), side 2 4 (side24 hx hd hw hz hr0 hr h1), side 4 3 (side43 hd hw hr h1 h2 h3),
      side 3 5 (side35 hd hw hr h4 h5 h6), side 5 1 (side51 hx hd hw hz hr0 hr h4), by simp⟩
  all_goals simp only [cap_eq_comb, comb_sub, det3_comb, inner_comb hp, height_comb hp, one_mul]
  · exact mul_pos hD (lt_of_lt_of_eq (mul_pos hw hr) (by vals; ring))
  · exact lt_of_lt_of_eq (mul_pos hg1 hr1') (by vals; ring)
  · exact lt_of_lt_of_eq (add_pos_of_nonneg_of_pos hKr (mul_pos hr1' (kb_pos H))) (by vals; simp only [faceK]; ring)
  · exact lt_of_lt_of_eq (mul_pos hg1 hr0) (by vals; ring)
  · exact lt_of_lt_of_eq (add_pos (mul_pos hr0 (rise_pos H)) (mul_pos hr1' (tilt_pos H))) (by vals; ring)
  · exact lt_of_lt_of_eq (mul_pos hg1 hT) (by vals; simp only [faceT, faceα, faceβ]; ring)
  · refine neg_pos.1 ((mul_pos_iff_of_pos_left h2x).1 (lt_of_lt_of_eq
      (mul_pos hg1 (add_pos (mul_pos (kb_pos H) h4) (mul_pos hw (ka_pos H)))) ?_))
    vals; ring
  · rcases H.hK.lt_or_eq with h | h
    · exact Or.inl (lt_of_lt_of_eq (mul_pos (mul_pos hg1 hr) h) (by vals; simp only [faceK]; ring))
    · refine Or.inr ⟨?_, lt_of_lt_of_eq (mul_pos (mul_pos two_pos hg1) (tilt_pos H)) (by vals; ring)⟩
      refine Eq.trans ?_ (show (1 - g) * (1 + r) * faceK x z g = 0 by rw [← h, mul_zero])
      vals; simp only [faceK]; ring
  · have h := mul_pos hD (mul_pos (mul_pos (mul_pos (mul_pos hg1 hw) hd) hr) (neg_pos.2 hF))
    refine sub_pos.1 (lt_of_lt_of_eq h ?_)
    vals; simp only [faceF, faceA, faceB, faceC]; ring

/-! ## Unimodality -/

/-- The edge from `w 0` to `p 2`. -/
theorem e43 (H : Shape x z) : IsEdge x z 4 3 ![1 - x, 1 - x, x + z] ![1 - 2 * x, z, z] := by
  refine (suppS2 H.hz H.hx H.hn H.hm).isEdge (suppT0 H.hz H.hn H.hm) (by decide) ⟨2 * x + z - 1, 1, H.hn, one_pos, ?_, ?_, ?_⟩ <;>
    simp only [cv3, cv4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- `w 0` and `w 1` are lower than `p 0` and `p 1`, for a basis of positive orientation. -/
theorem of_low {a : ℝ³} {s : ℝ} (hs : 0 < s) (hp : Sym g p) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hg : g ≤ 0) (hg' : 0 < 1 + 2 * g) (hz : 0 < z)
    (hxz : 1 / 2 ≤ x - z) (hx1 : x < 1) (hK : faceK x z g < 0) : IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have H : Shape x z := ⟨hz, by linarith, by linarith⟩
  refine unimodal_outline5 hs hp hD H ![1, 1, 0] ![0, 0, 1] ![1, 2, 4, 3, 5] (by decide) H.e12 H.e24 (e43 H) H.e35 H.e51
    ⟨Or.inl ?_, Or.inr ⟨?_, ?_⟩⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ⟨Or.inl ?_, Or.inl ?_⟩ ?_ (Or.inl ?_) ?_
  any_goals
    simp only [dt_mk]
    linarith
  · change ht g (cv x z 4) _ < ht g (cv x z 2) _
    refine sub_pos.1 (lt_of_lt_of_eq (neg_pos.2 hK) ?_)
    vals; simp only [faceK]; ring
  · change ht g (cv x z 3) _ < ht g (cv x z 4) _
    refine sub_pos.1 (lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (mul_pos hg' (by linarith : 0 < x + z))
      (mul_nonneg (neg_nonneg.2 hg) (by linarith : 0 ≤ 2 - x + z))) ?_)
    vals; ring
  · change ht g (cv x z 5) _ < ht g (cv x z 1) _
    refine sub_pos.1 (lt_of_lt_of_eq (neg_pos.2 hK) ?_)
    vals; simp only [faceK]; ring

end Solid

/-! ## The result -/

/-- At `faceK = 0`, both inequalities hold for `r` a little below 1. -/
theorem exists_ratio {x z g : ℝ} (H : Region x z g) (hK : faceK x z g = 0) : ∃ r, faceF x z g r < 0 ∧ 0 < faceT x z g r := by
  have hB := faceF_slope_pos H
  have hC := faceC_pos H
  have hβ := faceβ_pos H
  have hT := faceT_one_pos H
  -- `r = 1 - y`, where `y C < B + 2 C` and `y β < β - α`
  obtain ⟨y, hy, y1, y2⟩ : ∃ y : ℝ, 0 < y ∧ y * faceC x z g < faceB x z g + 2 * faceC x z g ∧ y * faceβ x z g < faceβ x z g - faceα x z g := by
    obtain ⟨y, hy, hy'⟩ := exists_between (lt_min (div_pos hB hC) (div_pos hT hβ))
    exact ⟨y, hy, (lt_div_iff₀ hC).1 (hy'.trans_le (min_le_left _ _)), (lt_div_iff₀ hβ).1 (hy'.trans_le (min_le_right _ _))⟩
  refine ⟨1 - y, ?_, by simp only [faceT]; linarith⟩
  have e : faceF x z g (1 - y) = faceK x z g * (2 * (x + z) + g * (6 * x + 2 * z - 4)) -
      y * (faceB x z g + 2 * faceC x z g - y * faceC x z g) := by simp only [faceF, faceK, faceA, faceB, faceC]; ring
  rw [e, hK, zero_mul, zero_sub]
  exact neg_neg_of_pos (mul_pos hy (sub_pos.2 y1))

/-- A solid `cap x z p` can be scaled and shifted. -/
theorem scaled {a : ℝ³} {s x z : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (h : IsLocallyRupert (Finset.univ.image fun i => cap x z p i)) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have h1 := isLocallyRupert_image_add a _ (isLocallyRupert_image_smul s hs.ne' _ h)
  rw [Finset.image_image, Finset.image_image] at h1
  convert h1 using 2
  ext1 i
  simp only [Function.comp]

/-- It is enough to consider bases of positive orientation: Else exchange two of the edges. -/
theorem of_orientation {a : ℝ³} {s x z g : ℝ} (hg : g < 1) (hg' : 0 < 1 + 2 * g)
    (h : ∀ p : Fin 3 → ℝ³, Sym g p → 0 < det3 (p 0) (p 1) (p 2) → IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i))
    {p : Fin 3 → ℝ³} (hp : Sym g p) : IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  rcases (det3_ne_zero_of_sym hp hg hg').lt_or_gt with hD | hD
  · have hD' : 0 < det3 ((p ∘ Equiv.swap (0 : Fin 3) 1) 0) ((p ∘ Equiv.swap (0 : Fin 3) 1) 1) ((p ∘ Equiv.swap (0 : Fin 3) 1) 2) := by
      change 0 < det3 (p 1) (p 0) (p 2)
      simp only [MinimalityExtra.det3] at hD ⊢
      linarith
    convert h _ (hp.perm (Equiv.swap (0 : Fin 3) 1)) hD' using 1
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := cap_perm' x z p (Equiv.swap (0 : Fin 3) 1) i
      exact ⟨j, by rw [hj]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := cap_perm x z p (Equiv.swap (0 : Fin 3) 1) i
      exact ⟨j, by rw [hj]⟩
  · exact h p hp hD

/-- The two inequalities `faceF < 0 < faceT` can hold together with the five conditions of `SymmetricNopertsSatisfy`: for `x = 19 / 25`, `z = 13 / 50`,
`g = 0`, `r = 4 / 5`. (The third condition is the inequality for `x ^ 2 + 2 x z - x - z`, for `g = 0`.) So these five conditions are not sufficient. -/
theorem instance_slide : Region (19 / 25) (13 / 50) 0 ∧ 0 < faceK (19 / 25) (13 / 50) 0 ∧
    ((19 / 25) ^ 2 + 2 * (19 / 25) * (13 / 50) - 19 / 25 - 13 / 50 : ℝ) ≤ 0 ∧ faceF (19 / 25) (13 / 50) 0 (4 / 5) < 0 ∧
    0 < faceT (19 / 25) (13 / 50) 0 (4 / 5) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [faceK, faceF, faceA, faceB, faceC, faceT, faceα, faceβ]

end ThreefoldFace

namespace ThreefoldNear

open ThreefoldFace MinimalityExtra

/-- **The view in the plane of a face at the apex.** The solid is locally Rupert in two cases.

* At the view `p 0 + p 1`, the points `w 0` and `w 1` are not higher than `p 0` and `p 1`.
* There is a view `p 0 + r p 1` with these two properties. If the edges `p 0 p 1` and `p 2 w 1` slide along their own lines on the screen, then
  `w 0` moves to the inner side of the line `w 0 p 2`. And `p 1` is above the least steep plane through `p 2` and `w 1`.

The conditions `z < x` and `1 < 2 x + z` say that the solid has the faces of the Septopert. The angles at the apex are arbitrary. -/
theorem isLocallyRupert_cap_face {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g)
    (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z)
    (h : faceK x z g ≤ 0 ∨ ∃ r, faceF x z g r < 0 ∧ 0 < faceT x z g r) :
    IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  -- outside the region of the other walls, the solid is locally Rupert anyway
  rcases lt_or_ge (x - z) (1 / 2) with hxz | hxz
  · exact isLocallyRupert_cap_small hs hp hg hg' hzx hxz
  rcases le_or_gt 1 x with hx1 | hx1
  · exact isLocallyRupert_cap_edge hs hp hg hg' hz hzx h1 (Or.inl hx1)
  rcases lt_or_ge 0 g with hg0 | hg0
  · exact isLocallyRupert_cap hs hp hg0 hg hz hzx (by linarith) hx1
  refine of_orientation hg hg' (fun p hp hD => ?_) hp
  rcases lt_or_ge (faceK x z g) 0 with hK | hK
  · exact of_low hs hp hD hg0 hg' hz hxz hx1 hK
  have H : Region x z g := ⟨hz, hxz, hx1, hg0, hK⟩
  obtain ⟨r, hF, hT⟩ := h.elim (fun h => exists_ratio H (le_antisymm h hK)) id
  exact scaled hs (of_slide hp hD H hF hT)

end ThreefoldNear
