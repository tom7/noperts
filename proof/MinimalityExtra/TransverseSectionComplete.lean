module

public import MinimalityExtra.TransverseSectionPassage

@[expose] public section

/-!
# Round 2 (31) complete: direct rigid-velocity passage from section perturbations

Completes the full chain of `7f/PROOF-ROUNDS.md#round-2--turn-the-section-perturbations-into-a-passage`:

1. `hasInwardMotion_of_subset_normals`: Factored-out version of
   `Minimality.FreeCorners.hasInwardMotion_of_subset` that accepts the strict
   outer-normal inequality `⟪n, cross ω x + τ⟫ < 0` directly (no `TiltCert`,
   no cyclic polygon order).
2. `section_outer_normal_neg`: For any outer normal `n` with `n 2 = 0` that is
   strictly smaller at the target `(X, Y)` than at `(x, y)`, the exact rigid
   motion `(secOmega g a m, secTau g h a b m c)` satisfies
   `⟪n, cross ω p + τ⟫ < 0`.
3. `exists_target_line_from_interior`: Given `xL < X i < xR` for all `i` and a
   point `(x₀, y₀)` with `xL < x₀ < xR`, constructs `m, c` and `t ∈ (0, 1)` so
   every target `(X i, m * X i + c)` is a convex combination of `(xL, yL)`,
   `(xR, yR)`, and `(x₀, y₀)` with strictly positive weight `t` on `(x₀, y₀)`.
4. `section_perturbation_isLocallyRupert`: Puts (1)–(3) and
   `exists_bracketed_target_x` together: any finite set `W` of distinct points
   lying on the transverse plane `z = h + g * y` (`g ≠ 0`), with distinct `x`
   and `y` coordinates, an interior point `(x₀, y₀)` in `conv(W)` (strictly
   inside every supporting line), and whose shadow covers `V ⊇ W`, gives
   `IsLocallyRupert V`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow Minimality.FreeCorners
open MinimalityExtra.TransverseSectionPassage

namespace MinimalityExtra.TransverseSectionComplete

/-- **Factored-out `FreeCorners` normal test (Round 2):**
Same proof as `Minimality.FreeCorners.hasInwardMotion_of_subset`, but takes
the strict outer-normal inequality `hinw` and shadow nondegeneracy `hnondeg`
directly instead of `TiltCert`. -/
theorem hasInwardMotion_of_subset_normals {V W : Finset ℝ³} {d ω τ : ℝ³}
    (hWV : W ⊆ V)
    (hnondeg : ∃ p ∈ W, ∃ q ∈ W, ∃ r ∈ W, det3 (q - p) (r - p) d ≠ 0)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • d ∈ convexHull ℝ (W : Set ℝ³))
    (hinw : ∀ x ∈ W, ∀ n : ℝ³, n ≠ 0 → ⟪n, d⟫ = 0 →
      (∀ y ∈ W, ⟪n, y⟫ ≤ ⟪n, x⟫) → ⟪n, cross ω x + τ⟫ < 0) :
    HasInwardMotion V := by
  classical
  obtain ⟨p, hp, q, hq, r, hr, hD⟩ := hnondeg
  have hpV : p ∈ V := hWV hp
  have hqV : q ∈ V := hWV hq
  have hrV : r ∈ V := hWV hr
  choose! s hs using hsh
  set t := cross ω d
  have hc0 : ContinuousAt (fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t)) 0 := by
    have : Continuous fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t) := by unfold det3; fun_prop
    exact this.continuousAt
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), det3 (q - p) (r - p) (d + ε • t) ≠ 0 :=
    hc0.eventually_ne (by simpa using hD)
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ n ∈ Metric.sphere (0 : ℝ³) 1,
      ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧
         0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    refine (isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
      (P := fun ε n => ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧
         0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫))
      fun n hn => ?_
    have hcl : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0 ∧
        (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) ∧
        0 ≤ s x * ⟪z.2, t⟫ ∧ 0 ≤ ⟪z.2, cross ω x + τ⟫} := by
      have c1 : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0} :=
        isClosed_eq (by fun_prop) (by fun_prop)
      have c2 : IsClosed {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by
        have : {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} =
            ⋂ y ∈ V, {z : ℝ × ℝ³ | ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by ext z; simp
        rw [this]
        exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
      have c3 : IsClosed {z : ℝ × ℝ³ | 0 ≤ s x * ⟪z.2, t⟫} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have c4 : IsClosed {z : ℝ × ℝ³ | 0 ≤ ⟪z.2, cross ω x + τ⟫} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter (c2.inter (c3.inter c4))
    refine hcl.isOpen_compl.mem_nhds fun hbad => ?_
    obtain ⟨b1, b2, b3, b4⟩ := hbad
    simp only [zero_smul, add_zero] at b1 b2 b3 b4
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    have em : ⟪n, x + s x • d⟫ = ⟪n, x⟫ := by
      rw [inner_add_right, real_inner_smul_right, b1]; ring
    have h1 := (neg_of_mem_convexHull (ω := ω) (τ := τ) (fun y hy => b2 y (hWV hy))
      (fun y hy e => hinw y hy n hn0 b1 fun z hz => (b2 z (hWV hz)).trans e.ge)
      (hs x hx)).2 em
    have ec : ∀ a b : ℝ³, Minimality.cross a b = cross a b := fun a b => by
      ext i; fin_cases i <;> simp [Minimality.cross, cross]
    have h2 : Minimality.cross ω (x + s x • d) = Minimality.cross ω x + s x • t := by
      rw [ec ω (x + s x • d), ec ω x]
      dsimp [t]; ext i; fin_cases i <;> simp [cross] <;> ring
    rw [h2, ec ω x] at h1
    simp only [inner_add_right, real_inner_smul_right] at h1 b4
    linarith
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((ev1.and ev2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ))).exists
  have hε : 0 < ε := hε
  have ed : ∀ a b c : ℝ³, det3 a b c = Minimality.det3 a b c := fun a b c => by
    rw [Minimality.det3_expand]; rfl
  refine hasInwardMotion_of_normals (w := d + ε • t) (ω := ω) (τ := τ) ?_ hpV hqV hrV (by rwa [← ed])
    fun x hx n hn hnw hmax => ?_
  · intro h0; rw [h0] at h1; exact h1 (by simp [det3])
  · by_contra hc
    refine h2 x hx n (by simpa using hn) ⟨hnw, hmax, ?_, not_lt.1 hc⟩
    have h3 : ⟪n, x + s x • d⟫ ≤ ⟪n, x⟫ :=
      convexHull_min (t := {y : ℝ³ | ⟪n, y⟫ ≤ ⟪n, x⟫}) (fun y hy => hmax y (hWV hy))
        (convex_halfSpace_le (innerₛₗ ℝ n).isLinear _) (hs x hx)
    rw [inner_add_right, real_inner_smul_right] at h3 hnw
    have e : ⟪n, d⟫ = -(ε * ⟪n, t⟫) := by linarith
    rw [e] at h3
    have h4 : 0 ≤ ε * (s x * ⟪n, t⟫) := by linarith
    exact nonneg_of_mul_nonneg_right h4 hε

/-- **Outer-normal negativity from the exact section motion (Round 2):**
For `p = (x, y, h + g * y)` (`g ≠ 0`) and `n` orthogonal to `e₃` (`n 2 = 0`),
if the target `(X, Y)` with `X = x + a * y + b`, `Y = m * X + c` satisfies
`n 0 * X + n 1 * Y < n 0 * x + n 1 * y`, then
`⟪n, cross (secOmega g a m) p + secTau g h a b m c⟫ < 0`. -/
theorem section_outer_normal_neg {g h a b m c x y : ℝ} (hg : g ≠ 0) {n : ℝ³}
    (hn2 : n 2 = 0)
    (htgt : n 0 * (x + (a * y + b)) + n 1 * (m * (x + (a * y + b)) + c) <
            n 0 * x + n 1 * y) :
    let p : ℝ³ := WithLp.toLp 2 ![x, y, h + g * y]
    ⟪n, cross (secOmega g a m) p + secTau g h a b m c⟫ < 0 := by
  dsimp only
  obtain ⟨vx, vy⟩ := section_vel_eq_displacement (g := g) (h := h) (a := a) (b := b)
    (m := m) (c := c) (x := x) (y := y) hg
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial, hn2]
  rw [vx, vy]
  linarith

/-- **Step 2 target line construction (Round 2):**
Given `xL < X i < xR` for all `i : ι` and a point `(x₀, y₀)` with
`xL < x₀ < xR`, there exist `m, c : ℝ` and `t ∈ (0, 1)` such that for every
`i`, the target `(X i, m * X i + c)` is a convex combination of
`(xL, yL)`, `(xR, yR)`, and `(x₀, y₀)` with strictly positive weight `t` on
`(x₀, y₀)`. -/
theorem exists_target_line_from_interior {ι : Type*} [Fintype ι] [Nonempty ι]
    (X : ι → ℝ) {xL yL xR yR x₀ y₀ : ℝ}
    (hXL : ∀ i, xL < X i) (hXR : ∀ i, X i < xR)
    (hx₀L : xL < x₀) (hx₀R : x₀ < xR) :
    ∃ m c t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i : ι,
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β + t = 1 ∧
        α * xL + β * xR + t * x₀ = X i ∧
        α * yL + β * yR + t * y₀ = m * X i + c := by
  classical
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i => X i - xL) :=
    (Finset.lt_inf'_iff _).mpr fun i _ => sub_pos.mpr (hXL i)
  have hmax_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i => xR - X i) :=
    (Finset.lt_inf'_iff _).mpr fun i _ => sub_pos.mpr (hXR i)
  let mL := Finset.univ.inf' Finset.univ_nonempty (fun i => X i - xL)
  let mR := Finset.univ.inf' Finset.univ_nonempty (fun i => xR - X i)
  let t : ℝ := min (1 / 2) (min (mL / (2 * (x₀ - xL))) (mR / (2 * (xR - x₀))))
  have ht0 : 0 < t := lt_min (by norm_num)
    (lt_min (div_pos hmin_pos (by linarith)) (div_pos hmax_pos (by linarith)))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set pxL := (1 - t) * xL + t * x₀
  set pyL := (1 - t) * yL + t * y₀
  set pxR := (1 - t) * xR + t * x₀
  set pyR := (1 - t) * yR + t * y₀
  have hpxL_lt : ∀ i : ι, pxL < X i := by
    intro i
    have h1 : t ≤ mL / (2 * (x₀ - xL)) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : t * (2 * (x₀ - xL)) ≤ mL := (le_div_iff₀ (by linarith)).mp h1
    have h3 : mL ≤ X i - xL := Finset.inf'_le _ (Finset.mem_univ i)
    dsimp [pxL]; nlinarith
  have hpxR_gt : ∀ i : ι, X i < pxR := by
    intro i
    have h1 : t ≤ mR / (2 * (xR - x₀)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : t * (2 * (xR - x₀)) ≤ mR := (le_div_iff₀ (by linarith)).mp h1
    have h3 : mR ≤ xR - X i := Finset.inf'_le _ (Finset.mem_univ i)
    dsimp [pxR]; nlinarith
  have hspan : 0 < pxR - pxL := by
    let i0 : ι := Classical.arbitrary ι
    linarith [hpxL_lt i0, hpxR_gt i0]
  set m := (pyR - pyL) / (pxR - pxL)
  set c := pyL - m * pxL
  refine ⟨m, c, t, ht0, ht1, fun i => ?_⟩
  set s := (pxR - X i) / (pxR - pxL)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hpxR_gt i]) hspan.le
  have hs1 : 0 ≤ 1 - s := by
    have : s ≤ 1 := (div_le_one hspan).mpr (by linarith [hpxL_lt i])
    linarith
  refine ⟨s * (1 - t), (1 - s) * (1 - t), by nlinarith, by nlinarith, by ring, ?_, ?_⟩
  · dsimp [pxL, pxR, s] at *
    have hne : pxR - pxL ≠ 0 := hspan.ne'
    have h1 : (pxR - X i) / (pxR - pxL) * ((1 - t) * xL + t * x₀) +
        (1 - (pxR - X i) / (pxR - pxL)) * ((1 - t) * xR + t * x₀) = X i := by
      dsimp [pxL, pxR]; field_simp [hne]; ring
    linarith
  · have hY : (pxR - X i) / (pxR - pxL) * pyL +
        (1 - (pxR - X i) / (pxR - pxL)) * pyR = m * X i + c := by
      dsimp [m, c]; field_simp [hspan.ne']; ring
    dsimp [pyL, pyR] at hY
    dsimp [s]
    linarith

/-- **Round 2 (31) end-to-end local Rupert theorem:**
Given a finite family of points `P i = (x i, y i, h + g * y i)` (`g ≠ 0`) with:
- distinct `x`-extrema `iL, iR` having `y iL ≠ y iR`,
- an interior screen point `(x₀, y₀)` strictly inside every supporting line of
  the shadow of `W = image P univ` (with `x iL < x₀ < x iR`),
- nondegenerate shadow (`det3 ≠ 0`), and
- `W ⊆ V` whose shadow covers `V` along `e₃ = (0, 0, 1)`,
the solid `V` is locally Rupert! -/
theorem section_perturbation_isLocallyRupert {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Finset ℝ³} {x y : ι → ℝ} {g h x₀ y₀ : ℝ}
    (hg : g ≠ 0) (iL iR : ι)
    (hx_lt : x iL < x iR)
    (hmin : ∀ i, i ≠ iL → x iL < x i)
    (hmax : ∀ i, i ≠ iR → x i < x iR)
    (hy_ne : y iL ≠ y iR)
    (hx₀L : x iL < x₀) (hx₀R : x₀ < x iR)
    (hsub : Finset.univ.image (fun i => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)) ⊆ V)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • (WithLp.toLp 2 ![0, 0, 1] : ℝ³) ∈
      convexHull ℝ ((Finset.univ.image
        (fun i => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)) : Finset ℝ³) : Set ℝ³))
    (hnondeg : ∃ p ∈ Finset.univ.image (fun i => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)),
      ∃ q ∈ Finset.univ.image (fun i => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)),
      ∃ r ∈ Finset.univ.image (fun i => (WithLp.toLp 2 ![x i, y i, h + g * y i] : ℝ³)),
      det3 (q - p) (r - p) (WithLp.toLp 2 ![0, 0, 1]) ≠ 0)
    (hint : ∀ n : ℝ³, n ≠ 0 → n 2 = 0 → ∀ M : ℝ,
      (∀ i : ι, n 0 * x i + n 1 * y i ≤ M) → n 0 * x₀ + n 1 * y₀ < M) :
    IsLocallyRupert V := by
  classical
  have : Nonempty ι := ⟨iL⟩
  obtain ⟨a, b, hab⟩ := exists_bracketed_target_x x y iL iR hx_lt hmin hmax hy_ne
  let X : ι → ℝ := fun i => x i + (a * y i + b)
  obtain ⟨m, c, t, ht0, ht1, htgt⟩ := exists_target_line_from_interior X
    (xL := x iL) (yL := y iL) (xR := x iR) (yR := y iR) (x₀ := x₀) (y₀ := y₀)
    (fun i => (hab i).1) (fun i => (hab i).2) hx₀L hx₀R
  let e3 : ℝ³ := WithLp.toLp 2 ![0, 0, 1]
  let ω := secOmega g a m
  let τ := secTau g h a b m c
  refine (hasInwardMotion_of_subset_normals (d := e3) (ω := ω) (τ := τ)
    hsub hnondeg hsh ?_).isLocallyRupert
  intro p hp n hn0 hnd hmaxp
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  have hn2 : n 2 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hnd
    simpa [e3, star_trivial] using hnd
  have hle : ∀ j : ι, n 0 * x j + n 1 * y j ≤ n 0 * x i + n 1 * y i := by
    intro j
    have hj := hmaxp (WithLp.toLp 2 ![x j, y j, h + g * y j])
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hj
    simp [star_trivial, hn2] at hj; linarith
  have hstrict : n 0 * x₀ + n 1 * y₀ < n 0 * x i + n 1 * y i :=
    hint n hn0 hn2 _ hle
  obtain ⟨α, β, hα, hβ, hsum, hXi, hYi⟩ := htgt i
  have hcomb : n 0 * X i + n 1 * (m * X i + c) < n 0 * x i + n 1 * y i := by
    have hL := hle iL
    have hR := hle iR
    have heq : n 0 * X i + n 1 * (m * X i + c) =
        α * (n 0 * x iL + n 1 * y iL) + β * (n 0 * x iR + n 1 * y iR) +
        t * (n 0 * x₀ + n 1 * y₀) := by
      rw [← hYi, ← hXi]; ring
    rw [heq]
    have hM1 := mul_le_mul_of_nonneg_left hL hα
    have hM2 := mul_le_mul_of_nonneg_left hR hβ
    have hM3 := mul_lt_mul_of_pos_left hstrict ht0
    have htot : (α + β + t) * (n 0 * x i + n 1 * y i) = n 0 * x i + n 1 * y i := by
      rw [hsum, one_mul]
    linarith
  exact section_outer_normal_neg (g := g) (h := h) (a := a) (b := b) (m := m) (c := c)
    (x := x i) (y := y i) hg hn2 hcomb

end MinimalityExtra.TransverseSectionComplete
