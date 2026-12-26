module

public import Minimality.PlateRule
public import Minimality.UnimodalCert
public import Minimality.Cases
public import Minimality.Planar
public import Minimality.GenericCorner
public import Minimality.Type24SAT.K24.ParLeaves

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.CSLCorner Minimality.T24.SAT

/-! # Type 24, stratum S2: edge 03 orthogonal to the plane 2456, edge 01 orthogonal to 26

Coordinates: 0 = (0,0,h0), 1 = (g,0,k), 2 = (w,m,0), 3 = (0,0,-h3), 4 = (0,-p,0), 5 = (0,q,0), 6 = (w,-r,0).
* `g ≤ w`: an inward motion at a view close to the edge 03 (`level`).
* `w < g`: ordinary view `(0,1,c)`, second level along `±X`; rim 01234 or 0125. -/
namespace Minimality.S2
variable {x : Fin 7 → ℝ³}

/-- The coordinates of S2 in an orthonormal frame `X, Y, Z` with origin `(a, b, d)`. -/
structure Crd (x : Fin 7 → ℝ³) (X Y Z : ℝ³) (a b d h0 h3 p q w m r g k : ℝ) : Prop where
  XX : ⟪X, X⟫ = 1
  YY : ⟪Y, Y⟫ = 1
  ZZ : ⟪Z, Z⟫ = 1
  XY : ⟪X, Y⟫ = 0
  XZ : ⟪X, Z⟫ = 0
  YZ : ⟪Y, Z⟫ = 0
  cX : ∀ i, ⟪X, x i⟫ = a + (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) i
  cY : ∀ i, ⟪Y, x i⟫ = b + (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) i
  cZ : ∀ i, ⟪Z, x i⟫ = d + (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) i
  ex : ∀ v : ℝ³, v = ⟪X, v⟫ • X + ⟪Y, v⟫ • Y + ⟪Z, v⟫ • Z

variable {X Y Z : ℝ³} {a b d h0 h3 p q w m r g k : ℝ}

/-- `⟪N, x i - x j⟫` in coordinates. -/
theorem Crd.inner (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (N : ℝ³) (i j : Fin 7) :
    ⟪N, x i - x j⟫ = ⟪N, X⟫ * ((![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) i - (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) j) +
      ⟪N, Y⟫ * ((![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) i - (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) j) +
      ⟪N, Z⟫ * ((![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) i - (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) j) := by
  have h := congrArg (fun z => ⟪N, z⟫) (H.ex (x i - x j))
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right (𝕜 := ℝ), H.cX, H.cY, H.cZ] at h
  rw [inner_sub_right]; linear_combination h

/-- The signs that the facets force. -/
structure PosS2 (h0 h3 p q w m r g k : ℝ) : Prop where
  h0 : 0 < h0
  h3 : 0 < h3
  p : 0 < p
  q : 0 < q
  w : 0 < w
  g : 0 < g
  m : 0 < m
  r : 0 < r

/-! ### `g ≤ w`

Let `0 ≤ k`. Look along `(ε, η, 1)` with `0 < ε ≪ η ≪ 1`, close to the direction of the edge 03. The shadow is the
trapezoid 4625 with one more corner: the vertex 0 projects just outside the edge 45. A turn about the first axis contracts the
trapezoid in the direction of the parallel sides 45 and 26, and pushes the vertex 0 along the side 45. Because the corner 0
stands out by the order `ε`, a sideways shift of the order `ε` moves all five corners strictly inwards.
The case `k ≤ 0` follows by the half-turn about the first axis. -/

/-- The vertices of S2 in the standard frame. -/
def pt (h0 h3 p q w m r g k : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[0, 0, h0], !₂[g, 0, k], !₂[w, m, 0], !₂[0, 0, -h3], !₂[0, -p, 0], !₂[0, q, 0], !₂[w, -r, 0]]

/-- A triple product with the view `(ε, η, 1)` is a determinant on the screen. -/
theorem det3_view (a1 a2 a3 b1 b2 b3 ε η : ℝ) :
    det3 !₂[a1, a2, a3] !₂[b1, b2, b3] !₂[ε, η, 1] =
      (a1 - ε * a3) * (b2 - η * b3) - (a2 - η * a3) * (b1 - ε * b3) := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem vec_sub (a1 a2 a3 b1 b2 b3 : ℝ) :
    (!₂[a1, a2, a3] : ℝ³) - !₂[b1, b2, b3] = !₂[a1 - b1, a2 - b2, a3 - b3] := by
  ext i; fin_cases i <;> simp

/-- The velocity of a point under the motion used here. -/
theorem vel (ε a t x y z : ℝ) :
    cross !₂[1, ε * a, -ε] !₂[x, y, z] + !₂[-(ε * t), 0, 0] =
      !₂[ε * a * z + ε * y - ε * t, -ε * x - z, y - ε * a * x] := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- The certificates of the five corners and of the hidden vertex 3. The vertex 1 is not used. -/
theorem certs {V : Finset ℝ³} (P : PosS2 h0 h3 p q w m r g k)
    (hV : ∀ i, i ≠ 1 → pt h0 h3 p q w m r g k i ∈ V) {ε η a t : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (y1 : 2 * (η * h0) < p) (y2 : η * h0 < q) (ht : 2 * t = η * h0) (ha : 0 < p * (a * h0 - t) - 2 * h0 ^ 2)
    (e1 : 0 < w * η * p + ε * t * (p - r)) (e2 : 0 < w * η * q + ε * t * (q - m))
    (e3 : 0 < w * (η * r + ε * (η * a - 1) * w) - (p - r) * (ε ^ 2 * a * w - ε * t))
    (e4 : 0 < w * (η * m - ε * (η * a - 1) * w) - (q - m) * (ε ^ 2 * a * w - ε * t))
    (e5 : 0 < t - ε * a * w) (e6 : 0 < w * (p - η * h0) + ε * h0 * (p - r))
    (e7 : 0 < w * (q + η * h0) - ε * h0 * (m - q)) (e8 : 0 < w * (η * h3 + p) - (p - r) * ε * h3)
    (e9 : 0 < w * (q - η * h3) - (q + r) * ε * h3) (i : Fin 7) (hi : i ≠ 1) :
    TiltCert V !₂[ε, η, 1] !₂[1, ε * a, -ε] !₂[-(ε * t), 0, 0] (pt h0 h3 p q w m r g k i) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := P
  have m0 : (!₂[0, 0, h0] : ℝ³) ∈ V := hV 0 (by decide)
  have m2 : (!₂[w, m, 0] : ℝ³) ∈ V := hV 2 (by decide)
  have m4 : (!₂[0, -p, 0] : ℝ³) ∈ V := hV 4 (by decide)
  have m5 : (!₂[0, q, 0] : ℝ³) ∈ V := hV 5 (by decide)
  have m6 : (!₂[w, -r, 0] : ℝ³) ∈ V := hV 6 (by decide)
  have hη0 : 0 < η * h0 := mul_pos hη p0
  have t0 : 0 < t := by linarith
  have hs : 0 < a * h0 - t := by
    have : 0 < p * (a * h0 - t) := by nlinarith [sq_nonneg h0]
    exact pos_of_mul_pos_right this pp.le
  have ε0 : 0 < ε * h0 := mul_pos hε p0
  fin_cases i
  · -- vertex 0, between 5 and 4
    refine Or.inl ⟨_, m5, _, m4, ?_, ?_, ?_⟩ <;> simp only [pt, Matrix.cons_val_zero, Fin.zero_eta, vel, vec_sub, det3_view]
    · have := mul_pos ε0 (add_pos pp pq); linarith
    · have h1 : 0 < (p - 2 * (η * h0)) * (a * h0 - t) := mul_pos (by linarith) hs
      have := mul_pos hε (show 0 < (p - η * h0) * (a * h0 - t) - h0 ^ 2 by linarith)
      linarith
    · have h1 : 0 < (q + η * h0) * (a * h0 - t) := mul_pos (by linarith) hs
      have := mul_pos hε (show 0 < (q + η * h0) * (a * h0 - t) + h0 ^ 2 by positivity)
      linarith
  · exact absurd rfl hi
  · -- vertex 2, between 6 and 5
    refine Or.inl ⟨_, m6, _, m5, ?_, ?_, ?_⟩ <;> simp [pt, vel, vec_sub, det3_view]
    · have := mul_pos pw (add_pos pm pr); linarith
    · linarith
    · have := mul_pos (mul_pos hε (add_pos pm pr)) e5; linarith
  · -- vertex 3, inside 4 6 5
    refine Or.inr ⟨_, m4, _, m6, _, m5, ?_, ?_, ?_, ?_⟩ <;> simp [pt, vec_sub, det3_view]
    · have := mul_pos pw (add_pos pp pq); linarith
    · linarith
    · linarith
    · have := mul_pos (mul_pos hε p3) (add_pos pp pq); linarith
  · -- vertex 4, between 0 and 6
    refine Or.inl ⟨_, m0, _, m6, ?_, ?_, ?_⟩ <;> simp [pt, vel, vec_sub, det3_view]
    · linarith
    · linarith
    · have := mul_pos hε (show 0 < h0 * (η * p) - t * (p - η * h0) by
        have := mul_pos t0 (show 0 < p + η * h0 by linarith)
        have e : h0 * (η * p) = 2 * t * p := by rw [ht]; ring
        linarith)
      linarith
  · -- vertex 5, between 2 and 0
    refine Or.inl ⟨_, m2, _, m0, ?_, ?_, ?_⟩ <;> simp [pt, vel, vec_sub, det3_view]
    · linarith
    · have := mul_pos hε (show 0 < h0 * (η * q) - t * (q + η * h0) by
        have := mul_pos t0 (show 0 < q - η * h0 by linarith)
        have e : h0 * (η * q) = 2 * t * q := by rw [ht]; ring
        linarith)
      linarith
    · linarith
  · -- vertex 6, between 4 and 2
    refine Or.inl ⟨_, m4, _, m2, ?_, ?_, ?_⟩ <;> simp [pt, vel, vec_sub, det3_view]
    · have := mul_pos pw (add_pos pm pr); linarith
    · have := mul_pos (mul_pos hε (add_pos pm pr)) e5; linarith
    · linarith

/-- A continuous function that is positive at 0 is positive at all small positive numbers. -/
theorem ev_pos {f : ℝ → ℝ} (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < f ε :=
  (hf.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

theorem ev_self : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin

/-- The vertex 1 is hidden if `0 < k`: it lies inside the triangle 425 or inside 462. -/
theorem cert1 {V : Finset ℝ³} (P : PosS2 h0 h3 p q w m r g k)
    (hV : ∀ i, i ≠ 1 → pt h0 h3 p q w m r g k i ∈ V) (hg : g ≤ w) (hk : 0 < k) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω τ : ℝ³, TiltCert V !₂[ε, η, 1] ω τ (pt h0 h3 p q w m r g k 1) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := P
  have m2 : (!₂[w, m, 0] : ℝ³) ∈ V := hV 2 (by decide)
  have m4 : (!₂[0, -p, 0] : ℝ³) ∈ V := hV 4 (by decide)
  have m5 : (!₂[0, q, 0] : ℝ³) ∈ V := hV 5 (by decide)
  have m6 : (!₂[w, -r, 0] : ℝ³) ∈ V := hV 6 (by decide)
  have hgw : 0 ≤ w - g := by linarith
  rcases lt_or_ge (g * (m + p)) (w * p) with h | h
  · filter_upwards [self_mem_nhdsWithin, ev_pos (f := fun η => w * p - g * (m + p) - w * η * k) (by fun_prop) (by simpa using h)]
      with η (hη : 0 < η) h1
    have wk : 0 < w * η * k := by positivity
    filter_upwards [self_mem_nhdsWithin, ev_pos (f := fun ε => g - ε * k) (by fun_prop) (by simpa using pg),
      ev_pos (f := fun ε => q * (w - g) + m * g + w * η * k + (q - m) * (ε * k)) (by fun_prop) (by
        have := mul_nonneg pq.le hgw
        have := mul_pos pm pg
        simp only [zero_mul, mul_zero, add_zero]; linarith)] with ε (hε : 0 < ε) h2 h3 ω τ
    refine Or.inr ⟨_, m4, _, m2, _, m5, ?_, ?_, ?_, ?_⟩ <;> simp [pt, vec_sub, det3_view]
    · have := mul_pos pw (add_pos pp pq); linarith
    · have := mul_pos (add_pos pm pp) (mul_pos hε hk); linarith
    · linarith
    · have := mul_pos (add_pos pp pq) h2; linarith
  · filter_upwards [self_mem_nhdsWithin, ev_pos (f := fun η => p * (w - g) + r * g - w * η * k) (by fun_prop) (by
        have := mul_nonneg pp.le hgw
        have := mul_pos pr pg
        simp only [mul_zero, zero_mul, sub_zero]; linarith)] with η (hη : 0 < η) h1
    filter_upwards [self_mem_nhdsWithin, ev_pos (f := fun ε => η * w - ε * (p + m)) (by fun_prop) (by
        have := mul_pos hη pw
        simpa using this),
      ev_pos (f := fun ε => p * (w - g) + r * g - w * η * k + (p - r) * (ε * k)) (by fun_prop) (by simpa using h1)]
      with ε (hε : 0 < ε) h2 h3 ω τ
    refine Or.inr ⟨_, m4, _, m6, _, m2, ?_, ?_, ?_, ?_⟩ <;> simp [pt, vec_sub, det3_view]
    · have := mul_pos pw (add_pos pm pr); linarith
    · linarith
    · have := mul_pos (add_pos pm pr) (show 0 < w - g + ε * k by positivity); linarith
    · have := mul_pos hk h2; linarith

/-- Suitable `ε`, `η`, `a`, `t` for `certs` exist, also with one more condition on `η` and `ε`. -/
theorem exists_certs {V : Finset ℝ³} (P : PosS2 h0 h3 p q w m r g k)
    (hV : ∀ i, i ≠ 1 → pt h0 h3 p q w m r g k i ∈ V) {C : ℝ → ℝ → Prop}
    (hC : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), C η ε) :
    ∃ ε η a t : ℝ, C η ε ∧ ∀ i, i ≠ 1 →
      TiltCert V !₂[ε, η, 1] !₂[1, ε * a, -ε] !₂[-(ε * t), 0, 0] (pt h0 h3 p q w m r g k i) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := id P
  obtain ⟨η, hη, hCη, y1, y2, y3⟩ := (ev_self.and (hC.and
    ((ev_pos (f := fun η => p - 2 * (η * h0)) (by fun_prop) (by simpa using pp)).and
    ((ev_pos (f := fun η => q - η * h0) (by fun_prop) (by simpa using pq)).and
      (ev_pos (f := fun η => q - η * h3) (by fun_prop) (by simpa using pq)))))).exists
  obtain ⟨t, ht⟩ : ∃ t, t = η * h0 / 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = η / 2 + 5 * h0 / p := ⟨_, rfl⟩
  have hη0 : 0 < η * h0 := mul_pos hη p0
  have t0 : 0 < t := by linarith
  have sq : p * (a * h0 - t) = 5 * h0 ^ 2 := by rw [ha, ht]; field_simp; ring
  obtain ⟨ε, hε, hc, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := (ev_self.and (hCη.and
    ((ev_pos (f := fun ε => w * η * p + ε * t * (p - r)) (by fun_prop) (by simp; positivity)).and
    ((ev_pos (f := fun ε => w * η * q + ε * t * (q - m)) (by fun_prop) (by simp; positivity)).and
    ((ev_pos (f := fun ε => w * (η * r + ε * (η * a - 1) * w) - (p - r) * (ε ^ 2 * a * w - ε * t)) (by fun_prop)
      (by simp; positivity)).and
    ((ev_pos (f := fun ε => w * (η * m - ε * (η * a - 1) * w) - (q - m) * (ε ^ 2 * a * w - ε * t)) (by fun_prop)
      (by simp; positivity)).and
    ((ev_pos (f := fun ε => t - ε * a * w) (by fun_prop) (by simpa using t0)).and
    ((ev_pos (f := fun ε => w * (p - η * h0) + ε * h0 * (p - r)) (by fun_prop)
      (by simpa using mul_pos pw (show 0 < p - η * h0 by linarith))).and
    ((ev_pos (f := fun ε => w * (q + η * h0) - ε * h0 * (m - q)) (by fun_prop) (by simp; positivity)).and
    ((ev_pos (f := fun ε => w * (η * h3 + p) - (p - r) * ε * h3) (by fun_prop) (by simp; positivity)).and
      (ev_pos (f := fun ε => w * (q - η * h3) - (q + r) * ε * h3) (by fun_prop)
        (by simpa using mul_pos pw y3)))))))))))).exists
  exact ⟨ε, η, a, t, hc, certs P hV hε hη (by linarith) (by linarith) (by linarith)
    (by rw [sq]; have := pow_pos p0 2; linarith) e1 e2 e3 e4 e5 e6 e7 e8 e9⟩

theorem view_ne (ε η : ℝ) : (!₂[ε, η, 1] : ℝ³) ≠ 0 := fun h => by
  simpa using congrArg (fun v : ℝ³ => v 2) h

/-- The standard solid, `0 < k`. -/
theorem pt_pos (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w) (hk : 0 < k) :
    HasInwardMotion (univ.image (pt h0 h3 p q w m r g k)) := by
  have hV : ∀ i, i ≠ 1 → pt h0 h3 p q w m r g k i ∈ univ.image (pt h0 h3 p q w m r g k) := fun i _ =>
    mem_image_of_mem _ (mem_univ i)
  obtain ⟨ε, η, a, t, h1, h⟩ := exists_certs P hV (cert1 P hV hg hk)
  refine hasInwardMotion_of_tiltCert _ _ (view_ne ε η) !₂[1, ε * a, -ε] !₂[-(ε * t), 0, 0] fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  by_cases hi : i = 1
  · rw [hi]; exact h1 _ _
  · exact h i hi

/-- The standard solid, `k = 0`: the vertex 1 lies in the trapezoid 4625. -/
theorem pt_zero (P : PosS2 h0 h3 p q w m r g 0) (hg : g ≤ w) :
    HasInwardMotion (univ.image (pt h0 h3 p q w m r g 0)) := by
  set f := pt h0 h3 p q w m r g 0 with hf
  have hV : ∀ i, i ≠ 1 → f i ∈ (univ.erase 1).image f := fun i hi =>
    mem_image_of_mem _ (mem_erase.2 ⟨hi, mem_univ i⟩)
  obtain ⟨ε, η, a, t, -, h⟩ := exists_certs P hV (C := fun _ _ => True) (by simp)
  have hW : HasInwardMotion ((univ.erase 1).image f) := by
    refine hasInwardMotion_of_tiltCert _ _ (view_ne ε η) !₂[1, ε * a, -ε] !₂[-(ε * t), 0, 0] fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact h i (mem_erase.1 hi).1
  refine (hasInwardMotion_congr_hull ?_).1 hW
  refine Set.Subset.antisymm (convexHull_mono (by exact_mod_cast image_subset_image (erase_subset _ _))) ?_
  refine convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  have S : ∀ i, i ≠ 1 → f i ∈ convexHull ℝ (((univ.erase 1).image f : Finset ℝ³) : Set ℝ³) := fun i hi =>
    subset_convexHull ℝ _ (mem_coe.2 (hV i hi))
  by_cases hi : i = 1
  swap
  · exact S i hi
  subst hi
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := P
  have K := convex_convexHull ℝ (((univ.erase 1).image f : Finset ℝ³) : Set ℝ³)
  have hpq := add_pos pp pq
  have hmr := add_pos pm pr
  have hA := K (S 4 (by decide)) (S 5 (by decide)) (div_pos pq hpq).le (div_pos pp hpq).le (by field_simp; ring)
  have hB := K (S 6 (by decide)) (S 2 (by decide)) (div_pos pm hmr).le (div_pos pr hmr).le (by field_simp)
  have hC := K hA hB (show 0 ≤ 1 - g / w by rw [sub_nonneg, div_le_one pw]; exact hg) (div_pos pg pw).le (by ring)
  convert hC using 1
  ext j; fin_cases j <;> simp [hf, pt] <;> field_simp <;> ring

/-- The half-turn about the first axis. -/
theorem turn_mem : (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ) ∈ SO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.det_fin_three]

theorem image_comp (f : Fin 7 → ℝ³) (s : Equiv.Perm (Fin 7)) : univ.image (f ∘ s) = univ.image f := by
  rw [← image_image, image_univ_equiv]

/-- The standard solid. -/
theorem pt_hasInwardMotion (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w) :
    HasInwardMotion (univ.image (pt h0 h3 p q w m r g k)) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · refine hasInwardMotion_of_hasInwardMotion_image_rotation _ turn_mem _ ?_
    have P' : PosS2 h3 h0 q p w r m g (-k) := ⟨P.h3, P.h0, P.q, P.p, P.w, P.g, P.r, P.m⟩
    have e : (univ.image (pt h0 h3 p q w m r g k)).image
        (!![1, 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin =
        univ.image (pt h3 h0 q p w r m g (-k)) := by
      rw [image_image, ← image_comp _ (Equiv.swap 0 3 * Equiv.swap 4 5 * Equiv.swap 2 6)]
      congr 1
      funext i
      fin_cases i <;> ext j <;> fin_cases j <;>
        simp [pt, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Equiv.swap_apply_def]
    rw [e]
    exact pt_pos P' hg (by linarith)
  · exact pt_zero P hg
  · exact pt_pos P hg hk

/-- A solid that a rotation and a shift take to a standard one. -/
theorem of_frame {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) (c : ℝ³) (s : Equiv.Perm (Fin 7))
    (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w)
    (h : ∀ i, c + R.toEuclideanLin (x i) = pt h0 h3 p q w m r g k (s i)) : HasInwardMotion (univ.image x) := by
  refine hasInwardMotion_of_hasInwardMotion_image_rotation R hR _ (hasInwardMotion_of_hasInwardMotion_image_add c _ ?_)
  rw [image_image, image_image, show ((c + ·) ∘ R.toEuclideanLin) ∘ x = pt h0 h3 p q w m r g k ∘ s from funext h, image_comp]
  exact pt_hasInwardMotion P hg

/-- **Stratum S2, `g ≤ w`**: the solid has an inward motion. -/
theorem level (H : Crd x X Y Z a b d h0 h3 p q w m r g k)
    (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w) : HasInwardMotion (univ.image x) := by
  have hx : ⟪X, cross X Y⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hy : ⟪Y, cross X Y⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hL : ⟪cross X Y, cross X Y⟫ = ⟪X, X⟫ * ⟪Y, Y⟫ - ⟪X, Y⟫ ^ 2 := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp; ring
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪Z, cross X Y⟫ := ⟨_, rfl⟩
  have hc : cross X Y = D • Z := by
    have := H.ex (cross X Y)
    rwa [hx, hy, ← hD, zero_smul, zero_smul, zero_add, zero_add] at this
  have D2 : D * D = 1 := by
    rw [H.XX, H.YY, H.XY, hc, real_inner_smul_left, real_inner_smul_right, H.ZZ] at hL
    linarith
  have hR := frameMat_mem_SO3 X Y H.XX H.YY H.XY
  have co : ∀ v, (frameMat X Y).toEuclideanLin v = !₂[⟪X, v⟫, ⟪Y, v⟫, D * ⟪Z, v⟫] := by
    intro v
    have h3 : D * ⟪Z, v⟫ = ⟪cross X Y, v⟫ := by rw [hc, real_inner_smul_left]
    rw [h3]
    ext i
    fin_cases i <;>
      simp [frameMat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, PiLp.inner_apply] <;> ring
  rcases mul_self_eq_one_iff.1 D2 with hD1 | hD1
  · refine of_frame hR !₂[-a, -b, -d] (Equiv.refl _) P hg fun i => ?_
    rw [co, hD1, H.cX, H.cY, H.cZ]
    fin_cases i <;> ext j <;> fin_cases j <;> simp [pt]
  · have P' : PosS2 h3 h0 p q w m r g (-k) := ⟨P.h3, P.h0, P.p, P.q, P.w, P.g, P.m, P.r⟩
    refine of_frame hR !₂[-a, -b, d] (Equiv.swap 0 3) P' hg fun i => ?_
    rw [co, hD1, H.cX, H.cY, H.cZ]
    fin_cases i <;> ext j <;> fin_cases j <;> simp [pt, Equiv.swap_apply_def]

/-- A view with strict facings, except for facets that are edge-on and strict at the second level, lies in the closure
of an open cell. -/
theorem exists_cellAt {n m' : ℕ} {S : Fin m' → Finset (Fin n)} {x : Fin n → ℝ³} (F : S0xFac m' S x)
    (U Dn : Finset (Fin m')) (u v : ℝ³)
    (hU : ∀ t ∈ U, 0 < ⟪F.N t, u⟫ ∨ ⟪F.N t, u⟫ = 0 ∧ 0 < ⟪F.N t, v⟫)
    (hD : ∀ t ∈ Dn, ⟪F.N t, u⟫ < 0 ∨ ⟪F.N t, u⟫ = 0 ∧ ⟪F.N t, v⟫ < 0) : ∃ a, CellAt F U Dn a := by
  have key : ∀ A B : ℝ, (0 < A ∨ A = 0 ∧ 0 < B) → ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < A + e * B := by
    intro A B h
    rcases h with h | ⟨rfl, h⟩
    · have : Filter.Tendsto (fun e : ℝ => A + e * B) (nhds 0) (nhds (A + 0 * B)) :=
        (by fun_prop : Continuous fun e : ℝ => A + e * B).tendsto 0
      exact (this.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e he
      rw [zero_add]; exact mul_pos he h
  have h1 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t ∈ U, 0 < ⟪F.N t, u⟫ + e * ⟪F.N t, v⟫ :=
    (Finset.eventually_all U).2 fun t ht => key _ _ (hU t ht)
  have h2 : ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ t ∈ Dn, 0 < -⟪F.N t, u⟫ + e * -⟪F.N t, v⟫ :=
    (Finset.eventually_all Dn).2 fun t ht => key _ _ (by
      rcases hD t ht with h | ⟨h, h'⟩
      · left; linarith
      · right; exact ⟨by rw [h, neg_zero], by linarith⟩)
  obtain ⟨e, e1, e2⟩ := (h1.and h2).exists
  refine ⟨u + e • v, fun t ht => ?_, fun t ht => ?_⟩
  · rw [inner_add_right, real_inner_smul_right]; exact e1 t ht
  · rw [inner_add_right, real_inner_smul_right]; linarith [e2 t ht]

/-- Rim `0 1 2 5`. -/
def c0125' : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem cyc0125' : S0xCycUD s0x_S24 c0125' {0, 2} {1, 3, 5, 6} := by decide

/-- Expansion in an orthogonal basis. -/
theorem orth_expand {e f g : ℝ³} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) (hef : ⟪e, f⟫ = 0) (heg : ⟪e, g⟫ = 0)
    (hfg : ⟪f, g⟫ = 0) (y : ℝ³) :
    y = (⟪y, e⟫ / ⟪e, e⟫) • e + (⟪y, f⟫ / ⟪f, f⟫) • f + (⟪y, g⟫ / ⟪g, g⟫) • g := by
  have ee := (real_inner_self_pos.2 he).ne'
  have ff := (real_inner_self_pos.2 hf).ne'
  have gg := (real_inner_self_pos.2 hg).ne'
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
  have hge : ⟪g, e⟫ = 0 := by rw [real_inner_comm]; exact heg
  have hgf : ⟪g, f⟫ = 0 := by rw [real_inner_comm]; exact hfg
  set w := y - ((⟪y, e⟫ / ⟪e, e⟫) • e + (⟪y, f⟫ / ⟪f, f⟫) • f + (⟪y, g⟫ / ⟪g, g⟫) • g) with hw
  have h1 : ⟪w, e⟫ = 0 := by
    rw [hw]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hfe, hge]; field_simp; ring
  have h2 : ⟪w, f⟫ = 0 := by
    rw [hw]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hef, hgf]; field_simp; ring
  have h3 : ⟪w, g⟫ = 0 := by
    rw [hw]; simp only [inner_sub_left, inner_add_left, real_inner_smul_left, heg, hfg]; field_simp; ring
  have := par_id (cross_ne_zero_of_orth hf hg hfg) hef heg h2 h3 w
  rw [h1, zero_mul] at this
  have hww : ⟪w, w⟫ = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h ee
    · exact h
  have : w = 0 := inner_self_eq_zero.1 hww
  exact sub_eq_zero.1 this

/-- Five depths `z 0 > z 1 > z 2` with the other two below `z 2`. -/
theorem robUni5 {z : ZMod 5 → ℝ} (h1 : z 1 < z 0) (h2 : z 2 < z 1) (h3 : z 3 < z 2) (h4 : z 4 < z 2) : RobUni z := by
  intro B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
  have : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨ (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by
    omega
  rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · fin_cases B
    · change z 1 ≤ z 2 at e2; linarith
    · change z 2 ≤ z 3 at e2; linarith
    · change z 0 ≤ z 2 at e3; linarith
    · change z 1 ≤ z 3 at e3; linarith
    · change z 0 ≤ z 4 at e1; linarith
  · fin_cases B
    · change z 1 ≤ z 2 at e2; linarith
    · change z 2 ≤ z 3 at e2; linarith
    · change z 1 ≤ z 2 at e3; linarith
    · change z 2 ≤ z 3 at e3; linarith
    · change z 0 ≤ z 4 at e1; linarith
  · fin_cases B
    · change z 1 ≤ z 3 at e2; linarith
    · change z 2 ≤ z 4 at e2; linarith
    · change z 1 ≤ z 2 at e3; linarith
    · change z 2 ≤ z 3 at e3; linarith
    · change z 0 ≤ z 4 at e1; linarith
  · fin_cases B
    · change z 2 ≤ z 3 at e2; linarith
    · change z 0 ≤ z 1 at e3; linarith
    · change z 1 ≤ z 2 at e3; linarith
    · change z 0 ≤ z 3 at e1; linarith
    · change z 1 ≤ z 4 at e1; linarith

/-- Four depths `z 0 > z 1 > z 2`; the fourth is free. -/
theorem robUni4' {z : ZMod 4 → ℝ} (h1 : z 1 < z 0) (h2 : z 2 < z 1) : RobUni z := by
  intro B b c d hb hbc hcd hd ⟨e1, e2, e3, e4⟩
  obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ c = 2 ∧ d = 3 := by omega
  fin_cases B
  · change z 1 ≤ z 0 at e1; change z 1 ≤ z 2 at e2; linarith
  · change z 2 ≤ z 1 at e1; change z 0 ≤ z 1 at e3; linarith
  · change z 1 ≤ z 2 at e3; linarith
  · change z 0 ≤ z 3 at e1; change z 0 ≤ z 1 at e2; linarith

/-! What each facet says in coordinates; `T = (g - w) h0 + w k`. -/
theorem facet0 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < ⟪F.N 0, Z⟫ ∧ 0 < ⟪F.N 0, Y⟫ ∧ ⟪F.N 0, Y⟫ * (m * g) = ⟪F.N 0, Z⟫ * ((g - w) * h0 + w * k) := by
  have e01 : ⟪F.N 0, X⟫ * (g - 0) + ⟪F.N 0, Y⟫ * (0 - 0) + ⟪F.N 0, Z⟫ * (k - h0) = 0 :=
    (H.inner (F.N 0) 1 0).symm.trans (fac_zero F (t := 0) (i := 1) (j := 0) (by decide) (by decide))
  have e02 : ⟪F.N 0, X⟫ * (w - 0) + ⟪F.N 0, Y⟫ * (m - 0) + ⟪F.N 0, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 0) 2 0).symm.trans (fac_zero F (t := 0) (i := 2) (j := 0) (by decide) (by decide))
  have e03 : ⟪F.N 0, X⟫ * (0 - 0) + ⟪F.N 0, Y⟫ * (0 - 0) + ⟪F.N 0, Z⟫ * (-h3 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 0) 3 0).symm (fac_neg F (t := 0) (i := 3) (j := 0) (by decide) (by decide))
  have e06 : ⟪F.N 0, X⟫ * (w - 0) + ⟪F.N 0, Y⟫ * (-r - 0) + ⟪F.N 0, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 0) 6 0).symm (fac_neg F (t := 0) (i := 6) (j := 0) (by decide) (by decide))
  generalize ⟪F.N 0, X⟫ = A0 at *
  generalize ⟪F.N 0, Y⟫ = B0 at *
  generalize ⟪F.N 0, Z⟫ = C0 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < C0 * (h0 + h3)) h03.le,
    pos_of_mul_pos_left (by linarith : 0 < B0 * (m + r)) hmr.le, by linear_combination g * e02 - w * e01⟩

theorem facet1 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < ⟪F.N 1, Z⟫ ∧ 0 < -⟪F.N 1, Y⟫ ∧ -⟪F.N 1, Y⟫ * (r * g) = ⟪F.N 1, Z⟫ * ((g - w) * h0 + w * k) ∧
      -⟪F.N 1, Y⟫ * p < ⟪F.N 1, Z⟫ * h0 := by
  have e11 : ⟪F.N 1, X⟫ * (g - 0) + ⟪F.N 1, Y⟫ * (0 - 0) + ⟪F.N 1, Z⟫ * (k - h0) = 0 :=
    (H.inner (F.N 1) 1 0).symm.trans (fac_zero F (t := 1) (i := 1) (j := 0) (by decide) (by decide))
  have e16 : ⟪F.N 1, X⟫ * (w - 0) + ⟪F.N 1, Y⟫ * (-r - 0) + ⟪F.N 1, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 1) 6 0).symm.trans (fac_zero F (t := 1) (i := 6) (j := 0) (by decide) (by decide))
  have e13 : ⟪F.N 1, X⟫ * (0 - 0) + ⟪F.N 1, Y⟫ * (0 - 0) + ⟪F.N 1, Z⟫ * (-h3 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 1) 3 0).symm (fac_neg F (t := 1) (i := 3) (j := 0) (by decide) (by decide))
  have e12 : ⟪F.N 1, X⟫ * (w - 0) + ⟪F.N 1, Y⟫ * (m - 0) + ⟪F.N 1, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 1) 2 0).symm (fac_neg F (t := 1) (i := 2) (j := 0) (by decide) (by decide))
  have e14 : ⟪F.N 1, X⟫ * (0 - 0) + ⟪F.N 1, Y⟫ * (-p - 0) + ⟪F.N 1, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 1) 4 0).symm (fac_neg F (t := 1) (i := 4) (j := 0) (by decide) (by decide))
  generalize ⟪F.N 1, X⟫ = A1 at *
  generalize ⟪F.N 1, Y⟫ = B1 at *
  generalize ⟪F.N 1, Z⟫ = C1 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < C1 * (h0 + h3)) h03.le,
    pos_of_mul_pos_left (by linarith : 0 < -B1 * (m + r)) hmr.le, by linear_combination g * e16 - w * e11, by linarith⟩

theorem facet2 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < ⟪F.N 2, Z⟫ ∧ 0 < ⟪F.N 2, Y⟫ ∧ ⟪F.N 2, Y⟫ * q = ⟪F.N 2, Z⟫ * h0 := by
  have e22 : ⟪F.N 2, X⟫ * (w - 0) + ⟪F.N 2, Y⟫ * (m - 0) + ⟪F.N 2, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 2) 2 0).symm.trans (fac_zero F (t := 2) (i := 2) (j := 0) (by decide) (by decide))
  have e25 : ⟪F.N 2, X⟫ * (0 - 0) + ⟪F.N 2, Y⟫ * (q - 0) + ⟪F.N 2, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 2) 5 0).symm.trans (fac_zero F (t := 2) (i := 5) (j := 0) (by decide) (by decide))
  have e23 : ⟪F.N 2, X⟫ * (0 - 0) + ⟪F.N 2, Y⟫ * (0 - 0) + ⟪F.N 2, Z⟫ * (-h3 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 2) 3 0).symm (fac_neg F (t := 2) (i := 3) (j := 0) (by decide) (by decide))
  have e26 : ⟪F.N 2, X⟫ * (w - 0) + ⟪F.N 2, Y⟫ * (-r - 0) + ⟪F.N 2, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 2) 6 0).symm (fac_neg F (t := 2) (i := 6) (j := 0) (by decide) (by decide))
  generalize ⟪F.N 2, X⟫ = A2 at *
  generalize ⟪F.N 2, Y⟫ = B2 at *
  generalize ⟪F.N 2, Z⟫ = C2 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < C2 * (h0 + h3)) h03.le,
    pos_of_mul_pos_left (by linarith : 0 < B2 * (m + r)) hmr.le, by linarith⟩

theorem facet3 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hpq : 0 < q + p) (pw : 0 < w) :
    ⟪F.N 3, X⟫ < 0 ∧ ⟪F.N 3, Y⟫ = 0 ∧ ⟪F.N 3, Z⟫ = 0 := by
  have e33 : ⟪F.N 3, X⟫ * (0 - 0) + ⟪F.N 3, Y⟫ * (0 - 0) + ⟪F.N 3, Z⟫ * (-h3 - h0) = 0 :=
    (H.inner (F.N 3) 3 0).symm.trans (fac_zero F (t := 3) (i := 3) (j := 0) (by decide) (by decide))
  have e35 : ⟪F.N 3, X⟫ * (0 - 0) + ⟪F.N 3, Y⟫ * (q - -p) + ⟪F.N 3, Z⟫ * (0 - 0) = 0 :=
    (H.inner (F.N 3) 5 4).symm.trans (fac_zero F (t := 3) (i := 5) (j := 4) (by decide) (by decide))
  have e32 : ⟪F.N 3, X⟫ * (w - 0) + ⟪F.N 3, Y⟫ * (m - 0) + ⟪F.N 3, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 3) 2 0).symm (fac_neg F (t := 3) (i := 2) (j := 0) (by decide) (by decide))
  have e34 : ⟪F.N 3, X⟫ * (0 - 0) + ⟪F.N 3, Y⟫ * (-p - 0) + ⟪F.N 3, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 3) 4 0).symm.trans (fac_zero F (t := 3) (i := 4) (j := 0) (by decide) (by decide))
  generalize ⟪F.N 3, X⟫ = A3 at *
  generalize ⟪F.N 3, Y⟫ = B3 at *
  generalize ⟪F.N 3, Z⟫ = C3 at *
  have h1 : C3 = 0 := (mul_eq_zero.1 (by linarith : C3 * (h0 + h3) = 0)).resolve_right h03.ne'
  have h2 : B3 = 0 := by
    rw [h1] at e35; exact (mul_eq_zero.1 (by linarith : B3 * (q + p) = 0)).resolve_right hpq.ne'
  rw [h1, h2] at e32
  exact ⟨neg_of_mul_neg_left (by linarith : A3 * w < 0) pw.le, h2, h1⟩

theorem facet4 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < ⟪F.N 4, Z⟫ ∧ 0 < -⟪F.N 4, Y⟫ ∧ -⟪F.N 4, Y⟫ * p = ⟪F.N 4, Z⟫ * h0 := by
  have e44 : ⟪F.N 4, X⟫ * (0 - 0) + ⟪F.N 4, Y⟫ * (-p - 0) + ⟪F.N 4, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 4) 4 0).symm.trans (fac_zero F (t := 4) (i := 4) (j := 0) (by decide) (by decide))
  have e46 : ⟪F.N 4, X⟫ * (w - 0) + ⟪F.N 4, Y⟫ * (-r - 0) + ⟪F.N 4, Z⟫ * (0 - h0) = 0 :=
    (H.inner (F.N 4) 6 0).symm.trans (fac_zero F (t := 4) (i := 6) (j := 0) (by decide) (by decide))
  have e43 : ⟪F.N 4, X⟫ * (0 - 0) + ⟪F.N 4, Y⟫ * (0 - 0) + ⟪F.N 4, Z⟫ * (-h3 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 4) 3 0).symm (fac_neg F (t := 4) (i := 3) (j := 0) (by decide) (by decide))
  have e42 : ⟪F.N 4, X⟫ * (w - 0) + ⟪F.N 4, Y⟫ * (m - 0) + ⟪F.N 4, Z⟫ * (0 - h0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 4) 2 0).symm (fac_neg F (t := 4) (i := 2) (j := 0) (by decide) (by decide))
  generalize ⟪F.N 4, X⟫ = A4 at *
  generalize ⟪F.N 4, Y⟫ = B4 at *
  generalize ⟪F.N 4, Z⟫ = C4 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < C4 * (h0 + h3)) h03.le,
    pos_of_mul_pos_left (by linarith : 0 < -B4 * (m + r)) hmr.le, by linarith⟩

theorem facet5 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (hmr : 0 < m + r) (he : 0 < g - w) (T0 : 0 < ((g - w) * h0 + w * k)) :
    ⟪F.N 5, Z⟫ < 0 ∧ ⟪F.N 5, Y⟫ = 0 := by
  have e51 : ⟪F.N 5, X⟫ * (g - w) + ⟪F.N 5, Y⟫ * (0 - m) + ⟪F.N 5, Z⟫ * (k - 0) = 0 :=
    (H.inner (F.N 5) 1 2).symm.trans (fac_zero F (t := 5) (i := 1) (j := 2) (by decide) (by decide))
  have e56 : ⟪F.N 5, X⟫ * (w - w) + ⟪F.N 5, Y⟫ * (-r - m) + ⟪F.N 5, Z⟫ * (0 - 0) = 0 :=
    (H.inner (F.N 5) 6 2).symm.trans (fac_zero F (t := 5) (i := 6) (j := 2) (by decide) (by decide))
  have e50 : ⟪F.N 5, X⟫ * (0 - w) + ⟪F.N 5, Y⟫ * (0 - m) + ⟪F.N 5, Z⟫ * (h0 - 0) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 5) 0 2).symm (fac_neg F (t := 5) (i := 0) (j := 2) (by decide) (by decide))
  generalize ⟪F.N 5, X⟫ = A5 at *
  generalize ⟪F.N 5, Y⟫ = B5 at *
  generalize ⟪F.N 5, Z⟫ = C5 at *
  have h1 : B5 = 0 := (mul_eq_zero.1 (by linarith : B5 * (m + r) = 0)).resolve_right hmr.ne'
  rw [h1] at e51 e50
  have h2 := mul_lt_mul_of_pos_left e50 he
  exact ⟨neg_of_mul_neg_left (by linear_combination h2 + w * e51 : C5 * ((g - w) * h0 + w * k) < 0) T0.le, h1⟩

theorem facet6 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < -⟪F.N 6, Z⟫ ∧ 0 < ⟪F.N 6, Y⟫ ∧ ⟪F.N 6, Y⟫ * q = -⟪F.N 6, Z⟫ * h3 := by
  have e62 : ⟪F.N 6, X⟫ * (w - 0) + ⟪F.N 6, Y⟫ * (m - 0) + ⟪F.N 6, Z⟫ * (0 - -h3) = 0 :=
    (H.inner (F.N 6) 2 3).symm.trans (fac_zero F (t := 6) (i := 2) (j := 3) (by decide) (by decide))
  have e65 : ⟪F.N 6, X⟫ * (0 - 0) + ⟪F.N 6, Y⟫ * (q - 0) + ⟪F.N 6, Z⟫ * (0 - -h3) = 0 :=
    (H.inner (F.N 6) 5 3).symm.trans (fac_zero F (t := 6) (i := 5) (j := 3) (by decide) (by decide))
  have e60 : ⟪F.N 6, X⟫ * (0 - 0) + ⟪F.N 6, Y⟫ * (0 - 0) + ⟪F.N 6, Z⟫ * (h0 - -h3) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 6) 0 3).symm (fac_neg F (t := 6) (i := 0) (j := 3) (by decide) (by decide))
  have e66 : ⟪F.N 6, X⟫ * (w - 0) + ⟪F.N 6, Y⟫ * (-r - 0) + ⟪F.N 6, Z⟫ * (0 - -h3) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 6) 6 3).symm (fac_neg F (t := 6) (i := 6) (j := 3) (by decide) (by decide))
  generalize ⟪F.N 6, X⟫ = A6 at *
  generalize ⟪F.N 6, Y⟫ = B6 at *
  generalize ⟪F.N 6, Z⟫ = C6 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < -C6 * (h0 + h3)) h03.le,
    pos_of_mul_pos_left (by linarith : 0 < B6 * (m + r)) hmr.le, by linarith⟩

theorem facet7 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) (hmr : 0 < m + r) :
    0 < -⟪F.N 7, Z⟫ ∧ ⟪F.N 7, Y⟫ = 0 := by
  have e76 : ⟪F.N 7, X⟫ * (w - w) + ⟪F.N 7, Y⟫ * (-r - m) + ⟪F.N 7, Z⟫ * (0 - 0) = 0 :=
    (H.inner (F.N 7) 6 2).symm.trans (fac_zero F (t := 7) (i := 6) (j := 2) (by decide) (by decide))
  have e70 : ⟪F.N 7, X⟫ * (0 - 0) + ⟪F.N 7, Y⟫ * (0 - 0) + ⟪F.N 7, Z⟫ * (h0 - -h3) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 7) 0 3).symm (fac_neg F (t := 7) (i := 0) (j := 3) (by decide) (by decide))
  generalize ⟪F.N 7, X⟫ = A7 at *
  generalize ⟪F.N 7, Y⟫ = B7 at *
  generalize ⟪F.N 7, Z⟫ = C7 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < -C7 * (h0 + h3)) h03.le,
    (mul_eq_zero.1 (by linarith : B7 * (m + r) = 0)).resolve_right hmr.ne'⟩

theorem facet8 (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3) :
    0 < -⟪F.N 8, Z⟫ ∧ ⟪F.N 8, Y⟫ * p = ⟪F.N 8, Z⟫ * h3 := by
  have e84 : ⟪F.N 8, X⟫ * (0 - 0) + ⟪F.N 8, Y⟫ * (-p - 0) + ⟪F.N 8, Z⟫ * (0 - -h3) = 0 :=
    (H.inner (F.N 8) 4 3).symm.trans (fac_zero F (t := 8) (i := 4) (j := 3) (by decide) (by decide))
  have e80 : ⟪F.N 8, X⟫ * (0 - 0) + ⟪F.N 8, Y⟫ * (0 - 0) + ⟪F.N 8, Z⟫ * (h0 - -h3) < 0 :=
    lt_of_eq_of_lt (H.inner (F.N 8) 0 3).symm (fac_neg F (t := 8) (i := 0) (j := 3) (by decide) (by decide))
  generalize ⟪F.N 8, X⟫ = A8 at *
  generalize ⟪F.N 8, Y⟫ = B8 at *
  generalize ⟪F.N 8, Z⟫ = C8 at *
  exact ⟨pos_of_mul_pos_left (by linarith : 0 < -C8 * (h0 + h3)) h03.le, by linarith⟩

/-- What the facets say in coordinates: `T = (g - w) h0 + w k`. -/
theorem facets (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x) (h03 : 0 < h0 + h3)
    (hmr : 0 < m + r) (pw : 0 < w) (pg : 0 < g) :
    PosS2 h0 h3 p q w m r g k ∧ 0 < (g - w) * h0 + w * k ∧ p * ((g - w) * h0 + w * k) < r * g * h0 := by
  obtain ⟨C2p, B2p, q1⟩ := facet2 H F h03 hmr
  obtain ⟨C6p, B6p, q2⟩ := facet6 H F h03 hmr
  obtain ⟨C4p, B4p, q3⟩ := facet4 H F h03 hmr
  have hq : 0 < q := by
    by_contra h
    have h := le_of_not_gt h
    have t1 := mul_nonpos_of_nonneg_of_nonpos B2p.le h
    have t2 := mul_nonpos_of_nonneg_of_nonpos B6p.le h
    have t3 : h0 ≤ 0 := by by_contra hh; have := mul_pos C2p (not_le.1 hh); linarith
    have t4 : h3 ≤ 0 := by by_contra hh; have := mul_pos C6p (not_le.1 hh); linarith
    linarith
  have ph0 : 0 < h0 := pos_of_mul_pos_right (q1 ▸ mul_pos B2p hq) C2p.le
  have ph3 : 0 < h3 := pos_of_mul_pos_right (q2 ▸ mul_pos B6p hq) C6p.le
  have pp : 0 < p := pos_of_mul_pos_right (q3.symm ▸ mul_pos C4p ph0) B4p.le
  obtain ⟨C0p, B0p, r0⟩ := facet0 H F h03 hmr
  obtain ⟨C1p, B1p, r1, f⟩ := facet1 H F h03 hmr
  set T := (g - w) * h0 + w * k with hT
  have T0 : 0 < T := by
    by_contra h
    have h := le_of_not_gt h
    have t1 := mul_nonpos_of_nonneg_of_nonpos C0p.le h
    have t2 := mul_nonpos_of_nonneg_of_nonpos C1p.le h
    have t3 : m ≤ 0 := by by_contra hh; have := mul_pos B0p (mul_pos (not_le.1 hh) pg); linarith
    have t4 : r ≤ 0 := by by_contra hh; have := mul_pos B1p (mul_pos (not_le.1 hh) pg); linarith
    linarith
  have pm : 0 < m := pos_of_mul_pos_left (pos_of_mul_pos_right (r0.symm ▸ mul_pos C0p T0) B0p.le) pg.le
  have pr : 0 < r := pos_of_mul_pos_left (pos_of_mul_pos_right (r1.symm ▸ mul_pos C1p T0) B1p.le) pg.le
  refine ⟨⟨ph0, ph3, pp, hq, pw, pg, pm, pr⟩, T0, ?_⟩
  have f2 := mul_lt_mul_of_pos_right f (mul_pos pr pg)
  have f3 : -⟪F.N 1, Y⟫ * (r * g) * p = ⟪F.N 1, Z⟫ * T * p := by rw [r1]
  exact lt_of_mul_lt_mul_left (by linarith : ⟪F.N 1, Z⟫ * (p * T) < ⟪F.N 1, Z⟫ * (r * g * h0)) C1p.le

/-- **Ordinary view.** `w < g`, angle 0-1-2 obtuse, angle 2-1-6 acute. -/
theorem view (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (P : PosS2 h0 h3 p q w m r g k) (F : S0xFac 9 s0x_S24 x)
    (hT : p * ((g - w) * h0 + w * k) < r * g * h0) (hg : w < g)
    (ho : 0 < g * (w - g) + k * (h0 - k)) (hac : m * r < (g - w) ^ 2 + k ^ 2) : HasInwardMotion (univ.image x) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := P
  have he : 0 < g - w := by linarith
  have hk' : 0 < k * (h0 - k) := by nlinarith [mul_pos pg he]
  have hk : 0 < k := by
    by_contra h
    have h := le_of_not_gt h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ h0 - k)
    linarith
  have hhk : 0 < h0 - k := pos_of_mul_pos_right hk' hk.le
  set T := (g - w) * h0 + w * k with hTd
  have T0 : 0 < T := by positivity
  have win : m / k < T / (r * g) := by
    rw [div_lt_div_iff₀ hk (mul_pos pr pg)]
    have h1 := mul_lt_mul_of_pos_left hac pg
    have h2 := mul_pos he ho
    have : T * k = g * ((g - w) ^ 2 + k ^ 2) + (g - w) * (g * (w - g) + k * (h0 - k)) := by rw [hTd]; ring
    linarith
  -- a value of `c` in the window other than `h3 / q`
  obtain ⟨c, c1, c2, c3⟩ : ∃ c, m / k < c ∧ c < T / (r * g) ∧ c ≠ h3 / q := by
    obtain ⟨c, c1, c2⟩ := exists_between win
    by_cases h : c = h3 / q
    · obtain ⟨c', c3, c4⟩ := exists_between c2
      exact ⟨c', c1.trans c3, c4, by rw [← h]; exact c3.ne'⟩
    · exact ⟨c, c1, c2, h⟩
  have c0 : 0 < c := (div_pos pm hk).trans c1
  have d1 : m < c * k := by rwa [div_lt_iff₀ hk] at c1
  have d2 : c * (r * g) < T := by rwa [lt_div_iff₀ (mul_pos pr pg)] at c2
  have d3 : c * p < h0 := by
    have h1 := mul_lt_mul_of_pos_left d2 pp
    have h2 : (r * g) * (c * p) < (r * g) * h0 := by linarith
    exact lt_of_mul_lt_mul_left h2 (mul_pos pr pg).le
  have d4 : c * q ≠ h3 := fun h => c3 (by rw [← h]; field_simp)
  have N : ∀ t, ⟪F.N t, Y + c • Z⟫ = ⟪F.N t, Y⟫ + c * ⟪F.N t, Z⟫ := fun t => by
    rw [inner_add_right, real_inner_smul_right]
  have h03 : 0 < h0 + h3 := by linarith
  have hmr : 0 < m + r := by linarith
  have s0 : 0 < ⟪F.N 0, Y + c • Z⟫ := by
    obtain ⟨h1, h2, -⟩ := facet0 H F h03 hmr
    rw [N]; positivity
  have s1 : ⟪F.N 1, Y + c • Z⟫ < 0 := by
    obtain ⟨h1, -, h2, -⟩ := facet1 H F h03 hmr
    have := mul_lt_mul_of_pos_left d2 h1
    rw [N]
    exact lt_of_mul_lt_mul_left (by linarith : (r * g) * (⟪F.N 1, Y⟫ + c * ⟪F.N 1, Z⟫) < (r * g) * 0) (mul_pos pr pg).le
  have s2 : 0 < ⟪F.N 2, Y + c • Z⟫ := by
    obtain ⟨h1, h2, -⟩ := facet2 H F h03 hmr
    rw [N]; positivity
  have s3 : ⟪F.N 3, Y + c • Z⟫ = 0 ∧ ⟪F.N 3, X⟫ < 0 := by
    obtain ⟨h1, h2, h3'⟩ := facet3 H F h03 (by linarith) pw
    rw [N, h2, h3']; exact ⟨by ring, h1⟩
  have s4 : ⟪F.N 4, Y + c • Z⟫ < 0 := by
    obtain ⟨h1, -, h2⟩ := facet4 H F h03 hmr
    have := mul_lt_mul_of_pos_left d3 h1
    rw [N]
    exact lt_of_mul_lt_mul_left (by linarith : p * (⟪F.N 4, Y⟫ + c * ⟪F.N 4, Z⟫) < p * 0) pp.le
  have s5 : ⟪F.N 5, Y + c • Z⟫ < 0 := by
    obtain ⟨h1, h2⟩ := facet5 H F hmr he T0
    have := mul_neg_of_pos_of_neg c0 h1
    rw [N, h2]; linarith
  have s6 : ∃ C, C < 0 ∧ q * ⟪F.N 6, Y + c • Z⟫ = C * (c * q - h3) := by
    obtain ⟨h1, -, h2⟩ := facet6 H F h03 hmr
    exact ⟨⟪F.N 6, Z⟫, by linarith, by rw [N]; linear_combination h2⟩
  have s7 : ⟪F.N 7, Y + c • Z⟫ < 0 := by
    obtain ⟨h1, h2⟩ := facet7 H F h03 hmr
    have := mul_pos c0 h1
    rw [N, h2]; linarith
  have s8 : ⟪F.N 8, Y + c • Z⟫ < 0 := by
    obtain ⟨h1, h2⟩ := facet8 H F h03
    have := mul_pos h1 (by positivity : 0 < h3 + c * p)
    rw [N]
    exact lt_of_mul_lt_mul_left (by linarith : p * (⟪F.N 8, Y⟫ + c * ⟪F.N 8, Z⟫) < p * 0) pp.le
  have D : ∀ i, ⟪x i, Y + c • Z⟫ = b + c * d + ((![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) i +
      c * (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) i) := fun i => by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm, H.cY, real_inner_comm, H.cZ]; ring
  have D0 : ⟪x 0, Y + c • Z⟫ = b + c * d + (0 + c * h0) := D 0
  have D1 : ⟪x 1, Y + c • Z⟫ = b + c * d + (0 + c * k) := D 1
  have D2 : ⟪x 2, Y + c • Z⟫ = b + c * d + (m + c * 0) := D 2
  have D3 : ⟪x 3, Y + c • Z⟫ = b + c * d + (0 + c * -h3) := D 3
  have D4 : ⟪x 4, Y + c • Z⟫ = b + c * d + (-p + c * 0) := D 4
  have D5 : ⟪x 5, Y + c • Z⟫ = b + c * d + (q + c * 0) := D 5
  have D01 : ⟪x 1, Y + c • Z⟫ < ⟪x 0, Y + c • Z⟫ := by
    have := mul_pos c0 hhk
    rw [D0, D1]; linarith
  have D12 : ⟪x 2, Y + c • Z⟫ < ⟪x 1, Y + c • Z⟫ := by rw [D1, D2]; linarith
  have D23 : ⟪x 3, Y + c • Z⟫ < ⟪x 2, Y + c • Z⟫ := by
    have := mul_pos c0 p3
    rw [D2, D3]; linarith
  have D24 : ⟪x 4, Y + c • Z⟫ < ⟪x 2, Y + c • Z⟫ := by rw [D2, D4]; linarith
  obtain ⟨C, hC, s6⟩ := s6
  have inj := Minimality.H24.SAT.inj_of_fac F
  rcases lt_or_gt_of_ne d4 with h | h
  · -- rim 0 1 2 3 4
    have s6' : 0 < ⟪F.N 6, Y + c • Z⟫ :=
      pos_of_mul_pos_right (s6 ▸ mul_pos_of_neg_of_neg hC (by linarith)) pq.le
    obtain ⟨a', ha⟩ := exists_cellAt F T24.Par.U01234 T24.Par.D01234 (Y + c • Z) (-X)
      (by
        intro t ht
        simp only [T24.Par.U01234, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inl s0
        · exact Or.inr ⟨s3.1, by rw [inner_neg_right]; linarith [s3.2]⟩
        · exact Or.inl s6')
      (by
        intro t ht
        simp only [T24.Par.D01234, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl
        exacts [Or.inl s1, Or.inl s4, Or.inl s5, Or.inl s7, Or.inl s8])
    refine T24.Par.leaf_V01234 F ha (u := Y + c • Z) ⟨?_, ?_⟩ ?_
    · intro t ht
      simp only [T24.Par.U01234, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [s0.le, s3.1.ge, s6'.le]
    · intro t ht
      simp only [T24.Par.D01234, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      exacts [s1.le, s4.le, s5.le, s7.le, s8.le]
    · exact robUni5 (z := fun i => ⟪x (T24.Par.c01234 i), Y + c • Z⟫) D01 D12 D23 D24
  · -- rim 0 1 2 5
    have s6' : ⟪F.N 6, Y + c • Z⟫ < 0 :=
      neg_of_mul_neg_right (s6 ▸ mul_neg_of_neg_of_pos hC (by linarith)) pq.le
    obtain ⟨a', ha⟩ := exists_cellAt F {0, 2} {1, 3, 5, 6} (Y + c • Z) X
      (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        exacts [Or.inl s0, Or.inl s2])
      (by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl
        exacts [Or.inl s1, Or.inr s3, Or.inl s5, Or.inl s6'])
    refine hasInwardMotion_of_closedCell (by norm_num) F inj (by decide) cyc0125' ha (u₀ := Y + c • Z) ⟨?_, ?_⟩ ?_
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [s0.le, s2.le]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [s1.le, s3.1.le, s5.le, s6'.le]
    · exact robUni4' (z := fun i => ⟪x (c0125' i), Y + c • Z⟫) D01 D12

/-- **The coordinates of the stratum**: 03 orthogonal to the plane 2456, 01 orthogonal to 26, 26 parallel to the facet `D`. -/
theorem exists_crd (F : S0xFac 9 s0x_S24 x) (h25 : ⟪x 3 - x 0, x 5 - x 2⟫ = 0) (h26 : ⟪x 3 - x 0, x 6 - x 2⟫ = 0)
    (h46 : ⟪x 3 - x 0, x 6 - x 4⟫ = 0) (hD : ⟪F.N 3, x 6 - x 2⟫ = 0) (h01 : ⟪x 1 - x 0, x 6 - x 2⟫ = 0) :
    ∃ (X Y Z : ℝ³) (a b d h0 h3 p q w m r g k : ℝ), Crd x X Y Z a b d h0 h3 p q w m r g k ∧ PosS2 h0 h3 p q w m r g k ∧
      p * ((g - w) * h0 + w * k) < r * g * h0 ∧ ∃ c : ℝ, 0 < c ∧ X = -(c • F.N 3) := by
  have inj := Minimality.H24.SAT.inj_of_fac F
  have ne : ∀ i j : Fin 7, i ≠ j → x i - x j ≠ 0 := fun i j h => sub_ne_of_ne inj h
  -- the frame
  have nN : F.N 3 ≠ 0 := by
    intro h
    have := fac_neg F (t := 3) (i := 2) (j := 0) (by decide) (by decide)
    rw [h, inner_zero_left] at this
    exact lt_irrefl _ this
  have nX : 0 < ‖F.N 3‖ := norm_pos_iff.2 nN
  have nY : 0 < ‖x 2 - x 6‖ := norm_pos_iff.2 (ne 2 6 (by decide))
  have nZ : 0 < ‖x 0 - x 3‖ := norm_pos_iff.2 (ne 0 3 (by decide))
  obtain ⟨X, hX⟩ : ∃ X, X = -(‖F.N 3‖⁻¹ • F.N 3) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖x 2 - x 6‖⁻¹ • (x 2 - x 6) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖x 0 - x 3‖⁻¹ • (x 0 - x 3) := ⟨_, rfl⟩
  have iX : ∀ v, ⟪X, v⟫ = -(‖F.N 3‖⁻¹ * ⟪F.N 3, v⟫) := fun v => by rw [hX, inner_neg_left, real_inner_smul_left]
  have iY : ∀ v, ⟪Y, v⟫ = ‖x 2 - x 6‖⁻¹ * ⟪x 2 - x 6, v⟫ := fun v => by rw [hY, real_inner_smul_left]
  have iZ : ∀ v, ⟪Z, v⟫ = ‖x 0 - x 3‖⁻¹ * ⟪x 0 - x 3, v⟫ := fun v => by rw [hZ, real_inner_smul_left]
  have XX : ⟪X, X⟫ = 1 := by
    rw [iX, hX, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have YY : ⟪Y, Y⟫ = 1 := by rw [iY, hY, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have ZZ : ⟪Z, Z⟫ = 1 := by rw [iZ, hZ, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have sw : ∀ (N : ℝ³) (i j : Fin 7), ⟪N, x i - x j⟫ = -⟪N, x j - x i⟫ := fun N i j => by
    rw [← inner_neg_right, neg_sub]
  have XY : ⟪X, Y⟫ = 0 := by rw [iX, hY, real_inner_smul_right, sw, hD]; simp
  have XZ : ⟪X, Z⟫ = 0 := by
    rw [iX, hZ, real_inner_smul_right, sw, fac_zero F (t := 3) (i := 3) (j := 0) (by decide) (by decide)]; simp
  have ZY : ⟪Z, Y⟫ = 0 := by
    rw [iZ, hY, real_inner_smul_right, sw, ← neg_sub (x 3), inner_neg_left, h26]; simp
  have YZ : ⟪Y, Z⟫ = 0 := by rw [real_inner_comm]; exact ZY
  have nz : ∀ {v : ℝ³}, ⟪v, v⟫ = 1 → v ≠ 0 := fun h h0 => by rw [h0, inner_zero_left] at h; exact zero_ne_one h
  have ex : ∀ v : ℝ³, v = ⟪X, v⟫ • X + ⟪Y, v⟫ • Y + ⟪Z, v⟫ • Z := fun v => by
    have := orth_expand (nz XX) (nz YY) (nz ZZ) XY XZ YZ v
    rw [XX, YY, ZZ, div_one, div_one, div_one, real_inner_comm, real_inner_comm Y, real_inner_comm Z] at this
    exact this
  -- equal coordinates
  have X3 : ∀ i, i ∈ s0x_S24 3 → ⟪X, x i⟫ = ⟪X, x 0⟫ := fun i hi => by
    have := iX (x i - x 0)
    rw [fac_zero F hi (by decide), inner_sub_right] at this; linarith
  have X6 : ⟪X, x 6⟫ = ⟪X, x 2⟫ := by have := iX (x 6 - x 2); rw [hD, inner_sub_right] at this; linarith
  have Y3 : ⟪Y, x 3⟫ = ⟪Y, x 0⟫ := by
    have := iY (x 3 - x 0)
    rw [real_inner_comm (x 3 - x 0) (x 2 - x 6), sw (x 3 - x 0) 2 6, h26, inner_sub_right] at this; linarith
  have Y1 : ⟪Y, x 1⟫ = ⟪Y, x 0⟫ := by
    have := iY (x 1 - x 0)
    rw [real_inner_comm (x 1 - x 0) (x 2 - x 6), sw (x 1 - x 0) 2 6, h01, inner_sub_right] at this; linarith
  have zz : ∀ i j, ⟪x 3 - x 0, x i - x j⟫ = 0 → ⟪Z, x i⟫ = ⟪Z, x j⟫ := fun i j h => by
    have := iZ (x i - x j)
    rw [← neg_sub (x 3), inner_neg_left, h, inner_sub_right] at this; linarith
  have Z5 := zz 5 2 h25; have Z6 := zz 6 2 h26; have Z4 := zz 6 4 h46
  have H : Crd x X Y Z ⟪X, x 0⟫ ⟪Y, x 0⟫ ⟪Z, x 2⟫ (⟪Z, x 0⟫ - ⟪Z, x 2⟫) (⟪Z, x 2⟫ - ⟪Z, x 3⟫) (⟪Y, x 0⟫ - ⟪Y, x 4⟫)
      (⟪Y, x 5⟫ - ⟪Y, x 0⟫) (⟪X, x 2⟫ - ⟪X, x 0⟫) (⟪Y, x 2⟫ - ⟪Y, x 0⟫) (⟪Y, x 0⟫ - ⟪Y, x 6⟫) (⟪X, x 1⟫ - ⟪X, x 0⟫)
      (⟪Z, x 1⟫ - ⟪Z, x 2⟫) := by
    refine ⟨XX, YY, ZZ, XY, XZ, YZ, ?_, ?_, ?_, ex⟩
    · intro i; fin_cases i
      · simp
      · simp
      · simp
      · simpa using X3 3 (by decide)
      · simpa using X3 4 (by decide)
      · simpa using X3 5 (by decide)
      · simpa using X6
    · intro i; fin_cases i
      · simp
      · simpa using Y1
      · simp
      · simpa using Y3
      · simp
      · simp
      · simp
    · intro i; fin_cases i
      · simp
      · simp
      · simp
      · simp
      · simpa using (Z4.symm.trans Z6)
      · simpa using Z5
      · simpa using Z6
  have pX : ∀ i, i ∉ s0x_S24 3 → 0 < ⟪X, x i⟫ - ⟪X, x 0⟫ := fun i hi => by
    rw [← inner_sub_right, iX]
    have := mul_neg_of_pos_of_neg (inv_pos.2 nX) (fac_neg F (t := 3) (i := i) (j := 0) hi (by decide))
    linarith
  have e03 : 0 < (⟪Z, x 0⟫ - ⟪Z, x 2⟫) + (⟪Z, x 2⟫ - ⟪Z, x 3⟫) := by
    have : ⟪Z, x 0 - x 3⟫ = ‖x 0 - x 3‖ := by rw [iZ, real_inner_self_eq_norm_sq]; field_simp
    rw [inner_sub_right] at this; linarith
  have e26 : 0 < (⟪Y, x 2⟫ - ⟪Y, x 0⟫) + (⟪Y, x 0⟫ - ⟪Y, x 6⟫) := by
    have : ⟪Y, x 2 - x 6⟫ = ‖x 2 - x 6‖ := by rw [iY, real_inner_self_eq_norm_sq]; field_simp
    rw [inner_sub_right] at this; linarith
  obtain ⟨P, -, hT⟩ := facets H F e03 e26 (pX 2 (by decide)) (pX 1 (by decide))
  exact ⟨X, Y, Z, _, _, _, _, _, _, _, _, _, _, _, _, H, P, hT, ‖F.N 3‖⁻¹, inv_pos.2 nX, hX⟩

/-- **S2, level case.** If moreover vertex 1 is at most as far from the facet `D` as 2 and 6, the solid has an inward motion.  No
condition on the angles at 1. -/
theorem s2_level (F : S0xFac 9 s0x_S24 x) (h25 : ⟪x 3 - x 0, x 5 - x 2⟫ = 0) (h26 : ⟪x 3 - x 0, x 6 - x 2⟫ = 0)
    (h46 : ⟪x 3 - x 0, x 6 - x 4⟫ = 0) (hD : ⟪F.N 3, x 6 - x 2⟫ = 0) (h01 : ⟪x 1 - x 0, x 6 - x 2⟫ = 0)
    (h12 : 0 ≤ ⟪F.N 3, x 1 - x 2⟫) : HasInwardMotion (univ.image x) := by
  obtain ⟨X, Y, Z, a, b, d, h0, h3, p, q, w, m, r, g, k, H, P, -, c, hc, hX⟩ := exists_crd F h25 h26 h46 hD h01
  refine level H P ?_
  have h := mul_nonneg hc.le h12
  have e : ⟪X, x 1 - x 2⟫ = -(c * ⟪F.N 3, x 1 - x 2⟫) := by rw [hX, inner_neg_left, real_inner_smul_left]
  rw [inner_sub_right, H.cX, H.cX] at e
  simp at e
  linarith

/-- **S2.** Type 24 with 03 orthogonal to the plane 2456 and 01 orthogonal to 26, angle 0-1-2 obtuse and angle 2-1-6
acute: Rupert. -/
theorem s2_rupert (F : S0xFac 9 s0x_S24 x) (h25 : ⟪x 3 - x 0, x 5 - x 2⟫ = 0) (h26 : ⟪x 3 - x 0, x 6 - x 2⟫ = 0)
    (h46 : ⟪x 3 - x 0, x 6 - x 4⟫ = 0) (hD : ⟪F.N 3, x 6 - x 2⟫ = 0) (h01 : ⟪x 1 - x 0, x 6 - x 2⟫ = 0)
    (hob : 0 < ⟪x 1 - x 0, x 2 - x 1⟫) (hac : 0 < ⟪x 2 - x 1, x 6 - x 1⟫) : HasInwardMotion (univ.image x) := by
  obtain ⟨X, Y, Z, a, b, d, h0, h3, p, q, w, m, r, g, k, H, P, hT, -⟩ := exists_crd F h25 h26 h46 hD h01
  -- products of differences in coordinates
  have prod : ∀ i j i' j', ⟪x i - x j, x i' - x j'⟫ = (⟪X, x i⟫ - ⟪X, x j⟫) * (⟪X, x i'⟫ - ⟪X, x j'⟫) +
      (⟪Y, x i⟫ - ⟪Y, x j⟫) * (⟪Y, x i'⟫ - ⟪Y, x j'⟫) + (⟪Z, x i⟫ - ⟪Z, x j⟫) * (⟪Z, x i'⟫ - ⟪Z, x j'⟫) := by
    intro i j i' j'
    have h := congrArg (fun z => ⟪x i - x j, z⟫) (H.ex (x i' - x j'))
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [h, real_inner_comm X, real_inner_comm Y, real_inner_comm Z]
    simp only [inner_sub_right]; ring
  rcases le_or_gt g w with hg | hg
  · exact level H P hg
  · rw [prod] at hob hac
    simp only [H.cX, H.cY, H.cZ] at hob hac
    simp at hob hac
    exact view H P F hT hg (by linarith) (by linarith)

end Minimality.S2
