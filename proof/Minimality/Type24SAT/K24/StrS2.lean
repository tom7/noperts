module

public import Minimality.PlateRule
public import Minimality.Cases
public import Minimality.Planar
public import Minimality.GenericCorner
public import Minimality.Type24SAT.K24.ParLeaves

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.CSLCorner Minimality.T24.SAT

/-! # Type 24, stratum S2: edge 03 orthogonal to the plane 2456, edge 01 orthogonal to 26

Coordinates: 0 = (0,0,h0), 1 = (g,0,k), 2 = (w,m,0), 3 = (0,0,-h3), 4 = (0,-p,0), 5 = (0,q,0), 6 = (w,-r,0).
* `g ≤ w`: explicit passage. Seen along 03 the shadow is the level trapezoid 2456; the inner copy turns about the
  axis normal to the facet 0345, the outer one (much less) about the direction of 26.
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

/-- A point with positive barycentric coordinates in the shadow of three vertices is a positive combination. -/
theorem posComb_tri (V : Finset ℝ³) (R : Matrix (Fin 3) (Fin 3) ℝ) {P1 P2 P3 : ℝ³} (h1 : P1 ∈ V) (h2 : P2 ∈ V)
    (h3 : P3 ∈ V) {a1 b1 a2 b2 a3 b3 : ℝ} (e1 : proj_xy (R.toEuclideanLin P1) = !₂[a1, b1])
    (e2 : proj_xy (R.toEuclideanLin P2) = !₂[a2, b2]) (e3 : proj_xy (R.toEuclideanLin P3) = !₂[a3, b3])
    (hD : (a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1) ≠ 0) {l1 l2 l3 : ℝ} (p1 : 0 < l1) (p2 : 0 < l2) (p3 : 0 < l3)
    (hs : l1 + l2 + l3 = 1) :
    PosComb V R !₂[l1 * a1 + l2 * a2 + l3 * a3, l1 * b1 + l2 * b2 + l3 * b3] := by
  set D := (a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1) with hDd
  have hl : l1 = 1 - l2 - l3 := by linarith
  refine posComb_of_bary V R P1 P2 P3 h1 h2 h3
    (fun z => 1 - ((z 0 - a1) * (b3 - b1) - (a3 - a1) * (z 1 - b1)) / D -
      ((a2 - a1) * (z 1 - b1) - (z 0 - a1) * (b2 - b1)) / D)
    (fun z => ((z 0 - a1) * (b3 - b1) - (a3 - a1) * (z 1 - b1)) / D)
    (fun z => ((a2 - a1) * (z 1 - b1) - (z 0 - a1) * (b2 - b1)) / D) (fun z => by ring) ?_ _ ?_ ?_ ?_
  · intro z
    rw [e1, e2, e3]
    ext i
    fin_cases i
    · simp; field_simp; rw [hDd]; ring
    · simp; field_simp; rw [hDd]; ring
  · have : (1 - ((l1 * a1 + l2 * a2 + l3 * a3 - a1) * (b3 - b1) - (a3 - a1) * (l1 * b1 + l2 * b2 + l3 * b3 - b1)) / D -
      ((a2 - a1) * (l1 * b1 + l2 * b2 + l3 * b3 - b1) - (l1 * a1 + l2 * a2 + l3 * a3 - a1) * (b2 - b1)) / D) = l1 := by
      field_simp; rw [hDd, hl]; ring
    simpa [this] using p1
  · have : (((l1 * a1 + l2 * a2 + l3 * a3 - a1) * (b3 - b1) - (a3 - a1) * (l1 * b1 + l2 * b2 + l3 * b3 - b1)) / D) = l2 := by
      field_simp; rw [hDd, hl]; ring
    simpa [this] using p2
  · have : (((a2 - a1) * (l1 * b1 + l2 * b2 + l3 * b3 - b1) - (l1 * a1 + l2 * a2 + l3 * a3 - a1) * (b2 - b1)) / D) = l3 := by
      field_simp; rw [hDd, hl]; ring
    simpa [this] using p3

theorem solid (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (P : PosS2 h0 h3 p q w m r g k) :
    (interior (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty := by
  rw [← not_coplanar_iff_interior_convexHull_nonempty]
  intro hc
  obtain ⟨N, hN, c, hNc⟩ := exists_plane_of_coplanar hc
  have hv : ∀ i j, ⟪N, x i - x j⟫ = 0 := fun i j => by
    rw [inner_sub_right, hNc _ (by simp), hNc _ (by simp), sub_self]
  have e1 := hv 0 3
  have e2 := hv 2 6
  have e3 := hv 2 0
  rw [H.inner] at e1 e2 e3
  simp at e1 e2 e3
  have z1 : ⟪N, Z⟫ = 0 := e1.resolve_right (by linarith [P.h0, P.h3])
  have z2 : ⟪N, Y⟫ = 0 := e2.resolve_right (by linarith [P.m, P.r])
  rw [z1, z2] at e3
  have z3 : ⟪N, X⟫ = 0 := by simpa [P.w.ne'] using e3
  apply hN
  have := H.ex N
  rw [real_inner_comm, z3, real_inner_comm, z2, real_inner_comm, z1] at this
  simpa using this

/-- Left end of the outer shadow: triangle 3, 4, 5. -/
theorem leftC {V : Finset ℝ³} {R2 : Matrix (Fin 3) (Fin 3) ℝ} {P3 P4 P5 : ℝ³} (m3 : P3 ∈ V) (m4 : P4 ∈ V) (m5 : P5 ∈ V)
    {u s C δ : ℝ} (q3 : proj_xy (R2.toEuclideanLin P3) = !₂[u - h3 * s, b])
    (q4 : proj_xy (R2.toEuclideanLin P4) = !₂[u, b - p]) (q5 : proj_xy (R2.toEuclideanLin P5) = !₂[u, b + q])
    (h3s : 0 < h3 * s) (pp : 0 < p) (pq : 0 < q) (hδ0 : 0 < δ) (hδ3 : δ < h3 * s * (1 - C))
    (y : ℝ) (y1 : -(C * p) ≤ y) (y2 : y ≤ C * q) : PosComb V R2 !₂[u - δ, b + y] := by
  set l := δ / (h3 * s) with hl
  have l0 : 0 < l := div_pos hδ0 h3s
  have l1 : l < 1 - C := by rw [hl, div_lt_iff₀ h3s]; linarith
  have le : l * (h3 * s) = δ := by rw [hl]; exact div_mul_cancel₀ _ h3s.ne'
  have pq' : 0 < p + q := by linarith
  have := posComb_tri V R2 m3 m4 m5 q3 q4 q5
    (l1 := l) (l2 := (q * (1 - l) - y) / (p + q)) (l3 := (p * (1 - l) + y) / (p + q))
    (by have := mul_pos h3s pq'; intro h; apply this.ne'; linear_combination h) l0
    (div_pos (by nlinarith) pq') (div_pos (by nlinarith) pq') (by field_simp; ring)
  convert this using 2
  ext i; fin_cases i
  · simp; field_simp; linear_combination (p + q) * le
  · simp; field_simp; ring

/-- Right end of the outer shadow: triangle 3, 6, 2. -/
theorem rightC {V : Finset ℝ³} {R2 : Matrix (Fin 3) (Fin 3) ℝ} {P3 P6 P2 : ℝ³} (m3 : P3 ∈ V) (m6 : P6 ∈ V) (m2 : P2 ∈ V)
    {u s C c δ : ℝ} (q3 : proj_xy (R2.toEuclideanLin P3) = !₂[u - h3 * s, b])
    (q6 : proj_xy (R2.toEuclideanLin P6) = !₂[u + c * w, b - r]) (q2 : proj_xy (R2.toEuclideanLin P2) = !₂[u + c * w, b + m])
    (h3s : 0 < h3 * s) (pw : 0 < w) (hc : 0 < c) (pm : 0 < m) (pr : 0 < r) (hκ : 0 < 1 - C)
    (hδ : w * (1 - c) < δ) (hδw : δ - w * (1 - c) < w * c * (1 - C))
    (y : ℝ) (y1 : -(C * r) ≤ y) (y2 : y ≤ C * m) : PosComb V R2 !₂[u + w - δ, b + y] := by
  have L : 0 < w * c + h3 * s := by positivity
  set l := (δ - w * (1 - c)) / (w * c + h3 * s) with hl
  have l0 : 0 < l := div_pos (by linarith) L
  have l1 : l < 1 - C := by rw [hl, div_lt_iff₀ L]; nlinarith [mul_pos h3s hκ]
  have le : l * (w * c + h3 * s) = δ - w * (1 - c) := by rw [hl]; field_simp
  have pq' : 0 < r + m := by linarith
  have := posComb_tri V R2 m3 m6 m2 q3 q6 q2
    (l1 := l) (l2 := (m * (1 - l) - y) / (r + m)) (l3 := (r * (1 - l) + y) / (r + m))
    (by have := mul_pos L pq'; intro h; apply this.ne'; linear_combination h) l0
    (div_pos (by nlinarith) pq') (div_pos (by nlinarith) pq') (by field_simp; ring)
  convert this using 2
  ext i; fin_cases i
  · simp; field_simp; linear_combination (r + m) * le
  · simp; field_simp; ring

/-- **Level passage**, `g ≤ w`: inner copy turned by `(C, S)` about `X`, outer copy by `(c, s)` about `Y`, inner copy
shifted by `-δ X`. -/
theorem passage (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w)
    {C S c s δ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hC : 0 < C) (hc : 0 < c) (hs : 0 < s)
    (hδ : w * (1 - c) < δ) (hδ3 : δ < h3 * s * (1 - C)) (hδw : δ - w * (1 - c) < w * c * (1 - C))
    (s0 : S * h0 ≤ C * q) (s3 : S * h3 ≤ C * p) (kq : S * k ≤ C * q) (km : S * k ≤ C * m) (kp : -(C * p) ≤ S * k)
    (kr : -(C * r) ≤ S * k) (hS : 0 ≤ S) (hc1 : c ≤ 1) :
    innerShadow (frameMat X (C • Y + S • Z)) !₂[c * a + s * d - δ - a, b - C * b - S * d]
        (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³)) ⊆
      interior (outerShadow (frameMat (c • X + s • Z) Y) (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := P
  have YX : ⟪Y, X⟫ = 0 := by rw [real_inner_comm]; exact H.XY
  have ZX : ⟪Z, X⟫ = 0 := by rw [real_inner_comm]; exact H.XZ
  have ZY : ⟪Z, Y⟫ = 0 := by rw [real_inner_comm]; exact H.YZ
  have o3 : ⟪c • X + s • Z, c • X + s • Z⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, H.XX, H.ZZ, H.XZ, ZX]
    linear_combination hcs
  have o4 : ⟪c • X + s • Z, Y⟫ = 0 := by
    simp only [inner_add_left, real_inner_smul_left, H.XY, ZY]; ring
  set V := univ.image x with hV
  have mem : ∀ i, x i ∈ V := fun i => by simp [hV]
  set R2 := frameMat (c • X + s • Z) Y with hR2
  set u := c * a + s * d with hu
  have out : ∀ i, proj_xy (R2.toEuclideanLin (x i)) =
      !₂[u + c * (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) i + s * (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) i,
         b + (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) i] := by
    intro i
    rw [hR2, proj_frameMat, inner_add_left, real_inner_smul_left, real_inner_smul_left, H.cX, H.cY, H.cZ]
    congr 2; rw [hu]; ring
  have q2 := out 2; have q3 := out 3; have q4 := out 4; have q5 := out 5; have q6 := out 6
  simp only [show (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) 2 = w from rfl, show (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) 3 = 0 from rfl,
    show (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) 4 = 0 from rfl, show (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) 5 = 0 from rfl,
    show (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) 6 = w from rfl,
    show (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) 2 = 0 from rfl, show (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) 3 = -h3 from rfl,
    show (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) 4 = 0 from rfl, show (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) 5 = 0 from rfl,
    show (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) 6 = 0 from rfl,
    show (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) 2 = m from rfl, show (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) 3 = 0 from rfl,
    show (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) 4 = -p from rfl, show (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) 5 = q from rfl,
    show (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) 6 = -r from rfl] at q2 q3 q4 q5 q6
  have hκ : 0 < 1 - C := by
    have h1 : 0 < δ := lt_of_le_of_lt (mul_nonneg pw.le (by linarith)) hδ
    by_contra h
    have := mul_nonneg (mul_pos p3 hs).le (sub_nonneg.2 (le_of_not_gt h) |> fun h => (by linarith : (0:ℝ) ≤ -(1 - C)))
    nlinarith
  have hδ0 : 0 < δ := lt_of_le_of_lt (mul_nonneg pw.le (by linarith)) hδ
  have h3s := mul_pos p3 hs
  have q2' : proj_xy (R2.toEuclideanLin (x 2)) = !₂[u + c * w, b + m] := by rw [q2]; congr 2; ring
  have q3' : proj_xy (R2.toEuclideanLin (x 3)) = !₂[u - h3 * s, b] := by rw [q3]; congr 2 <;> ring_nf
  have q4' : proj_xy (R2.toEuclideanLin (x 4)) = !₂[u, b - p] := by rw [q4]; congr 2; ring
  have q5' : proj_xy (R2.toEuclideanLin (x 5)) = !₂[u, b + q] := by rw [q5]; congr 2; ring
  have q6' : proj_xy (R2.toEuclideanLin (x 6)) = !₂[u + c * w, b - r] := by rw [q6]; congr 2; ring
  have left := leftC (C := C) (mem 3) (mem 4) (mem 5) q3' q4' q5' h3s pp pq hδ0 hδ3
  have right := rightC (C := C) (mem 3) (mem 6) (mem 2) q3' q6' q2' h3s pw hc pm pr hκ hδ hδw
  refine innerShadow_subset_of_pos_combinations V (solid H ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩)
    (frameMat_mem_SO3 _ _ o3 H.YY o4) !₂[u - δ - a, b - C * b - S * d] ?_
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  have e : !₂[u - δ - a, b - C * b - S * d] + proj_xy ((frameMat X (C • Y + S • Z)).toEuclideanLin (x i)) =
      !₂[u - δ + (![0, g, w, 0, 0, 0, w] : Fin 7 → ℝ) i, b + (C * (![0, 0, m, 0, -p, q, -r] : Fin 7 → ℝ) i +
        S * (![h0, k, 0, -h3, 0, 0, 0] : Fin 7 → ℝ) i)] := by
    rw [proj_frameMat, inner_add_left, real_inner_smul_left, real_inner_smul_left, H.cX, H.cY, H.cZ]
    ext j; fin_cases j
    · simp; ring
    · simp; ring
  rw [e]
  change PosComb V R2 _
  have Cq := mul_pos hC pq; have Cp := mul_pos hC pp; have Cm := mul_pos hC pm; have Cr := mul_pos hC pr
  have Sh0 := mul_nonneg hS p0.le; have Sh3 := mul_nonneg hS p3.le
  fin_cases i
  · convert left (S * h0) (by linarith) s0 using 3 <;> simp
  · have hC2 := PosComb.convex V R2 (left (S * k) kp kq) (right (S * k) kr km)
      (show 0 ≤ 1 - g / w by rw [sub_nonneg, div_le_one pw]; exact hg) (div_pos pg pw).le (by ring)
    have hC3 : PosComb V R2 ((1 - g / w) • !₂[u - δ, b + S * k] + (g / w) • !₂[u + w - δ, b + S * k]) := hC2
    have e3 : (1 - g / w) • !₂[u - δ, b + S * k] + (g / w) • !₂[u + w - δ, b + S * k] = !₂[u - δ + g, b + S * k] := by
      ext j; fin_cases j
      · simp; field_simp; ring
      · simp; ring
    rw [e3] at hC3
    simpa using hC3
  · convert right (C * m) (by linarith) le_rfl using 3 <;> simp; ring
  · convert left (S * -h3) (by linarith) (by linarith) using 3 <;> simp
  · convert left (C * -p) (by linarith) (by linarith) using 3 <;> simp
  · convert left (C * q) (by linarith) le_rfl using 3 <;> simp
  · convert right (C * -r) (by linarith) (by linarith) using 3 <;> simp; ring

/-- For small angles and shift the two positions of `passage` are close together. -/
theorem passage_near (X Y Z : ℝ³) (a b d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ C S c s δ : ℝ, |C - 1| < η → |S| < η → |c - 1| < η → |s| < η → |δ| < η →
      (∀ i j, |(frameMat X (C • Y + S • Z) - frameMat (c • X + s • Z) Y) i j| < ε) ∧
        ‖!₂[c * a + s * d - δ - a, b - C * b - S * d]‖ < ε := by
  have hM : ∀ i j, ∀ᶠ v : ℝ × ℝ × ℝ × ℝ × ℝ in nhds (1, 0, 1, 0, 0),
      |(frameMat X (v.1 • Y + v.2.1 • Z) - frameMat (v.2.2.1 • X + v.2.2.2.1 • Z) Y) i j| < ε := by
    intro i j
    have hc : Continuous fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
        |(frameMat X (v.1 • Y + v.2.1 • Z) - frameMat (v.2.2.1 • X + v.2.2.2.1 • Z) Y) i j| := by
      fin_cases i <;> fin_cases j <;> simp [frameMat, cross] <;> fun_prop
    exact hc.continuousAt.eventually_lt_const (by simpa using hε)
  have ho : ∀ᶠ v : ℝ × ℝ × ℝ × ℝ × ℝ in nhds (1, 0, 1, 0, 0),
      ‖!₂[v.2.2.1 * a + v.2.2.2.1 * d - v.2.2.2.2 - a, b - v.1 * b - v.2.1 * d]‖ < ε := by
    have hc : Continuous fun v : ℝ × ℝ × ℝ × ℝ × ℝ =>
        ‖!₂[v.2.2.1 * a + v.2.2.2.1 * d - v.2.2.2.2 - a, b - v.1 * b - v.2.1 * d]‖ := by
      simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
      fun_prop
    refine hc.continuousAt.eventually_lt_const ?_
    have e : (!₂[1 * a + 0 * d - 0 - a, b - 1 * b - 0 * d] : ℝ²) = 0 := by
      ext i; fin_cases i <;> simp
    change ‖(!₂[1 * a + 0 * d - 0 - a, b - 1 * b - 0 * d] : ℝ²)‖ < ε
    rw [e, norm_zero]; exact hε
  obtain ⟨η, η0, h⟩ := Metric.eventually_nhds_iff.1
    ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 (hM i)).and ho)
  refine ⟨η, η0, fun C S c s δ h1 h2 h3 h4 h5 => h (y := (C, S, c, s, δ)) ?_⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 800000 in
/-- `g ≤ w`: small angles for `passage` exist, as small as we like, so there are passages arbitrarily close to the
trivial position. No condition on the angles at 1. -/
theorem level_near (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ ∈ SO3, ∃ o : ℝ², ∃ R₂ ∈ SO3, (∀ i j, |(R₁ - R₂) i j| < ε) ∧ ‖o‖ < ε ∧
      innerShadow R₁ o (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³)) ⊆
        interior (outerShadow R₂ (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))) := by
  obtain ⟨p0, p3, pp, pq, pw, pg, pm, pr⟩ := id P
  obtain ⟨η, η0, near⟩ := passage_near X Y Z a b d hε
  set M := h0 + h3 + |k| with hM
  have hMp : 0 < M := by positivity
  have k1 := le_abs_self k
  have k2 := neg_abs_le k
  have ak := abs_nonneg k
  obtain ⟨μ, μ0, μq, μp, μm, μr⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ q ∧ μ ≤ p ∧ μ ≤ m ∧ μ ≤ r :=
    ⟨min (min q p) (min m r), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- inner angle: slope `t`
  obtain ⟨t, t0, t1, tM, tη⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ 4 * t * M ≤ μ ∧ 4 * t ≤ η :=
    ⟨min (min (1 / 2) (η / 4)) (μ / (4 * M)), by positivity, (min_le_left _ _).trans (min_le_left _ _), by
      have := min_le_right (min (1 / 2) (η / 4)) (μ / (4 * M))
      rw [le_div_iff₀ (by positivity)] at this; linarith, by
      linarith [(min_le_left (min (1 / 2) (η / 4)) (μ / (4 * M))).trans (min_le_right _ _)]⟩
  have T : 0 < 1 + t ^ 2 := by positivity
  set C := (1 - t ^ 2) / (1 + t ^ 2) with hC
  set S := 2 * t / (1 + t ^ 2) with hS
  have C0 : 0 < C := div_pos (by nlinarith) T
  have S0 : 0 < S := by positivity
  have hCS : C ^ 2 + S ^ 2 = 1 := by rw [hC, hS]; field_simp; ring
  have SM : S * M ≤ C * μ := by
    rw [hC, hS, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right T]
    have : t ^ 2 * μ ≤ 1 / 4 * μ := mul_le_mul_of_nonneg_right (by nlinarith) μ0.le
    linarith
  have hκ : 0 < 1 - C := by
    have : 1 - C = 2 * t ^ 2 / (1 + t ^ 2) := by rw [hC]; field_simp; ring
    rw [this]; positivity
  set κ := 1 - C with hκd
  have κ1 : κ < 1 := by linarith
  obtain ⟨σ, σ0, σ1, σ2, σ3⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ κ / 4 ∧ 4 * w * σ ≤ κ * h3 ∧ 4 * w * σ ≤ η :=
    ⟨min (κ / 4) (min (κ * h3) η / (4 * w)), by positivity, min_le_left _ _, by
      have := min_le_right (κ / 4) (min (κ * h3) η / (4 * w))
      rw [le_div_iff₀ (by positivity)] at this; linarith [min_le_left (κ * h3) η], by
      have := min_le_right (κ / 4) (min (κ * h3) η / (4 * w))
      rw [le_div_iff₀ (by positivity)] at this; linarith [min_le_right (κ * h3) η]⟩
  have Sg : 0 < 1 + σ ^ 2 := by positivity
  set c := (1 - σ ^ 2) / (1 + σ ^ 2) with hc
  set s := 2 * σ / (1 + σ ^ 2) with hs
  have s0 : 0 < s := by positivity
  have c0 : 0 < c := div_pos (by nlinarith) Sg
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; field_simp; ring
  have c1 : 1 - c = σ * s := by rw [hc, hs]; field_simp; ring
  have c2 : 0 < σ * s := by positivity
  have wσ : 0 < w * (σ * s) := by positivity
  have c3 : σ * s < c * κ := by
    rw [hc, hs, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_div_iff_of_pos_right Sg]
    nlinarith
  have CS : ∀ y z, |y| ≤ M → μ ≤ z → S * y ≤ C * z ∧ -(C * z) ≤ S * y := by
    intro y z hy hz
    have h1 := mul_le_mul_of_nonneg_left hy S0.le
    have h2 := mul_le_mul_of_nonneg_left hz C0.le
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self y) S0.le
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le y) S0.le
    constructor <;> linarith
  have b0 : |h0| ≤ M := by rw [abs_of_pos p0]; linarith
  have b3 : |h3| ≤ M := by rw [abs_of_pos p3]; linarith
  have bk : |k| ≤ M := by linarith
  -- everything is small
  have St : S ≤ 2 * t := div_le_self (by positivity) (by nlinarith)
  have κt : κ ≤ t := by
    have : κ = 2 * t ^ 2 / (1 + t ^ 2) := by rw [hκd, hC]; field_simp; ring
    rw [this, div_le_iff₀ T]; nlinarith
  have sσ : s ≤ 2 * σ := div_le_self (by positivity) (by nlinarith)
  have s1 : s < 1 := by linarith
  have σs : σ * s < σ := by nlinarith
  obtain ⟨hnear, hoff⟩ := near C S c s (2 * w * (σ * s)) (by rw [abs_sub_comm, abs_of_pos hκ]; linarith)
    (by rw [abs_of_pos S0]; linarith) (by rw [abs_sub_comm, c1, abs_of_pos c2]; linarith)
    (by rw [abs_of_pos s0]; linarith) (by
      rw [abs_of_pos (by positivity)]
      have := mul_lt_mul_of_pos_left σs pw
      nlinarith)
  have YX : ⟪Y, X⟫ = 0 := by rw [real_inner_comm]; exact H.XY
  have ZX : ⟪Z, X⟫ = 0 := by rw [real_inner_comm]; exact H.XZ
  have ZY : ⟪Z, Y⟫ = 0 := by rw [real_inner_comm]; exact H.YZ
  refine ⟨_, frameMat_mem_SO3 X (C • Y + S • Z) H.XX ?_ ?_, _, _, frameMat_mem_SO3 (c • X + s • Z) Y ?_ H.YY ?_,
    hnear, hoff, ?_⟩
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, H.YY, H.ZZ, H.YZ, ZY]
    linear_combination hCS
  · simp only [inner_add_right, real_inner_smul_right, H.XY, H.XZ]; ring
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, H.XX, H.ZZ, H.XZ, ZX]
    linear_combination hcs
  · simp only [inner_add_left, real_inner_smul_left, H.XY, ZY]; ring
  refine passage H P hg (C := C) (S := S) (c := c) (s := s) (δ := 2 * w * (σ * s)) hcs C0 c0 s0 ?_ ?_ ?_
    (CS _ _ b0 μq).1 (CS _ _ b3 μp).1 (CS _ _ bk μq).1 (CS _ _ bk μm).1 (CS _ _ bk μp).2 (CS _ _ bk μr).2 S0.le
    (by linarith)
  · rw [c1]; linarith
  · have := mul_le_mul_of_nonneg_right σ2 s0.le
    have h : 0 < κ * h3 * s := by positivity
    nlinarith
  · rw [c1]
    have := mul_lt_mul_of_pos_left c3 pw
    linarith

/-- `g ≤ w`: the solid is locally Rupert (`level_near`). -/
theorem level (H : Crd x X Y Z a b d h0 h3 p q w m r g k) (P : PosS2 h0 h3 p q w m r g k) (hg : g ≤ w) :
    IsLocallyRupert (univ.image x) := fun _ hε => level_near H P hg hε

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
    (ho : 0 < g * (w - g) + k * (h0 - k)) (hac : m * r < (g - w) ^ 2 + k ^ 2) : IsLocallyRupert (univ.image x) := by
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
    refine isLocallyRupert_of_closedCell (by norm_num) F inj (by decide) cyc0125' ha (u₀ := Y + c • Z) ⟨?_, ?_⟩ ?_
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [s0.le, s2.le]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [s1.le, s3.1.le, s5.le, s6'.le]
    · exact robUni4' (z := fun i => ⟪x (c0125' i), Y + c • Z⟫) D01 D12

/-- **S2.** Type 24 with 03 orthogonal to the plane 2456 and 01 orthogonal to 26, angle 0-1-2 obtuse and angle 2-1-6
acute: Rupert. -/
theorem s2_rupert (F : S0xFac 9 s0x_S24 x) (h25 : ⟪x 3 - x 0, x 5 - x 2⟫ = 0) (h26 : ⟪x 3 - x 0, x 6 - x 2⟫ = 0)
    (h46 : ⟪x 3 - x 0, x 6 - x 4⟫ = 0) (hD : ⟪F.N 3, x 6 - x 2⟫ = 0) (h01 : ⟪x 1 - x 0, x 6 - x 2⟫ = 0)
    (hob : 0 < ⟪x 1 - x 0, x 2 - x 1⟫) (hac : 0 < ⟪x 2 - x 1, x 6 - x 1⟫) : IsLocallyRupert (univ.image x) := by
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
  -- products of differences in coordinates
  have prod : ∀ i j i' j', ⟪x i - x j, x i' - x j'⟫ = (⟪X, x i⟫ - ⟪X, x j⟫) * (⟪X, x i'⟫ - ⟪X, x j'⟫) +
      (⟪Y, x i⟫ - ⟪Y, x j⟫) * (⟪Y, x i'⟫ - ⟪Y, x j'⟫) + (⟪Z, x i⟫ - ⟪Z, x j⟫) * (⟪Z, x i'⟫ - ⟪Z, x j'⟫) := by
    intro i j i' j'
    have h := congrArg (fun z => ⟪x i - x j, z⟫) (ex (x i' - x j'))
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [h, real_inner_comm X, real_inner_comm Y, real_inner_comm Z]
    simp only [inner_sub_right]; ring
  rcases le_or_gt (⟪X, x 1⟫ - ⟪X, x 0⟫) (⟪X, x 2⟫ - ⟪X, x 0⟫) with hg | hg
  · exact level H P hg
  · rw [prod] at hob hac
    rw [Y1] at hob
    rw [X6, Y1, Z6] at hac
    exact view H P F hT hg (by linarith) (by linarith)

end Minimality.S2
