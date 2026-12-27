module

public import MinimalityExtra.PlanesAtCap
public import MinimalityExtra.OnlyLocal
public import Minimality.Witnesses

@[expose] public section

/-!
# A tetrahedron with three caps

Proofs of `FartherCapHasTriangularShadow`, `TricappedNopertsSatisfy`, `DegreeThreeVertexWithQuadrilateralShadowIsLocallyRupert` and
`AnglesAtCapsOfTricappedNoperts` of `MinimalityExtra.lean`.

Distances from a plane or from a line in a plane are compared with affine functions that are zero there (`infDist_le`).
-/

open scoped RealInnerProductSpace Topology EuclideanGeometry
open Finset Filter MinimalityExtra

namespace Minimality.TricappedNoperts

open MinimalityExtra.SidePlanes AcuteCorner

/-! ### Triangular shadows -/

/-- An affine function on the line through `v` and `s`. -/
theorem apply_line (φ : ℝ³ →ᵃ[ℝ] ℝ) (v s : ℝ³) (t : ℝ) : φ (v + t • (s - v)) = φ v + t * (φ s - φ v) := by
  rw [apply_add_smul, lin_sub]

theorem _root_.MinimalityExtra.fartherCapHasTriangularShadow : FartherCapHasTriangularShadow := by
  intro V c p q r f g h k H kc kp kq hV gr hr kr hf
  obtain ⟨-, -, -, -, ⟨fc, -, -⟩, ⟨gc, -, -⟩, hc, -, -⟩ := id H
  have h0 : f r - f c ≠ 0 := (sub_pos.2 hf).ne'
  have t0 : 0 < -f c / (f r - f c) := div_pos (neg_pos.2 fc) (sub_pos.2 hf)
  refine faceSidePlanesMeetHasTriangularShadow V c p q (c + (-f c / (f r - f c)) • (r - c)) f g h k H kc kp kq hV ?_ ?_ ?_ ?_ <;>
    rw [apply_line]
  · field_simp; ring
  · rw [gc, gr]; ring
  · rw [hc, hr]; ring
  · rw [kc]; linarith [mul_neg_of_pos_of_neg t0 kr]

/-- Let `a` be a cap on the triangle `hpq`, and `z` a point below the triangle on the planes at `pq` and `qh`. If `q` is farther than `z` from the plane at `hp`,
the solid is locally Rupert. -/
theorem isLocallyRupert_of_farther {V : Finset ℝ³} {a h p q z : ℝ³} {B g f k : ℝ³ →ᵃ[ℝ] ℝ} (H : AreSidePlanes V h p q B g f) (ha : a ∈ V)
    (kh : k h = 0) (kp : k p = 0) (kq : k q = 0) (hV : ∀ v ∈ V, v ≠ h → v ≠ p → v ≠ q → v ≠ a → k v < 0) (ka : 0 < k a)
    (Ba : B a < 0) (ga : g a < 0) (hf : f a < 0 ∨ ∀ v ∈ V, k v < 0 → f v < 0) (Bz : B z = 0) (gz : g z = 0) (kz : k z < 0) (hz : f q < f z) :
    IsLocallyRupert V := by
  obtain ⟨-, -, -, -, ⟨-, -, Bq⟩, ⟨-, -, gq⟩, -, -, fq⟩ := id H
  have h0 : f z - f q ≠ 0 := (sub_pos.2 hz).ne'
  have t0 : 0 < -f q / (f z - f q) := div_pos (neg_pos.2 fq) (sub_pos.2 hz)
  refine PlanesAtCap.isLocallyRupert_of_planesAtCap (w := q + (-f q / (f z - f q)) • (z - q)) H ha kh kp kq hV ka (.inl Ba) (.inl ga) hf ?_ ?_ ?_ ?_ <;>
    rw [apply_line]
  · rw [Bq, Bz]; ring
  · rw [gq, gz]; ring
  · field_simp; ring
  · rw [kq]; linarith [mul_neg_of_pos_of_neg t0 kz]

/-! ### Distances -/

/-- If `y - p` is `s (z - p)`, up to a direction of `A`, then the distance of `y` from `A` is at most `s` times that of `z`. -/
theorem infDist_le {A : AffineSubspace ℝ ℝ³} {p y z : ℝ³} {s : ℝ} (hp : p ∈ A) (h : y - p - s • (z - p) ∈ A.direction) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Metric.infDist y A ≤ Metric.infDist z A := by
  obtain ⟨z₀, hz₀, e⟩ := (AffineSubspace.isClosed_of_finiteDimensional A).exists_infDist_eq_dist ⟨p, hp⟩ z
  have hy₀ : (y - p - s • (z - p) + s • (z₀ - p)) + p ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction (A.direction.add_mem h (A.direction.smul_mem s (AffineSubspace.vsub_mem_direction hz₀ hp))) hp
  refine (Metric.infDist_le_dist_of_mem hy₀).trans ?_
  have : y - ((y - p - s • (z - p) + s • (z₀ - p)) + p) = s • (z - z₀) := by module
  rw [e, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg s0, dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) s1

/-- The plane through `p`, `q`, `r` contains all directions in which `B` is constant. -/
theorem mem_direction_plane {p q r h v : ℝ³} {B f g : ℝ³ →ᵃ[ℝ] ℝ} (Bp : B p = 0) (Bq : B q = 0) (Br : B r = 0) (Bh : B h ≠ 0)
    (gp : g p = 0) (gq : g q = 0) (gr : g r ≠ 0) (fp : f p = 0) (fq : f q ≠ 0) (hv : B.linear v = 0) :
    ∃ α β : ℝ, v = α • (q - p) + β • (r - p) := by
  have hli : LinearIndependent ℝ ![q - p, r - p, h - p] := by
    refine linearIndependent_of_forms f.linear g.linear B.linear ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [lin_sub, *, sub_zero, ne_eq, not_false_eq_true]
  obtain ⟨α, β, γ, e⟩ := exists_coords hli v
  have := congrArg B.linear e
  simp only [map_add, map_smul, lin_sub, Bp, Bq, Br, hv, sub_zero, smul_eq_mul, mul_zero, zero_add] at this
  have γ0 : γ = 0 := (mul_eq_zero.1 this.symm).resolve_right Bh
  exact ⟨α, β, by rw [e, γ0]; module⟩

/-- The distance from a plane. -/
theorem infDist_plane_le {p q r h y z : ℝ³} {B f g : ℝ³ →ᵃ[ℝ] ℝ} (Bp : B p = 0) (Bq : B q = 0) (Br : B r = 0) (Bh : B h ≠ 0)
    (gp : g p = 0) (gq : g q = 0) (gr : g r ≠ 0) (fp : f p = 0) (fq : f q ≠ 0) (hz : B z < 0) (hy : B y ≤ 0) (hyz : B z ≤ B y) :
    Metric.infDist y (affineSpan ℝ {p, q, r}) ≤ Metric.infDist z (affineSpan ℝ {p, q, r}) := by
  have mp : p ∈ affineSpan ℝ {p, q, r} := mem_affineSpan ℝ (by simp)
  have mq : q ∈ affineSpan ℝ {p, q, r} := mem_affineSpan ℝ (by simp)
  have mr : r ∈ affineSpan ℝ {p, q, r} := mem_affineSpan ℝ (by simp)
  refine infDist_le (s := B y / B z) mp ?_ (div_nonneg_of_nonpos hy hz.le) ((div_le_one_of_neg hz).2 hyz)
  obtain ⟨α, β, e⟩ := mem_direction_plane (v := y - p - (B y / B z) • (z - p)) Bp Bq Br Bh gp gq gr fp fq (by
    rw [map_sub, map_smul, lin_sub, lin_sub, Bp, smul_eq_mul, sub_zero, sub_zero, div_mul_cancel₀ _ hz.ne, sub_self])
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction mq mp))
    (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction mr mp))

/-- The distance from a line `py` in the plane `B = 0`. -/
theorem infDist_line_le {p q r h y z b : ℝ³} {B f g f' : ℝ³ →ᵃ[ℝ] ℝ} (Bp : B p = 0) (Bq : B q = 0) (Br : B r = 0) (Bh : B h ≠ 0)
    (gp : g p = 0) (gq : g q = 0) (gr : g r ≠ 0) (fp : f' p = 0) (fq : f' q ≠ 0) (hp : f p = 0) (hq : f q ≠ 0)
    (By : B y = 0) (fy : f y = 0) (hy : y ≠ p) (Bz : B z = 0) (Bb : B b = 0) (hz : f z < 0) (hb : f b ≤ 0) (hbz : f z ≤ f b) :
    Metric.infDist b line[ℝ, p, y] ≤ Metric.infDist z line[ℝ, p, y] := by
  have mp : p ∈ line[ℝ, p, y] := left_mem_affineSpan_pair ℝ p y
  have my : y ∈ line[ℝ, p, y] := right_mem_affineSpan_pair ℝ p y
  refine infDist_le (s := f b / f z) mp ?_ (div_nonneg_of_nonpos hb hz.le) ((div_le_one_of_neg hz).2 hbz)
  have e0 : f.linear (b - p - (f b / f z) • (z - p)) = 0 := by
    rw [map_sub, map_smul, lin_sub, lin_sub, hp, smul_eq_mul, sub_zero, sub_zero, div_mul_cancel₀ _ hz.ne, sub_self]
  obtain ⟨α, β, e⟩ := mem_direction_plane (v := b - p - (f b / f z) • (z - p)) Bp Bq Br Bh gp gq gr fp fq (by
    rw [map_sub, map_smul, lin_sub, lin_sub, Bp, Bz, Bb]; simp)
  obtain ⟨γ, δ, e'⟩ := mem_direction_plane (v := y - p) Bp Bq Br Bh gp gq gr fp fq (by rw [lin_sub, Bp, By, sub_zero])
  have e1 := congrArg f.linear e
  have e2 := congrArg f.linear e'
  simp only [e0, map_add, map_smul, lin_sub, hp, fy, sub_zero, smul_eq_mul] at e1 e2
  have δ0 : δ ≠ 0 := by
    rintro rfl
    have γ0 : γ = 0 := (mul_eq_zero.1 (by linarith : γ * f q = 0)).resolve_right hq
    rw [γ0] at e'
    exact hy (sub_eq_zero.1 (by rw [e']; module))
  have hα : α = β / δ * γ := by
    have : f q * (α * δ - β * γ) = 0 := by linear_combination -δ * e1 + β * e2
    have := (mul_eq_zero.1 this).resolve_left hq
    field_simp; linarith
  have : b - p - (f b / f z) • (z - p) = (β / δ) • (y - p) := by
    rw [e, e', hα, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ δ0]
  rw [this]
  exact Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction my mp)

/-! ### The tetrahedron with three caps -/

/-- The faces. -/
def tricappedFaces : Finset (Finset (Fin 7)) :=
  {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}}

variable {x : Fin 7 → ℝ³}

theorem face_nonpos {t : Finset (Fin 7)} {φ : ℝ³ →ᵃ[ℝ] ℝ} (h : IsFaceOf x t φ) : ∀ v ∈ univ.image x, φ v ≤ 0 := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 hv
  by_cases hi : i ∈ t
  exacts [((h i).1 hi).le, ((h i).2 hi).le]

/-- An affine function that is known at the hub and at a cap, at the shadow of the cap. -/
theorem shadow_eq {φ : ℝ³ →ᵃ[ℝ] ℝ} {h c y : ℝ³} (hc : c ∈ openSegment ℝ h y) (h0 : φ h = 0) : ∃ s : ℝ, 0 < s ∧ φ c = s * φ y := by
  obtain ⟨s', s, -, hs, hss, rfl⟩ := hc
  refine ⟨s, hs, ?_⟩
  have : s' • h + s • y = h + s • (y - h) := by obtain rfl : s' = 1 - s := by linarith
                                                module
  rw [this, apply_line, h0]; ring

theorem shadow_zero {φ : ℝ³ →ᵃ[ℝ] ℝ} {h c y : ℝ³} (hc : c ∈ openSegment ℝ h y) (h0 : φ h = 0) (h1 : φ c = 0) : φ y = 0 := by
  obtain ⟨s, hs, e⟩ := shadow_eq hc h0
  exact (mul_eq_zero.1 (e.symm.trans h1)).resolve_left hs.ne'

theorem shadow_neg {φ : ℝ³ →ᵃ[ℝ] ℝ} {h c y : ℝ³} (hc : c ∈ openSegment ℝ h y) (h0 : φ h = 0) (h1 : φ c < 0) : φ y < 0 := by
  obtain ⟨s, hs, e⟩ := shadow_eq hc h0
  rw [e] at h1
  exact neg_of_mul_neg_right h1 hs.le

/-- No cap is farther from the base than the hub. The cap is `c`, on the triangle `0 p q`, and `r` is the third corner of the base. -/
theorem cap_le (hF : ∀ t ∈ tricappedFaces, ∃ φ, IsFaceOf x t φ) (hR : ¬ IsLocallyRupert (univ.image x)) {c p q r : Fin 7}
    (hd : [0, c, p, q, r].Nodup) (h1 : {p, q, r} ∈ tricappedFaces) (h2 : {0, q, c} ∈ tricappedFaces) (h3 : {0, p, c} ∈ tricappedFaces)
    (h4 : {p, q, c} ∈ tricappedFaces) : ∃ B, IsFaceOf x {p, q, r} B ∧ B (x 0) ≤ B (x c) := by
  obtain ⟨B, hB⟩ := hF _ h1
  obtain ⟨g, hg⟩ := hF _ h2
  obtain ⟨h, hh⟩ := hF _ h3
  obtain ⟨k, hk⟩ := hF _ h4
  refine ⟨B, hB, not_lt.1 fun hlt => hR (triangularShadowIsLocallyRupert _
    (fartherCapHasTriangularShadow _ (x c) (x p) (x q) (x 0) B g h k ?_ ((hk _).1 (by simp)) ((hk _).1 (by simp)) ((hk _).1 (by simp)) ?_
      ((hg _).1 (by simp)) ((hh _).1 (by simp)) ((hk _).2 ?_) hlt))⟩
  all_goals simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  · refine ⟨mem_image_of_mem x (mem_univ _), mem_image_of_mem x (mem_univ _), mem_image_of_mem x (mem_univ _),
      fun v hv => ⟨face_nonpos hB v hv, face_nonpos hg v hv, face_nonpos hh v hv⟩, ⟨(hB _).2 ?_, (hB _).1 (by simp), (hB _).1 (by simp)⟩,
      ⟨(hg _).1 (by simp), (hg _).2 ?_, (hg _).1 (by simp)⟩, (hh _).1 (by simp), (hh _).1 (by simp), (hh _).2 ?_⟩ <;>
    · simp only [mem_insert, mem_singleton]; clear * - hd; tauto
  · intro v hv v1 v2 v3
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    refine (hk i).2 ?_
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => v2 (e ▸ rfl), fun e => v3 (e ▸ rfl), fun e => v1 (e ▸ rfl)⟩
  · simp only [mem_insert, mem_singleton]; clear * - hd; tauto

/-- The plane of the triangle `0 a b` at the cap `e`. -/
theorem exists_capPlane (hF : ∀ t ∈ tricappedFaces, ∃ φ, IsFaceOf x t φ) (hR : ¬ IsLocallyRupert (univ.image x)) {e a b : Fin 7}
    (h : (e, a, b) ∈ ({(4, 1, 2), (4, 2, 1), (5, 2, 3), (5, 3, 2), (6, 1, 3), (6, 3, 1)} : Finset (Fin 7 × Fin 7 × Fin 7))) :
    ∃ k : ℝ³ →ᵃ[ℝ] ℝ, k (x 0) = 0 ∧ k (x a) = 0 ∧ k (x b) = 0 ∧ 0 < k (x e) ∧ ∀ i, i ≠ 0 → i ≠ a → i ≠ b → i ≠ e → k (x i) < 0 := by
  have F : ∀ s t : Finset (Fin 7), s = t → s ∈ tricappedFaces → ∃ φ, IsFaceOf x t φ := fun s t e hs => e ▸ hF s hs
  have key : ∀ a b s₁ s₂ s₃, CapOpensInward x e 0 a b s₁ s₂ s₃ →
      ∃ k : ℝ³ →ᵃ[ℝ] ℝ, k (x 0) = 0 ∧ k (x a) = 0 ∧ k (x b) = 0 ∧ 0 < k (x e) ∧ ∀ i, i ≠ 0 → i ≠ a → i ≠ b → i ≠ e → k (x i) < 0 := by
    rintro a b _ _ _ ⟨-, -, -, k, -, -, -, hk, ke, -⟩
    exact ⟨k, (hk _).1 (by simp), (hk _).1 (by simp), (hk _).1 (by simp), ke, fun i h1 h2 h3 h4 => (hk i).2 (by simp [h1, h2, h3, h4])⟩
  have c4 := key 1 2 3 5 6
  have c5 := key 2 3 1 6 4
  have c6 := key 1 3 2 5 4
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
  have k4 : e = 4 → CapOpensInward x e 0 1 2 3 5 6 := by
    rintro rfl
    exact capOpensInward hR _ _ _ _ _ _ _ (by decide) (F {1, 2, 4} _ (by decide) (by decide)) (F {0, 2, 4} _ (by decide) (by decide))
      (F {0, 1, 4} _ (by decide) (by decide)) (F {1, 2, 3} _ (by decide) (by decide)) (F {0, 2, 5} _ (by decide) (by decide))
      (F {0, 1, 6} _ (by decide) (by decide))
  have k5 : e = 5 → CapOpensInward x e 0 2 3 1 6 4 := by
    rintro rfl
    exact capOpensInward hR _ _ _ _ _ _ _ (by decide) (F {2, 3, 5} _ (by decide) (by decide)) (F {0, 3, 5} _ (by decide) (by decide))
      (F {0, 2, 5} _ (by decide) (by decide)) (F {1, 2, 3} _ (by decide) (by decide)) (F {0, 3, 6} _ (by decide) (by decide))
      (F {0, 2, 4} _ (by decide) (by decide))
  have k6 : e = 6 → CapOpensInward x e 0 1 3 2 5 4 := by
    rintro rfl
    exact capOpensInward hR _ _ _ _ _ _ _ (by decide) (F {1, 3, 6} _ (by decide) (by decide)) (F {0, 3, 6} _ (by decide) (by decide))
      (F {0, 1, 6} _ (by decide) (by decide)) (F {1, 2, 3} _ (by decide) (by decide)) (F {0, 3, 5} _ (by decide) (by decide))
      (F {0, 1, 4} _ (by decide) (by decide))
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩
  · exact c4 (k4 h)
  · obtain ⟨k, h0, h1, h2, h3, h4⟩ := c4 (k4 h)
    exact ⟨k, h0, h2, h1, h3, fun i a b c d => h4 i a c b d⟩
  · exact c5 (k5 h)
  · obtain ⟨k, h0, h1, h2, h3, h4⟩ := c5 (k5 h)
    exact ⟨k, h0, h2, h1, h3, fun i a b c d => h4 i a c b d⟩
  · exact c6 (k6 h)
  · obtain ⟨k, h0, h1, h2, h3, h4⟩ := c6 (k6 h)
    exact ⟨k, h0, h2, h1, h3, fun i a b c d => h4 i a c b d⟩

/-- A corner `b` of the base is not farther from the side `a c'` of the hexagon than the shadow of the cap `d`. The caps next to `a` are `c` and `c₁`, and
`m` is the third corner of the base, `e` the cap at `a b`. -/
theorem corner_le (hF : ∀ t ∈ tricappedFaces, ∃ φ, IsFaceOf x t φ) (hR : ¬ IsLocallyRupert (univ.image x)) {a b m c c₁ d e : Fin 7}
    (hk : (e, a, b) ∈ ({(4, 1, 2), (4, 2, 1), (5, 2, 3), (5, 3, 2), (6, 1, 3), (6, 3, 1)} : Finset (Fin 7 × Fin 7 × Fin 7)))
    (h1 : {a, b, m} ∈ tricappedFaces) (h2 : {0, a, c} ∈ tricappedFaces) (h3 : {0, b, d} ∈ tricappedFaces) (h4 : {0, a, c₁} ∈ tricappedFaces)
    (n1 : 0 ∉ ({a, b, m} : Finset (Fin 7)) ∧ e ∉ ({a, b, m} : Finset (Fin 7)))
    (n2 : b ∉ ({0, a, c} : Finset (Fin 7)) ∧ d ∉ ({0, a, c} : Finset (Fin 7)))
    (n3 : a ∉ ({0, b, d} : Finset (Fin 7)) ∧ e ∉ ({0, b, d} : Finset (Fin 7)))
    (n4 : c ∉ ({0, a, c₁} : Finset (Fin 7))) (n5 : d ≠ 0 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ e)
    (h5 : {a, b, e} ∈ tricappedFaces) (n6 : m ∉ ({a, b, e} : Finset (Fin 7)))
    (n7 : e ∉ ({0, a, c} : Finset (Fin 7)) ∨ e = c)
    {y z : ℝ³} (hy : ∀ B : ℝ³ →ᵃ[ℝ] ℝ, IsFaceOf x {a, b, m} B → B y = 0) (hz : ∀ B : ℝ³ →ᵃ[ℝ] ℝ, IsFaceOf x {a, b, m} B → B z = 0)
    (sy : x c ∈ openSegment ℝ (x 0) y) (sz : x d ∈ openSegment ℝ (x 0) z) :
    Metric.infDist (x b) line[ℝ, x a, y] ≤ Metric.infDist z line[ℝ, x a, y] := by
  obtain ⟨B, hB⟩ := hF _ h1
  obtain ⟨f, hf⟩ := hF _ h2
  obtain ⟨g, hg⟩ := hF _ h3
  obtain ⟨φ, hφ⟩ := hF _ h4
  obtain ⟨ψ, hψ⟩ := hF _ h5
  obtain ⟨k, k0, ka, kb, ke, kn⟩ := exists_capPlane hF hR hk
  have f0 : f (x 0) = 0 := (hf _).1 (by simp)
  have fb : f (x b) < 0 := (hf _).2 n2.1
  have fz : f z < 0 := shadow_neg sz f0 ((hf _).2 n2.2)
  have main : f z ≤ f (x b) := by
    refine not_lt.1 fun hlt => hR ?_
    refine isLocallyRupert_of_farther (a := x e) (h := x 0) (p := x a) (q := x b) (z := z) (B := B) (g := g) (f := f) (k := k) ?_
      (mem_image_of_mem x (mem_univ _)) k0 ka kb ?_ ke ((hB _).2 n1.2) ((hg _).2 n3.2) ?_ (hz B hB)
      (shadow_zero sz ((hg _).1 (by simp)) ((hg _).1 (by simp))) (shadow_neg sz k0 (kn d n5.1 n5.2.1 n5.2.2.1 n5.2.2.2)) hlt
    · exact ⟨mem_image_of_mem x (mem_univ _), mem_image_of_mem x (mem_univ _), mem_image_of_mem x (mem_univ _),
        fun v hv => ⟨face_nonpos hB v hv, face_nonpos hg v hv, face_nonpos hf v hv⟩, ⟨(hB _).2 n1.1, (hB _).1 (by simp), (hB _).1 (by simp)⟩,
        ⟨(hg _).1 (by simp), (hg _).2 n3.1, (hg _).1 (by simp)⟩, f0, (hf _).1 (by simp), fb⟩
    · intro v hv v1 v2 v3 v4
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact kn i (fun e => v1 (e ▸ rfl)) (fun e => v2 (e ▸ rfl)) (fun e => v3 (e ▸ rfl)) (fun e => v4 (e ▸ rfl))
    · refine n7.imp (fun h => (hf _).2 h) fun h v hv kv => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      refine (hf i).2 fun hi => ?_
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · linarith
      · linarith
      · rw [← h] at kv; linarith
  have φy : φ y < 0 := shadow_neg sy ((hφ _).1 (by simp)) ((hφ _).2 n4)
  have φa : φ (x a) = 0 := (hφ _).1 (by simp)
  exact infDist_line_le (p := x a) (q := x b) (r := x m) (h := x 0) (B := B) (f := f) (g := ψ) (f' := f) ((hB _).1 (by simp)) ((hB _).1 (by simp))
    ((hB _).1 (by simp)) ((hB _).2 n1.1).ne ((hψ _).1 (by simp)) ((hψ _).1 (by simp)) ((hψ _).2 n6).ne ((hf _).1 (by simp)) fb.ne
    ((hf _).1 (by simp)) fb.ne (hy B hB) (shadow_zero sy f0 ((hf _).1 (by simp)))
    (fun h => by rw [h, φa] at φy; exact lt_irrefl _ φy) (hz B hB) ((hB _).1 (by simp)) fz fb.le main

/-- The base plane is `B = 0`. -/
theorem base_zero {B : ℝ³ →ᵃ[ℝ] ℝ} {p q r y : ℝ³} (hp : B p = 0) (hq : B q = 0) (hr : B r = 0) (hy : y ∈ affineSpan ℝ {p, q, r}) : B y = 0 := by
  have h : affineSpan ℝ {p, q, r} ≤ (affineSpan ℝ {(0 : ℝ)}).comap B := by
    rw [affineSpan_le]
    rintro v (rfl | rfl | rfl) <;> simp [*]
  simpa using h hy

theorem _root_.MinimalityExtra.tricappedNopertsSatisfy : TricappedNopertsSatisfy := by
  intro x hF hR
  replace hF : ∀ t ∈ tricappedFaces, ∃ φ, IsFaceOf x t φ := hF
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hF {0, 1, 4} (by decide)
    obtain ⟨g, hg⟩ := hF {1, 2, 4} (by decide)
    have : ∃ B, IsFaceOf x {1, 2, 3} B ∧ B (x 0) ≤ B (x c) := by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact cap_le hF hR (c := 4) (p := 1) (q := 2) (r := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      · have := cap_le hF hR (c := 5) (p := 2) (q := 3) (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
        rwa [show ({2, 3, 1} : Finset (Fin 7)) = {1, 2, 3} by decide] at this
      · have := cap_le hF hR (c := 6) (p := 1) (q := 3) (r := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
        rwa [show ({1, 3, 2} : Finset (Fin 7)) = {1, 2, 3} by decide] at this
    obtain ⟨B, hB, hle⟩ := this
    have B0 : B (x 0) < 0 := (hB _).2 (by decide)
    exact infDist_plane_le (B := B) (f := f) (g := g) (h := x 0) ((hB _).1 (by decide)) ((hB _).1 (by decide)) ((hB _).1 (by decide)) B0.ne
      ((hg _).1 (by decide)) ((hg _).1 (by decide)) ((hg _).2 (by decide)).ne ((hf _).1 (by decide)) ((hf _).2 (by decide)).ne B0
      (face_nonpos hB _ (mem_image_of_mem x (mem_univ _))) hle
  · have hb : ∀ {y}, y ∈ affineSpan ℝ {x 1, x 2, x 3} → ∀ t : Finset (Fin 7), t = {1, 2, 3} → ∀ B : ℝ³ →ᵃ[ℝ] ℝ, IsFaceOf x t B → B y = 0 := by
      rintro y hy _ rfl B hB
      exact base_zero ((hB _).1 (by decide)) ((hB _).1 (by decide)) ((hB _).1 (by decide)) hy
    have self : ∀ (a : Fin 7) (y z : ℝ³), Metric.infDist (x a) line[ℝ, x a, y] ≤ Metric.infDist z line[ℝ, x a, y] := fun a y z => by
      rw [Metric.infDist_zero_of_mem (left_mem_affineSpan_pair ℝ (x a) y)]; exact Metric.infDist_nonneg
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> intro y hy z hz sy sz b hb' <;> simp only [mem_insert, mem_singleton] at hb' <;>
      rcases hb' with rfl | rfl | rfl
    · exact self ..
    · exact corner_le hF hR (m := 3) (c₁ := 6) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 2) (c₁ := 6) (e := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact self ..
    · exact corner_le hF hR (m := 3) (c₁ := 4) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 2) (c₁ := 4) (e := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 3) (c₁ := 5) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact self ..
    · exact corner_le hF hR (m := 1) (c₁ := 5) (e := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 3) (c₁ := 4) (e := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact self ..
    · exact corner_le hF hR (m := 1) (c₁ := 4) (e := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 2) (c₁ := 6) (e := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 1) (c₁ := 6) (e := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact self ..
    · exact corner_le hF hR (m := 2) (c₁ := 5) (e := 6) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact corner_le hF hR (m := 1) (c₁ := 5) (e := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (hb hy _ (by decide)) (hb hz _ (by decide)) sy sz
    · exact self ..

/-! ### Angles at a vertex of degree 3 -/

/-- Positive weights give a point in the relative interior. -/
theorem mem_interior4 {c p q r x : ℝ³} (m₀ m₁ m₂ m₃ : ℝ) (h0 : 0 < m₀) (h1 : 0 < m₁) (h2 : 0 < m₂) (h3 : 0 < m₃) (hm : m₀ + m₁ + m₂ + m₃ = 1)
    (e : x = m₀ • c + m₁ • p + m₂ • q + m₃ • r) : x ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) :=
  e ▸ mem_intrinsicInterior_four h0 h1 h2 h3 hm

/-- Coordinates at the vertex `c` of degree 3, along its edges. -/
theorem corner_coords {c d p r v : ℝ³} {l m n : ℝ³ →ᵃ[ℝ] ℝ} (hl : l c = 0 ∧ l d = 0 ∧ l p = 0 ∧ l r < 0) (hm : m c = 0 ∧ m d = 0 ∧ m r = 0 ∧ m p < 0)
    (hn : n c = 0 ∧ n p = 0 ∧ n r = 0 ∧ n d < 0) (lv : l v < 0) (mv : m v < 0) (nv : n v < 0) :
    ∃ a b g : ℝ, 0 < a ∧ 0 < b ∧ 0 < g ∧ v = c + a • (p - c) + b • (r - c) + g • (d - c) := by
  obtain ⟨l1, l2, l3, l4⟩ := hl
  obtain ⟨m1, m2, m3, m4⟩ := hm
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have hli : LinearIndependent ℝ ![p - c, r - c, d - c] := by
    refine linearIndependent_of_forms m.linear l.linear n.linear ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [lin_sub] <;> linarith
  obtain ⟨a, b, g, e⟩ := exists_coords hli (v - c)
  have el := congrArg l.linear e
  have em := congrArg m.linear e
  have en := congrArg n.linear e
  simp only [map_add, map_smul, lin_sub, smul_eq_mul, l1, l2, l3, m1, m2, m3, n1, n2, n3, sub_zero, mul_zero, zero_add, add_zero] at el em en
  exact ⟨a, b, g, pos_of_mul_neg_left (em ▸ mv) m4.le, pos_of_mul_neg_left (el ▸ lv) l4.le, pos_of_mul_neg_left (en ▸ nv) n4.le,
    by linear_combination (norm := module) e⟩

theorem _root_.MinimalityExtra.degreeThreeVertexWithQuadrilateralShadowIsLocallyRupert : DegreeThreeVertexWithQuadrilateralShadowIsLocallyRupert := by
  intro V c d p q r l m n hc hd hp hq hr ⟨l1, l2, l3, l4, l5⟩ ⟨m1, m2, m3, m4, m5⟩ ⟨n1, n2, n3, n4, n5⟩ hV hang
  obtain ⟨a, b, g, a0, b0, g0, eq⟩ := corner_coords ⟨l1, l2, l3, l5⟩ ⟨m1, m2, m3, m4⟩ ⟨n1, n2, n3, n4⟩ l4 m5 n5
  have hli : LinearIndependent ℝ ![p - c, r - c, d - c] := by
    refine linearIndependent_of_forms m.linear l.linear n.linear ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [lin_sub] <;> linarith
  have hD := EdgeShadow.det3_ne_zero_of_linearIndependent hli
  rcases lt_or_ge (a + b) 1 with hab | hab
  · -- the shadow is a triangle
    refine triangularCornerIsLocallyRupert V c d p r hc hp hr (affineIndependent_of_det3 hD) fun v hv v1 v2 v3 => ?_
    by_cases vd : v = d
    · exact .inr (.inl ⟨1, one_pos, .inl (.inl (by rw [vd]; simp))⟩)
    have tri : ∀ {y : ℝ³} (m₀ m₁ m₃ : ℝ), 0 < m₀ → 0 < m₁ → 0 < m₃ → m₀ + m₁ + m₃ = 1 → y = m₀ • c + m₁ • p + m₃ • r →
        y ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, r}) := by
      intro y m₀ m₁ m₃ h0 h1 h3 hm e
      have := mem_interior4 (c := c) (p := p) (q := p) (r := r) m₀ (m₁ / 2) (m₁ / 2) m₃ h0 (by positivity) (by positivity) h3 (by linarith)
        (e.trans (by module))
      simpa using this
    left
    by_cases vq : v = q
    · exact ⟨-g, tri (1 - a - b) a b (by linarith) a0 b0 (by ring) (by rw [vq, eq]; module)⟩
    obtain ⟨t, ht⟩ := hV v hv v1 vd v2 vq v3
    obtain ⟨w₀, w₁, w₂, w₃, h0, h1, h2, h3, hw, e⟩ := pos_weights4 ht
    have k0 : 0 < w₂ * (1 - a - b) := mul_pos h2 (by linarith)
    refine ⟨t - w₂ * g, tri (w₀ + w₂ * (1 - a - b)) (w₁ + w₂ * a) (w₃ + w₂ * b) (by positivity) (by positivity) (by positivity) (by linear_combination hw) ?_⟩
    have : v = w₀ • c + w₁ • p + w₂ • q + w₃ • r - t • (d - c) := by rw [← e]; module
    rw [this, eq]; module
  · -- turn the view a little, toward the middle of `pr`
    have hW : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ V, v ≠ c → v ≠ d → v ≠ p → v ≠ q → v ≠ r →
        ∃ t : ℝ, v + t • (d - ε • (p + r - (2 : ℝ) • c) - c) ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
      refine (Finset.eventually_all V).2 fun v hv => ?_
      by_cases hv' : v ≠ c ∧ v ≠ d ∧ v ≠ p ∧ v ≠ q ∧ v ≠ r
      swap
      · exact Eventually.of_forall fun ε v1 v2 v3 v4 v5 => absurd ⟨v1, v2, v3, v4, v5⟩ hv'
      obtain ⟨t, ht⟩ := hV v hv hv'.1 hv'.2.1 hv'.2.2.1 hv'.2.2.2.1 hv'.2.2.2.2
      obtain ⟨w₀, w₁, w₂, w₃, h0, h1, h2, h3, hw, e⟩ := pos_weights4 ht
      have lim : ∀ w s : ℝ, 0 < w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < w + ε * s := fun w s hw => by
        have : Continuous fun ε : ℝ => w + ε * s := by fun_prop
        exact nhdsWithin_le_nhds (this.continuousAt.eventually_const_lt (by simpa using hw))
      filter_upwards [lim w₀ (2 * t) h0, lim w₁ (-t) h1, lim w₃ (-t) h3] with ε k0 k1 k3 _ _ _ _ _
      refine ⟨t, mem_interior4 (w₀ + ε * (2 * t)) (w₁ + ε * -t) w₂ (w₃ + ε * -t) k0 k1 h2 k3 (by linear_combination hw) ?_⟩
      linear_combination (norm := module) e
    have hA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪p - c, d - ε • (p + r - (2 : ℝ) • c) - c⟫ ∨ 0 < ⟪r - c, d - ε • (p + r - (2 : ℝ) • c) - c⟫ := by
      have lim : ∀ y : ℝ³, 0 < ⟪y, d - c⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪y, d - ε • (p + r - (2 : ℝ) • c) - c⟫ := fun y hy => by
        have : Continuous fun ε : ℝ => ⟪y, d - ε • (p + r - (2 : ℝ) • c) - c⟫ := by fun_prop
        exact nhdsWithin_le_nhds (this.continuousAt.eventually_const_lt (by simpa using hy))
      rcases hang with h | h
      · exact (lim _ h).mono fun _ => .inl
      · exact (lim _ h).mono fun _ => .inr
    have hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 4 := nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
    obtain ⟨ε, ⟨⟨hW, hA⟩, hS⟩, ε0⟩ := (((hW.and hA).and hS).and self_mem_nhdsWithin).exists
    replace ε0 : 0 < ε := ε0
    have S1 : 1 < a + b + 2 * (g * ε) := by linarith [mul_pos g0 ε0]
    set S := a + b + 2 * (g * ε) with hSdef
    have S0 : 0 < S := by linarith
    refine acuteCornerIsLocallyRupert V c (d - ε • (p + r - (2 : ℝ) • c)) p q r hc hp hq hr (affineIndependent_of_det3 ?_) ?_ (fun v hv v1 v2 v3 v4 => ?_) hA
    · have : det3 (p - c) (r - c) (d - ε • (p + r - (2 : ℝ) • c) - c) = det3 (p - c) (r - c) (d - c) := by
        simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      rwa [this]
    · refine ⟨(1 - 1 / S) • c + (1 / S) • q, ⟨1 - 1 / S, 1 / S, sub_pos.2 ((div_lt_one S0).2 S1), by positivity, by ring, rfl⟩, g / S, by positivity,
        (a + g * ε) / S, (b + g * ε) / S, by positivity, by positivity, by field_simp; rw [hSdef]; ring, ?_⟩
      rw [eq, ← smul_right_inj S0.ne']
      simp only [smul_add, smul_sub, smul_smul]
      have e1 : S * (1 - 1 / S) = S - 1 := by field_simp
      have e2 : S * (1 / S) = 1 := by field_simp
      have e3 : S * (g / S) = g := by field_simp
      have e4 : S * ((a + g * ε) / S) = a + g * ε := by field_simp
      have e5 : S * ((b + g * ε) / S) = b + g * ε := by field_simp
      simp only [← mul_assoc, e1, e2, e3, e4, e5]
      rw [hSdef]; module
    · by_cases vd : v = d
      · -- `d` is now strictly inside
        left
        set δ := ε / (1 + S) with hδ
        have δ0 : 0 < δ := by positivity
        have δS : δ * (1 + S) = ε := by rw [hδ]; field_simp
        have k1 := mul_pos δ0 a0
        have k2 := mul_pos δ0 b0
        have k3 := mul_pos δ0 (mul_pos g0 ε0)
        have k4 : δ + δ * a + δ * b + 2 * (δ * (g * ε)) = ε := by linear_combination δS - δ * hSdef
        refine ⟨δ * g - 1, mem_interior4 (1 - δ - 2 * ε + δ * S) (ε - δ * (a + g * ε)) δ (ε - δ * (b + g * ε)) ?_ ?_ δ0 ?_ (by rw [hSdef]; ring) ?_⟩
        · linarith [mul_pos δ0 S0]
        · linarith
        · linarith
        · rw [vd, eq, hSdef]; module
      · exact .inl (hW v hv v1 vd v2 v3 v4)

theorem _root_.MinimalityExtra.anglesAtCapsOfTricappedNoperts : AnglesAtCapsOfTricappedNoperts := by
  intro x hF hR hS
  replace hF : ∀ t ∈ tricappedFaces, ∃ φ, IsFaceOf x t φ := hF
  have key : ∀ c d p r : Fin 7, {c, d, p} ∈ tricappedFaces → {c, d, r} ∈ tricappedFaces → {c, p, r} ∈ tricappedFaces → [c, d, p, r].Nodup →
      (∃ q ∉ ({c, d, p, r} : Finset (Fin 7)), ∀ i ∉ ({c, d, p, q, r} : Finset (Fin 7)),
        ∃ t : ℝ, x i + t • (x d - x c) ∈ intrinsicInterior ℝ (convexHull ℝ {x c, x p, x q, x r})) →
      Real.pi / 2 ≤ ∠ (x p) (x c) (x d) ∧ Real.pi / 2 ≤ ∠ (x r) (x c) (x d) := by
    intro c d p r h1 h2 h3 hd ⟨q, hq, hi⟩
    obtain ⟨l, hl⟩ := hF _ h1
    obtain ⟨m, hm⟩ := hF _ h2
    obtain ⟨n, hn⟩ := hF _ h3
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    simp only [mem_insert, mem_singleton, not_or] at hq
    have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
    have no : ¬ (0 < ⟪x p - x c, x d - x c⟫ ∨ 0 < ⟪x r - x c, x d - x c⟫) := by
      refine fun hang => hR (degreeThreeVertexWithQuadrilateralShadowIsLocallyRupert _ (x c) (x d) (x p) (x q) (x r) l m n (mem _) (mem _) (mem _) (mem _) (mem _)
        ⟨(hl _).1 (by simp), (hl _).1 (by simp), (hl _).1 (by simp), (hl _).2 ?_, (hl _).2 ?_⟩
        ⟨(hm _).1 (by simp), (hm _).1 (by simp), (hm _).1 (by simp), (hm _).2 ?_, (hm _).2 ?_⟩
        ⟨(hn _).1 (by simp), (hn _).1 (by simp), (hn _).1 (by simp), (hn _).2 ?_, (hn _).2 ?_⟩ ?_ hang)
      any_goals (simp only [mem_insert, mem_singleton]; clear * - hd hq hang; tauto)
      intro v hv v1 v2 v3 v4 v5
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      refine hi i ?_
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => v1 (e ▸ rfl), fun e => v2 (e ▸ rfl), fun e => v3 (e ▸ rfl), fun e => v4 (e ▸ rfl), fun e => v5 (e ▸ rfl)⟩
    rw [not_or, not_lt, not_lt] at no
    have ang : ∀ i, ⟪x i - x c, x d - x c⟫ ≤ 0 → Real.pi / 2 ≤ ∠ (x i) (x c) (x d) := by
      intro i h
      rw [EuclideanGeometry.angle, InnerProductGeometry.angle, vsub_eq_sub, vsub_eq_sub, ← not_lt, Real.arccos_lt_pi_div_two, not_lt]
      exact div_nonpos_of_nonpos_of_nonneg h (by positivity)
    exact ⟨ang p no.1, ang r no.2⟩
  have a1 := key 4 1 0 2 (by decide) (by decide) (by decide) (by decide) (hS (4, 1, 0, 2) (by decide))
  have a2 := key 4 2 0 1 (by decide) (by decide) (by decide) (by decide) (hS (4, 2, 0, 1) (by decide))
  have a3 := key 5 2 0 3 (by decide) (by decide) (by decide) (by decide) (hS (5, 2, 0, 3) (by decide))
  have a4 := key 5 3 0 2 (by decide) (by decide) (by decide) (by decide) (hS (5, 3, 0, 2) (by decide))
  have a5 := key 6 1 0 3 (by decide) (by decide) (by decide) (by decide) (hS (6, 1, 0, 3) (by decide))
  have a6 := key 6 3 0 1 (by decide) (by decide) (by decide) (by decide) (hS (6, 3, 0, 1) (by decide))
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a1.1, a2.1, a2.2, a3.1, a4.1, a4.2, a5.1, a6.1, a6.2]

end Minimality.TricappedNoperts
