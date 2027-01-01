module

public import MinimalityExtra
public import MinimalityExtra.LocallyRupert
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.EdgeShadow
public import Minimality.Oct9Gale
public import Minimality.UnimodalCert
public import Minimality.Planes
public import MinimalityExtra.CappedOctahedron.Statements1

@[expose] public section

/-!
# The three planes around a triangle

The proofs of the statements in the section `NeighborPlanes` of `MinimalityExtra.lean`.

The affine functions `f`, `g`, `h` vanish on the planes at the sides `yz`, `zx`, `xy` of a triangle, and `k` on its own
plane. On this plane `f / f x`, `g / g y`, `h / h z` are the barycentric coordinates. So a point of the plane at which
`f`, `g`, `h` are negative is strictly inside the triangle (`Frame.exists_weights`).

Let `u` be a direction in which `f`, `g`, `h` all decrease. Follow the line through `v` in the direction `u`
to the plane of the triangle. If this goes forward, and `f`, `g`, `h` are at most 0 at `v`, then they are
negative at the end (`Frame.hits`). So all vertices on one side of the plane are hidden behind the triangle: the
side `k < 0` if `k` increases along `u`, and the side `k > 0` if it decreases. If the three planes meet at `w`, then
the first case is `k w < 0` and the second is `0 < k w`. If they have a common direction, there may be no such `u`.
-/

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra.SidePlanes

open Minimality (det3_expand)

theorem lin_sub (f : ℝ³ →ᵃ[ℝ] ℝ) (a b : ℝ³) : f.linear (a - b) = f a - f b := by
  simpa using f.linear_apply_vsub a b

theorem apply_add_smul (f : ℝ³ →ᵃ[ℝ] ℝ) (v u : ℝ³) (t : ℝ) : f (v + t • u) = f v + t * f.linear u := by
  have := f.map_vadd v (t • u)
  simp only [vadd_eq_add, map_smul, smul_eq_mul] at this
  rw [add_comm v, this, add_comm]

theorem det3_eq (a b c : ℝ³) : det3 a b c = Minimality.det3 a b c := by
  simp only [det3, Minimality.det3, Minimality.cross, PiLp.inner_apply]
  simp [Fin.sum_univ_three]
  ring

theorem cross_eq (a b : ℝ³) : cross a b = Minimality.cross a b := rfl

theorem tiltCert_iff (V : Finset ℝ³) (u ω τ v : ℝ³) : TiltCert V u ω τ v ↔ Minimality.TiltCert V u ω τ v := by
  simp only [TiltCert, Minimality.TiltCert, det3_eq, cross_eq]

theorem ne_zero_of_tiltCert {V : Finset ℝ³} {u ω τ v : ℝ³} (h : Minimality.TiltCert V u ω τ v) : u ≠ 0 := by
  rintro rfl
  rcases h with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ <;> simp [Minimality.det3] at h

/-- Coordinates with respect to three independent vectors. -/
theorem exists_coords {A B C : ℝ³} (h : LinearIndependent ℝ ![A, B, C]) (v : ℝ³) :
    ∃ r s t : ℝ, v = r • A + s • B + t • C := by
  have hD : Minimality.det3 A B C ≠ 0 := Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent h
  refine ⟨(Minimality.det3 A B C)⁻¹ * Minimality.det3 v B C, (Minimality.det3 A B C)⁻¹ * Minimality.det3 A v C,
    (Minimality.det3 A B C)⁻¹ * Minimality.det3 A B v, ?_⟩
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← Minimality.cramer A B C v, smul_smul,
    inv_mul_cancel₀ hD, one_smul]

/-- Three vectors are independent if three linear forms have a triangular matrix on them. -/
theorem linearIndependent_of_forms {A B C : ℝ³} (F G K : ℝ³ →ₗ[ℝ] ℝ) (kA : K A = 0) (kB : K B = 0)
    (kC : K C ≠ 0) (gA : G A = 0) (gB : G B ≠ 0) (fA : F A ≠ 0) : LinearIndependent ℝ ![A, B, C] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have e1 := congrArg K hc
  simp only [map_add, map_smul, smul_eq_mul, kA, kB, map_zero, mul_zero, zero_add, mul_eq_zero, kC, or_false] at e1
  have e2 := congrArg G hc
  simp only [map_add, map_smul, smul_eq_mul, gA, e1, map_zero, mul_zero, zero_add, zero_mul, add_zero, mul_eq_zero, gB,
    or_false] at e2
  have e3 := congrArg F hc
  simp only [map_add, map_smul, smul_eq_mul, e1, e2, map_zero, zero_mul, add_zero, mul_eq_zero, fA, or_false] at e3
  intro i
  fin_cases i <;> assumption

/-- The planes at the sides of a triangle, and the plane of the triangle. -/
structure Frame (x y z : ℝ³) (f g h k : ℝ³ →ᵃ[ℝ] ℝ) : Prop where
  fx : f x < 0
  fy : f y = 0
  fz : f z = 0
  gx : g x = 0
  gy : g y < 0
  gz : g z = 0
  hx : h x = 0
  hy : h y = 0
  hz : h z < 0
  kx : k x = 0
  ky : k y = 0
  kz : k z = 0

theorem frame {V : Finset ℝ³} {x y z : ℝ³} {f g h k : ℝ³ →ᵃ[ℝ] ℝ} (H : AreSidePlanes V x y z f g h)
    (kx : k x = 0) (ky : k y = 0) (kz : k z = 0) : Frame x y z f g h k := by
  obtain ⟨-, -, -, -, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := H
  exact ⟨a1, a2, a3, b1, b2, b3, c1, c2, c3, kx, ky, kz⟩

variable {x y z : ℝ³} {f g h k : ℝ³ →ᵃ[ℝ] ℝ}

theorem Frame.linearIndependent (F : Frame x y z f g h k) {u : ℝ³} (hu : k.linear u ≠ 0) :
    LinearIndependent ℝ ![y - x, z - x, u] := by
  refine linearIndependent_of_forms g.linear h.linear k.linear ?_ ?_ hu ?_ ?_ ?_ <;> rw [lin_sub]
  · rw [F.kx, F.ky, sub_zero]
  · rw [F.kx, F.kz, sub_zero]
  · rw [F.hx, F.hy, sub_zero]
  · rw [F.hx, sub_zero]; exact F.hz.ne
  · rw [F.gx, sub_zero]; exact F.gy.ne

theorem Frame.det3_ne_zero (F : Frame x y z f g h k) {u : ℝ³} (hu : k.linear u ≠ 0) :
    Minimality.det3 (y - x) (z - x) u ≠ 0 :=
  Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent (F.linearIndependent hu)

/-- The barycentric coordinates of a point in the plane of the triangle. -/
theorem Frame.exists_coords (F : Frame x y z f g h k) {u : ℝ³} (hu : k.linear u ≠ 0) {p : ℝ³} (hp : k p = 0) :
    ∃ α β γ : ℝ, α + β + γ = 1 ∧ p = α • x + β • y + γ • z ∧ f p = α * f x ∧ g p = β * g y ∧ h p = γ * h z := by
  obtain ⟨s, t, r, e⟩ := SidePlanes.exists_coords (F.linearIndependent hu) (p - x)
  have key : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ p - φ x = s * (φ y - φ x) + t * (φ z - φ x) + r * φ.linear u := by
    intro φ
    rw [← lin_sub, e]
    simp only [map_add, map_smul, smul_eq_mul, lin_sub]
  have hr : r = 0 := by
    have := key k
    rw [hp, F.kx, F.ky, F.kz] at this
    simpa [hu] using this.symm
  subst hr
  refine ⟨1 - s - t, s, t, by ring, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := module) e
  · have := key f; rw [F.fy, F.fz] at this; linear_combination this
  · have := key g; rw [F.gx, F.gz] at this; linear_combination this
  · have := key h; rw [F.hx, F.hy] at this; linear_combination this

/-- A point of the plane at which `f`, `g`, `h` are negative is strictly inside the triangle. -/
theorem Frame.exists_weights (F : Frame x y z f g h k) {u : ℝ³} (hu : k.linear u ≠ 0) {p : ℝ³} (hp : k p = 0)
    (fp : f p < 0) (gp : g p < 0) (hp' : h p < 0) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ p = α • x + β • y + γ • z := by
  obtain ⟨α, β, γ, h1, e, e1, e2, e3⟩ := F.exists_coords hu hp
  refine ⟨α, β, γ, ?_, ?_, ?_, h1, e⟩
  · exact pos_of_mul_neg_left (e1 ▸ fp) F.fx.le
  · exact pos_of_mul_neg_left (e2 ▸ gp) F.gy.le
  · exact pos_of_mul_neg_left (e3 ▸ hp') F.hz.le

/-- The common point of the three planes is not in the plane of the triangle. -/
theorem Frame.apex_ne (F : Frame x y z f g h k) {u : ℝ³} (hu : k.linear u ≠ 0) {w : ℝ³} (fw : f w = 0)
    (gw : g w = 0) (hw : h w = 0) : k w ≠ 0 := by
  intro kw
  obtain ⟨α, β, γ, h1, -, e1, e2, e3⟩ := F.exists_coords hu kw
  rw [fw] at e1; rw [gw] at e2; rw [hw] at e3
  have a0 := (mul_eq_zero.1 e1.symm).resolve_right F.fx.ne
  have b0 := (mul_eq_zero.1 e2.symm).resolve_right F.gy.ne
  have c0 := (mul_eq_zero.1 e3.symm).resolve_right F.hz.ne
  rw [a0, b0, c0] at h1
  norm_num at h1

/-- **The line through `v` in the direction `u` hits the triangle.** -/
theorem Frame.hits (F : Frame x y z f g h k) {u v : ℝ³} (fu : f.linear u < 0) (gu : g.linear u < 0)
    (hu : h.linear u < 0) (fv : f v ≤ 0) (gv : g v ≤ 0) (hv : h v ≤ 0) (hk : k v * k.linear u < 0) :
    ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ v + t • u = α • x + β • y + γ • z := by
  have ku : k.linear u ≠ 0 := by rintro h0; simp [h0] at hk
  have ht : 0 < -k v / k.linear u := by
    have : -k v / k.linear u = -(k v * k.linear u) / k.linear u ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  refine ⟨-k v / k.linear u, F.exists_weights ku ?_ ?_ ?_ ?_⟩ <;> rw [apply_add_smul]
  · field_simp; ring
  · linarith [mul_neg_of_pos_of_neg ht fu]
  · linarith [mul_neg_of_pos_of_neg ht gu]
  · linarith [mul_neg_of_pos_of_neg ht hu]

/-- The triangular shadow, without the common point of the planes: There is a direction in which `f`, `g`, `h`
decrease and `k` increases. -/
theorem hasTriangularShadow_of_direction {V : Finset ℝ³} (H : AreSidePlanes V x y z f g h) (kx : k x = 0)
    (ky : k y = 0) (kz : k z = 0) (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → k v < 0) {u : ℝ³} (fu : f.linear u < 0)
    (gu : g.linear u < 0) (hu : h.linear u < 0) (ku : 0 < k.linear u) : HasTriangularShadow V := by
  have F := frame H kx ky kz
  refine Minimality.TriangularShadow.hasTriangularShadow_of_weights H.1 H.2.1 H.2.2.1 (F.det3_ne_zero ku.ne')
    fun v hv vx vy vz => ?_
  obtain ⟨a1, a2, a3⟩ := H.2.2.2.1 v hv
  exact F.hits fu gu hu a1 a2 a3 (mul_neg_of_neg_of_pos (hV v hv vx vy vz) ku)

theorem _root_.MinimalityExtra.faceSidePlanesMeetHasTriangularShadow : FaceSidePlanesMeetHasTriangularShadow := by
  intro V x y z w f g h k H kx ky kz hV fw gw hw kw
  have F := frame H kx ky kz
  refine hasTriangularShadow_of_direction (u := (x - w) + (y - w) + (z - w)) H kx ky kz hV ?_ ?_ ?_ ?_ <;>
    simp only [map_add, lin_sub]
  · linarith [F.fx, F.fy, F.fz]
  · linarith [F.gx, F.gy, F.gz]
  · linarith [F.hx, F.hy, F.hz]
  · linarith

theorem _root_.MinimalityExtra.capSidePlanesMeetHasTriangularShadow : CapSidePlanesMeetHasTriangularShadow := by
  intro V a x y z w f g h k H kx ky kz hV ka fa ga ha fw gw hw kw
  have F := frame H kx ky kz
  have ku : k.linear (a - w) = k a - k w := lin_sub ..
  have fu : f.linear (a - w) = f a := by rw [lin_sub, fw, sub_zero]
  have gu : g.linear (a - w) = g a := by rw [lin_sub, gw, sub_zero]
  have hu : h.linear (a - w) = h a := by rw [lin_sub, hw, sub_zero]
  have kp : 0 < k a - k w := by linarith
  refine Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := a - w) H.1 H.2.1 H.2.2.1
    (F.det3_ne_zero (ku ▸ kp.ne')) fun v hv vx vy vz => ?_
  by_cases va : v = a
  · subst va
    have h1 : 1 + -k v / (k v - k w) = -k w / (k v - k w) := by field_simp; ring
    have h2 : 0 < 1 + -k v / (k v - k w) := by rw [h1]; exact div_pos (by linarith) kp
    refine ⟨-k v / (k v - k w), F.exists_weights (ku ▸ kp.ne') ?_ ?_ ?_ ?_⟩ <;> rw [apply_add_smul]
    · rw [ku]; field_simp; ring
    · rw [fu]; linarith [mul_neg_of_pos_of_neg h2 fa]
    · rw [gu]; linarith [mul_neg_of_pos_of_neg h2 ga]
    · rw [hu]; linarith [mul_neg_of_pos_of_neg h2 ha]
  · obtain ⟨a1, a2, a3⟩ := H.2.2.2.1 v hv
    exact F.hits (fu ▸ fa) (gu ▸ ga) (hu ▸ ha) a1 a2 a3
      (mul_neg_of_neg_of_pos (hV v hv vx vy vz va) (ku ▸ kp))

/-- A point that projects strictly into a triangle of `V` has a `TiltCert` for every motion. -/
theorem tiltCert_of_weights {V : Finset ℝ³} {a u : ℝ³} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hD : Minimality.det3 (y - x) (z - x) u ≠ 0) {t α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h1 : α + β + γ = 1) (e : a + t • u = α • x + β • y + γ • z) (ω τ : ℝ³) :
    Minimality.TiltCert V u ω τ a := by
  obtain rfl : α = 1 - β - γ := by linarith
  obtain rfl : a = (1 - β - γ) • x + β • y + γ • z - t • u := by rw [← e]; abel
  set D := Minimality.det3 (y - x) (z - x) u with hDdef
  rcases lt_or_gt_of_ne hD with h0 | h0
  · refine Or.inr ⟨x, hx, z, hz, y, hy, ?_, ?_, ?_, ?_⟩
    · have : Minimality.det3 (z - x) (y - x) u = -D := by rw [hDdef]; simp only [det3_expand]; ring
      rw [this]; linarith
    · refine lt_of_lt_of_eq (mul_pos hβ (neg_pos.2 h0)) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine lt_of_lt_of_eq (mul_pos hα (neg_pos.2 h0)) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine lt_of_lt_of_eq (mul_pos hγ (neg_pos.2 h0)) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine Or.inr ⟨x, hx, y, hy, z, hz, h0, ?_, ?_, ?_⟩
    · refine lt_of_lt_of_eq (mul_pos hγ h0) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine lt_of_lt_of_eq (mul_pos hα h0) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · refine lt_of_lt_of_eq (mul_pos hβ h0) ?_
      rw [hDdef]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The hidden cap, without the common point of the planes: `f`, `g`, `h` and `k` all decrease along `u`. -/
theorem freeAt_of_direction {V : Finset ℝ³} {a u : ℝ³} (ha : a ∈ V) (H : AreSidePlanes V x y z f g h)
    (kx : k x = 0) (ky : k y = 0) (kz : k z = 0) (ka : 0 < k a) (fu : f.linear u < 0) (gu : g.linear u < 0)
    (hu : h.linear u < 0) (ku : k.linear u < 0) (hfree : FreeAt (V.erase a) u) : FreeAt V u := by
  have F := frame H kx ky kz
  obtain ⟨ω, τ, hc⟩ := hfree
  refine ⟨ω, τ, fun v hv => ?_⟩
  by_cases va : v = a
  · subst va
    obtain ⟨a1, a2, a3⟩ := H.2.2.2.1 v hv
    obtain ⟨t, α, β, γ, hα, hβ, hγ, h1, e⟩ := F.hits fu gu hu a1 a2 a3 (mul_neg_of_pos_of_neg ka ku)
    exact (tiltCert_iff ..).2 <| tiltCert_of_weights H.1 H.2.1 H.2.2.1 (F.det3_ne_zero ku.ne) hα hβ hγ h1 e ω τ
  · exact (tiltCert_iff ..).2 <| ((tiltCert_iff ..).1 (hc v (mem_erase.2 ⟨va, hv⟩))).mono (erase_subset a V)

theorem isLocallyRupert_of_freeAt {V : Finset ℝ³} {u : ℝ³} (hu : u ≠ 0) (h : FreeAt V u) : IsLocallyRupert V := by
  obtain ⟨ω, τ, hc⟩ := h
  exact (Minimality.hasInwardMotion_of_tiltCert V u hu ω τ fun v hv => (tiltCert_iff ..).1 (hc v hv)).isLocallyRupert

theorem _root_.MinimalityExtra.capIsHidden : CapIsHidden := by
  rintro V a x y z w u f g h k ha H kx ky kz ka fw gw hw kw ⟨p, q, r, hp, hq, hr, rfl⟩ hfree
  have F := frame H kx ky kz
  have ku : k.linear (p • (x - w) + q • (y - w) + r • (z - w)) < 0 := by
    simp only [map_add, map_smul, smul_eq_mul, lin_sub, kx, ky, kz]
    nlinarith [mul_pos hp kw, mul_pos hq kw, mul_pos hr kw]
  have key := freeAt_of_direction ha H kx ky kz ka ?_ ?_ ?_ ku hfree
  · refine ⟨key, isLocallyRupert_of_freeAt ?_ key⟩
    intro h0; rw [h0, map_zero] at ku; exact lt_irrefl _ ku
  · simp only [map_add, map_smul, smul_eq_mul, lin_sub, F.fy, F.fz, fw]
    linarith [mul_neg_of_pos_of_neg hp F.fx]
  · simp only [map_add, map_smul, smul_eq_mul, lin_sub, F.gx, F.gz, gw]
    linarith [mul_neg_of_pos_of_neg hq F.gy]
  · simp only [map_add, map_smul, smul_eq_mul, lin_sub, F.hx, F.hy, hw]
    linarith [mul_neg_of_pos_of_neg hr F.hz]

theorem _root_.MinimalityExtra.nopertFaceSidePlanes : NopertFaceSidePlanes := by
  intro V x y z w f g h k hsol hR H kx ky kz hV fw gw hw
  have F := frame H kx ky kz
  obtain ⟨v, hv, vx, vy, vz⟩ : ∃ v ∈ V, v ≠ x ∧ v ≠ y ∧ v ≠ z := by
    by_contra hno
    push Not at hno
    refine Minimality.not_coplanar_of_interior_nonempty hsol ((coplanar_triple ℝ x y z).subset fun v hv => ?_)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : v = x
    · exact Or.inl h1
    by_cases h2 : v = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hno v hv h1 h2))
  have ku : k.linear (v - x) ≠ 0 := by rw [lin_sub, kx, sub_zero]; exact (hV v hv vx vy vz).ne
  refine lt_of_le_of_ne (not_lt.1 fun kw => hR ?_) (F.apex_ne ku fw gw hw).symm
  exact (faceSidePlanesMeetHasTriangularShadow V x y z w f g h k H kx ky kz hV fw gw hw kw).hasInwardMotion.isLocallyRupert

/-- The dichotomy at a cap: If the solid is not locally Rupert, the common point is on the side of the cap. -/
theorem apex_pos {V : Finset ℝ³} {a w : ℝ³} (hR : ¬ IsLocallyRupert V) (H : AreSidePlanes V x y z f g h)
    (kx : k x = 0) (ky : k y = 0) (kz : k z = 0) (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ a → k v < 0)
    (ka : 0 < k a) (fa : f a < 0) (ga : g a < 0) (ha : h a < 0) (fw : f w = 0) (gw : g w = 0) (hw : h w = 0) :
    0 < k w := by
  have ku : k.linear (a - x) ≠ 0 := by rw [lin_sub, kx, sub_zero]; exact ka.ne'
  refine lt_of_le_of_ne (not_lt.1 fun kw => hR ?_) ((frame H kx ky kz).apex_ne ku fw gw hw).symm
  exact (capSidePlanesMeetHasTriangularShadow V a x y z w f g h k H kx ky kz hV ka fa ga ha fw gw hw
    kw).hasInwardMotion.isLocallyRupert

/-- Coordinates in the corner `a` with the faces `l = 0`, `m = 0`, `n = 0`. -/
theorem exists_corner_coords {a : ℝ³} {l m n : ℝ³ →ᵃ[ℝ] ℝ} (la : l a = 0) (ly : l y = 0) (lz : l z = 0)
    (ma : m a = 0) (mz : m z = 0) (mx : m x = 0) (na : n a = 0) (nx : n x = 0) (ny : n y = 0) (lx : l x < 0)
    (my : m y < 0) (nz : n z < 0) (v : ℝ³) : ∃ α β γ : ℝ, l v = α * l x ∧ m v = β * m y ∧ n v = γ * n z ∧
      v = (1 - α - β - γ) • a + α • x + β • y + γ • z ∧
      ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ v = (1 - α - β - γ) * φ a + α * φ x + β * φ y + γ * φ z := by
  have hli : LinearIndependent ℝ ![x - a, y - a, z - a] := by
    refine linearIndependent_of_forms l.linear m.linear n.linear ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [lin_sub]
    · rw [nx, na, sub_zero]
    · rw [ny, na, sub_zero]
    · rw [na, sub_zero]; exact nz.ne
    · rw [mx, ma, sub_zero]
    · rw [ma, sub_zero]; exact my.ne
    · rw [la, sub_zero]; exact lx.ne
  obtain ⟨α, β, γ, e⟩ := exists_coords hli (v - a)
  have key : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ v = (1 - α - β - γ) * φ a + α * φ x + β * φ y + γ * φ z := by
    intro φ
    have : φ v - φ a = α * (φ x - φ a) + β * (φ y - φ a) + γ * (φ z - φ a) := by
      rw [← lin_sub, e]
      simp only [map_add, map_smul, smul_eq_mul, lin_sub]
    linear_combination this
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, key⟩
  · rw [key l, la, ly, lz]; ring
  · rw [key m, ma, mx, mz]; ring
  · rw [key n, na, nx, ny]; ring
  · linear_combination (norm := module) e

theorem _root_.MinimalityExtra.nopertDegreeThreeVertex : NopertDegreeThreeVertex := by
  rintro V a x y z w l m n f g h k hci hR ha H ⟨la, ly, lz, hl⟩ ⟨ma, mz, mx, hm⟩ ⟨na, nx, ny, hn⟩ fa ga ha' kx ky kz ka
    fw gw hw
  have F := frame H kx ky kz
  have xa : x ≠ a := by rintro rfl; linarith
  have ya : y ≠ a := by rintro rfl; linarith
  have za : z ≠ a := by rintro rfl; linarith
  have xy : x ≠ y := by rintro rfl; linarith [F.fx, F.fy]
  have xz : x ≠ z := by rintro rfl; linarith [F.fx, F.fz]
  have yz : y ≠ z := by rintro rfl; linarith [F.gy, F.gz]
  have lx := hl x H.1 xa xy xz
  have my := hm y H.2.1 ya yz xy.symm
  have nz := hn z H.2.2.1 za xz.symm yz.symm
  refine apex_pos hR H kx ky kz (fun v hv vx vy vz va => ?_) ka fa ga ha' fw gw hw
  obtain ⟨α, β, γ, e1, e2, e3, e, key⟩ := exists_corner_coords la ly lz ma mz mx na nx ny lx my nz v
  have hα : 0 < α := pos_of_mul_neg_left (e1 ▸ hl v hv va vy vz) lx.le
  have hβ : 0 < β := pos_of_mul_neg_left (e2 ▸ hm v hv va vz vx) my.le
  have hγ : 0 < γ := pos_of_mul_neg_left (e3 ▸ hn v hv va vx vy) nz.le
  have hs : 1 - α - β - γ < 0 := by
    by_contra hs
    refine (convexIndependent_set_iff_notMem_convexHull_sdiff.1 hci) v hv ?_
    have hc := convex_convexHull ℝ ((V : Set ℝ³) \ {v})
    have mem : ∀ {p}, p ∈ V → v ≠ p → p ∈ convexHull ℝ ((V : Set ℝ³) \ {v}) := fun hp hne =>
      subset_convexHull ℝ _ ⟨hp, fun h => hne h.symm⟩
    have := hc.sum_mem (t := univ) (w := ![1 - α - β - γ, α, β, γ]) (z := ![a, x, y, z])
      (by intro i _; fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_four]; ring)
      (by intro i _; fin_cases i <;> simp <;> apply mem <;> first | assumption | exact H.1 | exact H.2.1 | exact H.2.2.1)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [e]; rw [← e] at this ⊢; exact this
  rw [key k, kx, ky, kz]
  linarith [mul_neg_of_neg_of_pos hs ka]

/-! ### Seven vertices -/

/-- `φ` is zero at the vertices with numbers in `s` and negative at the others. -/
def IsFaceOf (x : Fin 7 → ℝ³) (s : Finset (Fin 7)) (φ : ℝ³ →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i, (i ∈ s → φ (x i) = 0) ∧ (i ∉ s → φ (x i) < 0)

theorem capOpensInward {x : Fin 7 → ℝ³} (hR : ¬ IsLocallyRupert (univ.image x)) (a p q r s₁ s₂ s₃ : Fin 7)
    (hd : [a, p, q, r, s₁, s₂, s₃].Nodup) (h1 : ∃ φ, IsFaceOf x {a, q, r} φ) (h2 : ∃ φ, IsFaceOf x {a, r, p} φ)
    (h3 : ∃ φ, IsFaceOf x {a, p, q} φ) (h4 : ∃ φ, IsFaceOf x {q, r, s₁} φ) (h5 : ∃ φ, IsFaceOf x {r, p, s₂} φ)
    (h6 : ∃ φ, IsFaceOf x {p, q, s₃} φ) : CapOpensInward x a p q r s₁ s₂ s₃ := by
  obtain ⟨l, hl⟩ := h1
  obtain ⟨m, hm⟩ := h2
  obtain ⟨n, hn⟩ := h3
  obtain ⟨f, hf⟩ := h4
  obtain ⟨g, hg⟩ := h5
  obtain ⟨h, hh⟩ := h6
  have hall : ∀ i, i = a ∨ i = p ∨ i = q ∨ i = r ∨ i = s₁ ∨ i = s₂ ∨ i = s₃ := by
    have : [a, p, q, r, s₁, s₂, s₃].toFinset = univ :=
      eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hd]; rfl)
    intro i
    have hi := this ▸ mem_univ i
    simpa using hi
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true,
    and_true] at hd
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨d7, d8, d9, d10, d11⟩, ⟨d12, d13, d14, d15⟩, ⟨d16, d17, d18⟩, ⟨d19, d20⟩, d21⟩ := hd
  have zero : ∀ {s φ i}, IsFaceOf x s φ → i ∈ s → φ (x i) = 0 := fun H hi => (H _).1 hi
  have neg : ∀ {s φ i}, IsFaceOf x s φ → i ∉ s → φ (x i) < 0 := fun H hi => (H _).2 hi
  have lp : l (x p) < 0 := neg hl (by simp only [mem_insert, mem_singleton]; clear * - d1 d7 d8; tauto)
  have mq : m (x q) < 0 := neg hm (by simp only [mem_insert, mem_singleton]; clear * - d2 d7 d12; tauto)
  have nr : n (x r) < 0 := neg hn (by simp only [mem_insert, mem_singleton]; clear * - d3 d8 d12; tauto)
  have la : l (x a) = 0 := zero hl (by simp)
  have lq : l (x q) = 0 := zero hl (by simp)
  have lr : l (x r) = 0 := zero hl (by simp)
  have ma : m (x a) = 0 := zero hm (by simp)
  have mr : m (x r) = 0 := zero hm (by simp)
  have mp : m (x p) = 0 := zero hm (by simp)
  have na : n (x a) = 0 := zero hn (by simp)
  have np : n (x p) = 0 := zero hn (by simp)
  have nq : n (x q) = 0 := zero hn (by simp)
  -- the plane of the triangle
  let k : ℝ³ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ³ 1 - (l (x p))⁻¹ • l - (m (x q))⁻¹ • m - (n (x r))⁻¹ • n
  have kv : ∀ v, k v = 1 - (l (x p))⁻¹ * l v - (m (x q))⁻¹ * m v - (n (x r))⁻¹ * n v := fun v => by simp [k]
  have kp : k (x p) = 0 := by rw [kv, mp, np, inv_mul_cancel₀ lp.ne]; ring
  have kq : k (x q) = 0 := by rw [kv, lq, nq, inv_mul_cancel₀ mq.ne]; ring
  have kr : k (x r) = 0 := by rw [kv, lr, mr, inv_mul_cancel₀ nr.ne]; ring
  have ka : k (x a) = 1 := by rw [kv, la, ma, na]; ring
  -- a vertex on one of the outer faces is on the other side
  have side : ∀ v, l v < 0 → m v < 0 → n v < 0 → ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ v = 0 → φ (x a) < 0 → φ (x p) ≤ 0 →
      φ (x q) ≤ 0 → φ (x r) ≤ 0 → φ (x p) + φ (x q) + φ (x r) < 0 → k v < 0 := by
    intro v lv mv nv φ φv φa φp φq φr φs
    obtain ⟨α, β, γ, e1, e2, e3, -, key⟩ := exists_corner_coords la lq lr ma mr mp na np nq lp mq nr v
    have hα : 0 < α := pos_of_mul_neg_left (e1 ▸ lv) lp.le
    have hβ : 0 < β := pos_of_mul_neg_left (e2 ▸ mv) mq.le
    have hγ : 0 < γ := pos_of_mul_neg_left (e3 ▸ nv) nr.le
    have t1 := mul_nonpos_of_nonneg_of_nonpos hα.le φp
    have t2 := mul_nonpos_of_nonneg_of_nonpos hβ.le φq
    have t3 := mul_nonpos_of_nonneg_of_nonpos hγ.le φr
    have t4 : α * φ (x p) + β * φ (x q) + γ * φ (x r) < 0 := by
      by_contra hc
      have z1 := (mul_eq_zero.1 (by linarith : α * φ (x p) = 0)).resolve_left hα.ne'
      have z2 := (mul_eq_zero.1 (by linarith : β * φ (x q) = 0)).resolve_left hβ.ne'
      have z3 := (mul_eq_zero.1 (by linarith : γ * φ (x r) = 0)).resolve_left hγ.ne'
      linarith
    have t5 : 0 < (1 - α - β - γ) * φ (x a) := by linarith [key φ]
    have := neg_of_mul_pos_left t5 φa.le
    rw [key k, kp, kq, kr, ka]
    linarith
  have fa : f (x a) < 0 := neg hf (by simp only [mem_insert, mem_singleton]; tauto)
  have ga : g (x a) < 0 := neg hg (by simp only [mem_insert, mem_singleton]; tauto)
  have ha : h (x a) < 0 := neg hh (by simp only [mem_insert, mem_singleton]; tauto)
  have fp : f (x p) < 0 := neg hf (by simp only [mem_insert, mem_singleton]; tauto)
  have gq : g (x q) < 0 := neg hg (by simp only [mem_insert, mem_singleton]; clear * - d7 d12 d14; tauto)
  have hr : h (x r) < 0 := neg hh (by simp only [mem_insert, mem_singleton]; clear * - d8 d12 d18; tauto)
  have fq : f (x q) = 0 := zero hf (by simp)
  have fr : f (x r) = 0 := zero hf (by simp)
  have gr : g (x r) = 0 := zero hg (by simp)
  have gp : g (x p) = 0 := zero hg (by simp)
  have hp : h (x p) = 0 := zero hh (by simp)
  have hq : h (x q) = 0 := zero hh (by simp)
  have k1 : k (x s₁) < 0 := by
    refine side _ (neg hl ?_) (neg hm ?_) (neg hn ?_) f (zero hf (by simp)) fa ?_ ?_ ?_ ?_
    any_goals (simp; tauto)
    all_goals linarith
  have k2 : k (x s₂) < 0 := by
    refine side _ (neg hl ?_) (neg hm ?_) (neg hn ?_) g (zero hg (by simp)) ga ?_ ?_ ?_ ?_
    any_goals (simp; tauto)
    all_goals linarith
  have k3 : k (x s₃) < 0 := by
    refine side _ (neg hl ?_) (neg hm ?_) (neg hn ?_) h (zero hh (by simp)) ha ?_ ?_ ?_ ?_
    any_goals (simp; tauto)
    all_goals linarith
  have kneg : ∀ i, i ≠ a → i ≠ p → i ≠ q → i ≠ r → k (x i) < 0 := by
    intro i i1 i2 i3 i4
    rcases hall i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl i1
    · exact absurd rfl i2
    · exact absurd rfl i3
    · exact absurd rfl i4
    exacts [k1, k2, k3]
  have le0 : ∀ {s φ}, IsFaceOf x s φ → ∀ i, φ (x i) ≤ 0 := by
    intro s φ H i
    by_cases hi : i ∈ s
    · exact ((H i).1 hi).le
    · exact ((H i).2 hi).le
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  refine ⟨f, g, h, k, hf, hg, hh, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, by rw [ka]; exact one_pos, fun w fw gw hw => ?_⟩
  · simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · simp only [mem_insert, mem_singleton, not_or] at hi
    exact kneg i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  · refine apex_pos (a := x a) hR ⟨mem p, mem q, mem r, ?_, ⟨fp, fq, fr⟩, ⟨gp, gq, gr⟩, hp, hq, hr⟩ kp kq kr ?_
      (by rw [ka]; exact one_pos) fa ga ha fw gw hw
    · intro v hv
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact ⟨le0 hf i, le0 hg i, le0 hh i⟩
    · intro v hv v1 v2 v3 v4
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact kneg i (fun e => v4 (e ▸ rfl)) (fun e => v1 (e ▸ rfl)) (fun e => v2 (e ▸ rfl)) (fun e => v3 (e ▸ rfl))

theorem _root_.MinimalityExtra.capsOfSevenVertexNoperts : CapsOfSevenVertexNoperts := by
  intro V hR
  constructor
  · rintro ⟨x, hx, rfl, hF⟩
    have face : ∀ s t : Finset (Fin 7), s = t → s ∈ _ → ∃ φ, IsFaceOf x t φ := fun s t e hs => e ▸ hF s hs
    refine ⟨x, hx, rfl, capOpensInward hR _ _ _ _ _ _ _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact face {1, 2, 6} _ (by decide) (by decide)
    · exact face {0, 2, 6} _ (by decide) (by decide)
    · exact face {0, 1, 6} _ (by decide) (by decide)
    · exact face {1, 2, 3} _ (by decide) (by decide)
    · exact face {0, 2, 4} _ (by decide) (by decide)
    · exact face {0, 1, 5} _ (by decide) (by decide)
  · rintro ⟨x, hx, rfl, hF⟩
    have face : ∀ s t : Finset (Fin 7), s = t → s ∈ _ → ∃ φ, IsFaceOf x t φ := fun s t e hs => e ▸ hF s hs
    refine ⟨x, hx, rfl, capOpensInward hR _ _ _ _ _ _ _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_,
      capOpensInward hR _ _ _ _ _ _ _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_,
      capOpensInward hR _ _ _ _ _ _ _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact face {1, 2, 4} _ (by decide) (by decide)
    · exact face {0, 2, 4} _ (by decide) (by decide)
    · exact face {0, 1, 4} _ (by decide) (by decide)
    · exact face {1, 2, 3} _ (by decide) (by decide)
    · exact face {0, 2, 5} _ (by decide) (by decide)
    · exact face {0, 1, 6} _ (by decide) (by decide)
    · exact face {2, 3, 5} _ (by decide) (by decide)
    · exact face {0, 3, 5} _ (by decide) (by decide)
    · exact face {0, 2, 5} _ (by decide) (by decide)
    · exact face {1, 2, 3} _ (by decide) (by decide)
    · exact face {0, 3, 6} _ (by decide) (by decide)
    · exact face {0, 2, 4} _ (by decide) (by decide)
    · exact face {1, 3, 6} _ (by decide) (by decide)
    · exact face {0, 3, 6} _ (by decide) (by decide)
    · exact face {0, 1, 6} _ (by decide) (by decide)
    · exact face {1, 2, 3} _ (by decide) (by decide)
    · exact face {0, 3, 5} _ (by decide) (by decide)
    · exact face {0, 1, 4} _ (by decide) (by decide)

/-! ### The free zone -/

theorem _root_.MinimalityExtra.pushOutwardStaysOutOfFreeZone : PushOutwardStaysOutOfFreeZone := by
  rintro P p v t hp hv ht ⟨u, hu, s, hs⟩
  have t0 : 0 < t := by linarith
  refine hv ⟨u, hu, t⁻¹ * s, ?_⟩
  have := (convex_convexHull ℝ (P : Set ℝ³)).combo_self_interior_mem_interior hp hs
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ht)) (inv_pos.2 t0) (sub_add_cancel 1 t⁻¹)
  convert this using 1
  have e : t⁻¹ * t = 1 := inv_mul_cancel₀ t0.ne'
  linear_combination (norm := module) e • (p - v)

open Minimality in
/-- A line through the interior of the solid projects to an interior point of the shadow. -/
theorem mem_interior_shadow {V : Finset ℝ³} {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {w : ℝ³} {r : ℝ}
    (hRw : R.toEuclideanLin w = r • ez) {x : ℝ³} {s : ℝ}
    (hx : x + s • w ∈ interior (convexHull ℝ (V : Set ℝ³))) :
    proj_xy (R.toEuclideanLin x) ∈
      interior (proj_xy '' convexHull ℝ ((V.image R.toEuclideanLin : Finset ℝ³) : Set ℝ³)) := by
  classical
  let L : ℝ³ →ₗ[ℝ] ℝ² := projL.comp R.toEuclideanLin
  have hL : ∀ y, L y = proj_xy (R.toEuclideanLin y) := fun y => rfl
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨q, hq⟩ := (so3Isometry hR).surjective !₂[y 0, y 1, 0]
    refine ⟨q, ?_⟩
    have : R.toEuclideanLin q = !₂[y 0, y 1, 0] := hq
    rw [hL, this]
    ext i; fin_cases i <;> simp [proj_xy]
  have hopen : IsOpenMap L := LinearMap.isOpenMap_of_finiteDimensional L hsurj
  have h1 : L '' interior (convexHull ℝ (V : Set ℝ³)) ⊆
      interior (proj_xy '' convexHull ℝ ((V.image R.toEuclideanLin : Finset ℝ³) : Set ℝ³)) := by
    refine interior_maximal ?_ (hopen _ isOpen_interior)
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨R.toEuclideanLin q, ?_, rfl⟩
    rw [coe_image, ← R.toEuclideanLin.image_convexHull]
    exact ⟨q, interior_subset hq, rfl⟩
  have h2 : L (x + s • w) = proj_xy (R.toEuclideanLin x) := by
    rw [hL, map_add, map_smul, hRw]
    ext i; fin_cases i <;> simp [proj_xy, ez]
  exact h2 ▸ h1 ⟨_, hx, rfl⟩

open Minimality Filter in
/-- `Minimality.hasInwardMotion_of_tiltCert`, where points with a line through the interior need no `TiltCert`. -/
theorem hasInwardMotion_of_tiltCert_or_hidden (V : Finset ℝ³) (w : ℝ³) (hw : w ≠ 0) (ω τ : ℝ³)
    (h : ∀ x ∈ V, Minimality.TiltCert V w ω τ x ∨ ∃ s : ℝ, x + s • w ∈ interior (convexHull ℝ (V : Set ℝ³))) :
    HasInwardMotion V := by
  classical
  obtain ⟨R, hR, r, hr, hRw⟩ := exists_rotation_to_ez_pos w hw
  refine hasInwardMotion_of_firstOrderInward_image V R hR (R.toEuclideanLin ω) (R.toEuclideanLin τ) ?_
  intro x' hx'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  set S := proj_xy '' convexHull ℝ ((V.image R.toEuclideanLin : Finset ℝ³) : Set ℝ³) with hS
  have hSc : Convex ℝ S := by
    rw [hS, show (proj_xy : ℝ³ → ℝ²) = projL from rfl]
    exact (convex_convexHull ℝ _).linear_image projL
  set P : ℝ³ → ℝ² := fun y => proj_xy (R.toEuclideanLin y) with hP
  have hmem : ∀ y ∈ V, P y ∈ S := fun y hy => ⟨_, subset_convexHull ℝ _ (mem_image_of_mem _ hy), rfl⟩
  have htri : ∀ {a b c : ℝ³}, a ∈ V → b ∈ V → c ∈ V →
      interior (convexHull ℝ (Set.range (tri (P a) (P b) (P c)))) ⊆ interior S := by
    intro a b c ha hb hc
    refine interior_mono (convexHull_min ?_ hSc)
    rintro _ ⟨i, rfl⟩
    have hcase : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hcase i with rfl | rfl | rfl
    exacts [hmem a ha, hmem b hb, hmem c hc]
  have hpos : ∀ {a b : ℝ³}, 0 < Minimality.det3 a b w → 0 < cross2 (P a) (P b) :=
    fun h => cross2_proj_rot_pos hR hr hRw h
  have hsub : ∀ a b : ℝ³, P a - P b = P (a - b) := fun a b => proj_rot_sub R a b
  have hvel : screenVel (R.toEuclideanLin ω) (R.toEuclideanLin τ) (R.toEuclideanLin x) =
      P (Minimality.cross ω x + τ) := by
    simp only [screenVel, crossMatrix_apply, hP, map_add, cross_toEuclideanLin hR]
  rw [hvel]
  rcases h x hx with (⟨y₀, hy₀, y₁, hy₁, h0, h1, h2⟩ | ⟨a, ha, b, hb, c, hc, h0, h1, h2, h3⟩) | ⟨s, hs⟩
  · -- a corner: it moves into the triangle of `x` and its two neighbors
    set d := P (Minimality.cross ω x + τ)
    have e0 : 0 < cross2 (P y₁ - P x) (P y₀ - P x) := by rw [hsub, hsub]; exact hpos h0
    have e1 : 0 < cross2 (P y₁ - P x) d := by rw [hsub]; exact hpos h1
    have e2 : 0 < cross2 (P x - P y₀) d := by rw [hsub]; exact hpos h2
    have ev1 := eventually_pos_affine (A := 0) (B := cross2 (P y₁ - P x) d) (Or.inr ⟨rfl, e1⟩)
    have ev2 := eventually_pos_affine (A := cross2 (P y₀ - P y₁) (P x - P y₁))
      (B := cross2 (P y₀ - P y₁) d) (Or.inl (by
        have : cross2 (P y₀ - P y₁) (P x - P y₁) = cross2 (P y₁ - P x) (P y₀ - P x) := by
          simp [cross2]; ring
        rw [this]; exact e0))
    have ev3 := eventually_pos_affine (A := 0) (B := cross2 (P x - P y₀) d) (Or.inr ⟨rfl, e2⟩)
    obtain ⟨δ, hδ, f1, f2, f3⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
      (ev1.and (ev2.and ev3))).exists
    refine ⟨δ, hδ, htri hx hy₁ hy₀ (mem_interior_tri e0 ?_ ?_ ?_)⟩
    · rw [add_sub_cancel_left, cross2_smul_right]; linarith
    · rw [show P x + δ • d - P y₁ = (P x - P y₁) + δ • d by abel, cross2_add_right, cross2_smul_right]
      linarith
    · rw [show P x + δ • d - P y₀ = (P x - P y₀) + δ • d by abel, cross2_add_right, cross2_smul_right,
        cross2_self]
      linarith
  · refine isInwardAt_of_mem_interior (htri ha hb hc (mem_interior_tri ?_ ?_ ?_ ?_)) _ <;> rw [hsub, hsub]
    exacts [hpos h0, hpos h1, hpos h2, hpos h3]
  · exact isInwardAt_of_mem_interior (mem_interior_shadow hR hRw hs) _

theorem _root_.MinimalityExtra.newVertexInFreeZoneLocally : NewVertexInFreeZoneLocally := by
  classical
  rintro P v ⟨u, ⟨ω, τ, hc⟩, s, hs⟩
  obtain ⟨y, hy⟩ : P.Nonempty := by
    rw [← ne_empty_iff_nonempty]; rintro rfl; simp at hs
  have hu : u ≠ 0 := ne_zero_of_tiltCert ((tiltCert_iff ..).1 (hc y hy))
  refine (hasInwardMotion_of_tiltCert_or_hidden _ u hu ω τ fun x hx => ?_).isLocallyRupert
  rcases mem_insert.1 hx with rfl | hx
  · exact Or.inr ⟨s, interior_mono (convexHull_mono (by simp)) hs⟩
  · exact Or.inl (((tiltCert_iff ..).1 (hc x hx)).mono (subset_insert v P))

end MinimalityExtra.SidePlanes

end
