module

public import MinimalityExtra
public import MinimalityExtra.NearSeptopertM18Statements
public import MinimalityExtra.NearSeptopertM18
public import MinimalityExtra.ThreefoldAcute
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.SeptopertMirror
public import MinimalityExtra.SideRow
public import MinimalityExtra.RigidCover
public import MinimalityExtra.ThreefoldShapeNear

/-!
# The Noperts near the Septopert

A solid near the Septopert without its symmetry is Rupert (`septopertIsLocallyUnique`). With the symmetry it is a solid `a + s • cap x z p`
(`Base.eventually_shape`), where `x - z` is the ratio of the sides of the triangles `w 3`, `w 4`, `w 5` and `w 0`, `w 1`, `w 2`. If the angles at the
apex are acute, it is locally Rupert (`isLocallyRupert_cap`). If `x - z < 1 / 2`, its shadow along the axis is a triangle, and it is locally Rupert
at any angle (`isLocallyRupert_cap_small`). Otherwise it is not Rupert (`no_pass_near_sides`). The last step has two hypotheses about the
Septopert, `hfit` and `hrig`, and so has the theorem `nopertsNearSeptopert_of`. The argument is the same for every solid of this kind with right angles
at the apex and `x - z ≥ 1 / 2`, so it is stated for such a solid (`Base.exists_radius_walls`). The SeptopertM12 is another one
(`NearSeptopertM12.lean`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace EuclideanGeometry Matrix

namespace MinimalityExtra

/-- **The Noperts near the Septopert.** Move the seven vertices of the Septopert, all at once and in any directions, by less than some `ε > 0`. Then
the new solid is not Rupert exactly if three things hold. It still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`. The three angles between the edges at the apex `w 6` are at least 90 degrees. And the sides of the small triangle
`w 3`, `w 4`, `w 5` are at least half as long as the sides of the large triangle `w 0`, `w 1`, `w 2`. In the Septopert the angles are right
angles and the ratio of the sides is one half, so it lies on the boundary of both conditions. The third condition says that in the shadow along
the axis the small triangle does not lie in the interior of the large one. No value of `ε` is given. (A solid close enough to the Septopert is
not flat, so "not Rupert" means that it is a Nopert.) -/
def NopertsNearSeptopert : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) →
    (¬ IsRupert (Finset.univ.image w) ↔
      (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) ∧
        (Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0)) ∧
        dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4))

end MinimalityExtra

namespace ThreefoldNear

open Robust ArcCap MinimalityExtra

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## Solids near a given one -/

/-- **Solids with a three-fold axis near a given one have no passage**, if the angles at the apex are at least 90 degrees and `x - z ≥ 1 / 2`. This is
`no_pass_near` with a weaker form of rigidity: the vertices at the three sides have a row of their own (`RigidWithSides`). -/
theorem no_pass_near_sides {x₀ z₀ : ℝ} (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2) (hxz₀ : 1 / 2 ≤ x₀ - z₀)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) {q : Fin 3 → ℝ³} (hq : Sym 0 q)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (z₀ / x₀) q u → RigidWithSides x₀ z₀ q u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g : ℝ) (p : Fin 3 → ℝ³), 1 / 2 ≤ x - z → |x - x₀| < ε → |z - z₀| < ε → |g| < ε → g ≤ 0 → Sym g p →
      (∀ i, ‖p i - q i‖ < ε) → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o, ¬ Pass (cap x z p) Ri o Ro := by
  refine no_pass_near_of_right (P := fun x z => 1 / 2 ≤ x - z) (by linarith) hx1 hz hzx hk hS hq hfit
    fun x z g p R hR Ri Ro o hdeg lx lz lg lp hp hxz hRi hRo lRi lRo hP =>
      (hrig _ (view_ne hR) hdeg).no_limit hx1 hz hxz₀ hq lx lz lg lp hp hxz hR (fun i j hij h0 => hdeg ⟨i, j, hij, ?_⟩) hRi hRo lRi lRo hP
  -- a view parallel to a side is degenerate
  refine ⟨⟪view R, q i - q j⟫ / ⟪q i - q j, q i - q j⟫, Or.inl ?_⟩
  have hne : ⟪q i - q j, q i - q j⟫ ≠ 0 := by
    have h1 : ⟪q i - q j, q i - q j⟫ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hq, hq, hq, hq, ite_eq_left rfl, ite_eq_right hij, ite_eq_right hij.symm, ite_eq_left rfl]; norm_num
    rw [h1]; norm_num
  -- the part of the view orthogonal to `q i - q j` is orthogonal to the view, so its shadow has the same length
  obtain ⟨y, hy⟩ : ∃ y, y = q i - q j := ⟨_, rfl⟩
  rw [← hy] at h0 hne ⊢
  have h1 : ∀ n, ⟪n, view R⟫ = 0 → ⟪n, y⟫ = 0 := fun n hn => by rw [← inner_sh_of_view hR hn, h0, inner_zero_right]
  have hv : ⟪view R, view R⟫ ≠ 0 := inner_self_ne_zero.2 (view_ne hR)
  have h2 : y = (⟪y, view R⟫ / ⟪view R, view R⟫) • view R := by
    rw [← sub_eq_zero]
    have h3 : ⟪y - (⟪y, view R⟫ / ⟪view R, view R⟫) • view R, view R⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hv, sub_self]
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    rw [inner_sub_right, h1 _ h3, real_inner_smul_right, h3, mul_zero, sub_zero]
  generalize ⟪y, view R⟫ / ⟪view R, view R⟫ = c at h2
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h2
    exact hne (by rw [h2, inner_zero_left])
  rw [h2, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, smul_smul]
  rw [show c * ⟪view R, view R⟫ / (c * (c * ⟪view R, view R⟫)) * c = 1 by field_simp, one_smul]

/-- **A small triangle at the sides makes the solid locally Rupert.** For `z < x < z + 1 / 2` the shadow of `a + s • cap x z p` along the axis is a
triangle, and all vertices but three lie over its interior. The angles at the apex are arbitrary. -/
theorem isLocallyRupert_cap_small {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs : 0 < s) (hp : Sym g p) (hg : g < 1) (hg' : 0 < 1 + 2 * g)
    (hzx : z < x) (hxz : x - z < 1 / 2) : IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z p i) := by
  have hm : ∀ i, a + s • cap x z p i ∈ Finset.univ.image fun i => a + s • cap x z p i := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have E := hp.edges
  have h3 := sq_det3 (p 0) (p 1) (p 2)
  simp only [E.h0, E.h1, E.h2, E.h01, E.h02, E.h12] at h3
  have h4 : 0 < (1 - g) ^ 2 * (1 + 2 * g) := mul_pos (pow_pos (by linarith) 2) hg'
  have hd : Minimality.det3 (p 0) (p 1) (p 2) ≠ 0 := by
    intro h0; rw [h0] at h3; linarith only [h3, h4]
  refine triangularShadowIsLocallyRupert _ (Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := p 0 + p 1 + p 2)
    (hm 1) (hm 2) (hm 3) ?_ ?_)
  · change Minimality.det3 (a + s • p 1 - (a + s • p 0)) (a + s • p 2 - (a + s • p 0)) (p 0 + p 1 + p 2) ≠ 0
    have e : Minimality.det3 (a + s • p 1 - (a + s • p 0)) (a + s • p 2 - (a + s • p 0)) (p 0 + p 1 + p 2) =
        3 * s ^ 2 * Minimality.det3 (p 0) (p 1) (p 2) := by
      simp only [Minimality.det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact mul_ne_zero (by positivity) hd
  · intro v hv n0 n1 n2
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    have q1 : 0 < (1 - 2 * (x - z)) / 3 := by linarith
    have q2 : 0 < (1 + (x - z)) / 3 := by linarith
    fin_cases i
    · refine ⟨s / 3, 1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change a + s • (0 : ℝ³) + (s / 3) • (p 0 + p 1 + p 2) = (1 / 3 : ℝ) • (a + s • p 0) + (1 / 3 : ℝ) • (a + s • p 1) + (1 / 3 : ℝ) • (a + s • p 2)
      module
    · exact absurd rfl n0
    · exact absurd rfl n1
    · exact absurd rfl n2
    · refine ⟨s * (1 - z - 2 * x) / 3, _, _, _, q1, q2, q2, by ring, ?_⟩
      change a + s • (z • p 0 + x • p 1 + x • p 2) + _ • (p 0 + p 1 + p 2) = _ • (a + s • p 0) + _ • (a + s • p 1) + _ • (a + s • p 2)
      module
    · refine ⟨s * (1 - z - 2 * x) / 3, _, _, _, q2, q1, q2, by ring, ?_⟩
      change a + s • (x • p 0 + z • p 1 + x • p 2) + _ • (p 0 + p 1 + p 2) = _ • (a + s • p 0) + _ • (a + s • p 1) + _ • (a + s • p 2)
      module
    · refine ⟨s * (1 - z - 2 * x) / 3, _, _, _, q2, q2, q1, by ring, ?_⟩
      change a + s • (x • p 0 + x • p 1 + z • p 2) + _ • (p 0 + p 1 + p 2) = _ • (a + s • p 0) + _ • (a + s • p 1) + _ • (a + s • p 2)
      module

/-! ## The solids near a given one with right angles at the apex

In this section `v` is any solid with right angles at the apex and `x₀ - z₀ ≥ 1 / 2` (`Base`). The Septopert and the SeptopertM12 are examples, both
with `x₀ - z₀ = 1 / 2`. -/

section Walls

variable {v : Fin 7 → ℝ³} {D : Fin 7 → Fin 7 → ℕ} {x₀ z₀ g₀ L : ℝ} {q : Fin 3 → ℝ³}

/-- `RigidWithSides` for `cap x₀ z₀ q`, from the same statement for the points `v i` themselves. -/
theorem Base.rigidWithSides (H : Base v D x₀ z₀ g₀ L q) {u : ℝ³} (h : ∀ ω τ : ℝ³, ω ≠ 0 →
    (∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ∀ i, (∀ j, ⟪m, v j⟫ ≤ ⟪m, v i⟫) → 0 < ⟪m, MinimalityExtra.cross ω (v i) + τ⟫) ∨
    ∃ k, ⟪sideNormal q k, u⟫ = 0 ∧ 0 < ⟪sideNormal q k, MinimalityExtra.cross ω (v (low k)) + τ⟫) : RigidWithSides x₀ z₀ q u := by
  intro ω τ hω
  have hL : 0 < L := by linarith [H.one_le]
  have hv : ∀ y : ℝ³, MinimalityExtra.cross ω (v 6 + L • y) + (L • τ - MinimalityExtra.cross ω (v 6)) = L • (MinimalityExtra.cross ω y + τ) := by
    intro y; ext j; fin_cases j <;> simp [MinimalityExtra.cross] <;> ring
  have hlo : ∀ k, v (low k) = v 6 + L • sideVertex x₀ z₀ q k := by
    intro k
    have e : cap x₀ z₀ q (![4, 5, 6] k) = sideVertex x₀ z₀ q k := by
      fin_cases k <;> simp [cap, capSolid, sideVertex, Fin.sum_univ_three] <;> module
    rw [← e, ← H.eq]
    fin_cases k <;> rfl
  rcases h ω (L • τ - MinimalityExtra.cross ω (v 6)) hω with ⟨m, hm, K⟩ | ⟨k, hk, hk'⟩
  · refine Or.inl ⟨m, hm, fun i hi => ?_⟩
    have h1 := K (![6, 0, 1, 2, 3, 4, 5] i) fun j => by
      obtain ⟨l, rfl⟩ := Base.idx_surj j
      rw [H.eq, H.eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (hi l) hL.le]
    rw [H.eq, hv, real_inner_smul_right] at h1
    exact pos_of_mul_pos_right h1 hL.le
  · rw [hlo, hv, real_inner_smul_right] at hk'
    exact Or.inr ⟨k, hk, pos_of_mul_pos_right hk' hL.le⟩

/-- `Base.rigidWithSides` for a solid with integer coordinates and side rows that were checked by `RigidCells`. -/
theorem Base.rigidWithSides_of_rigid {vtx : Fin 7 → MinimalityExtra.NearCover.V3} {sd : List (MinimalityExtra.NearCover.V3 × Fin 7)}
    (H : Base (fun i => RigidCells.toR (vtx i)) D x₀ z₀ g₀ L q) (hs : ∀ s ∈ sd, ∃ k, RigidCells.toR s.1 = sideNormal q k ∧ s.2 = low k) {u : ℝ³}
    (h : RigidCells.Rigid vtx sd u) : RigidWithSides x₀ z₀ q u := by
  refine H.rigidWithSides fun ω τ hω => (h ω τ hω).imp (fun h => h) ?_
  rintro ⟨s, hs', h1, h2⟩
  obtain ⟨k, e1, e2⟩ := hs s hs'
  exact ⟨k, by rwa [← e1], by rwa [← e1, ← e2]⟩

/-- The conditions of `NopertsNearSeptopert` on the angles and on the triangles. -/
def AnglesAndTriangles (w : Fin 7 → ℝ³) : Prop :=
  (Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0)) ∧
      dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4)

/-- The symmetric solids near `v`, with the two conditions in terms of the parameters. -/
theorem Base.eventually_shape_walls (H : Base v D x₀ z₀ 0 L q) (hxz₀ : 1 / 2 ≤ x₀ - z₀) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝 v, Symm w → ∃ (x z g s : ℝ) (p : Fin 3 → ℝ³),
    |x - x₀| < min ε (1 / 100) ∧ |z - z₀| < min ε (1 / 100) ∧ |g| < min ε (1 / 100) ∧ 0 < s ∧ Sym g p ∧
      (∀ i, ‖p i - q i‖ < min ε (1 / 100)) ∧ (Finset.univ.image w = Finset.univ.image fun i => w 6 + s • cap x z p i) ∧
      (AnglesAndTriangles w ↔ g ≤ 0 ∧ 1 / 2 ≤ x - z) := by
  filter_upwards [H.eventually_shape (lt_min hε (by norm_num : (0 : ℝ) < 1 / 100))] with w h1 hs
  obtain ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, ep, hw, -⟩ := h1 hs
  rw [sub_zero] at eg
  refine ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, ep, image_reindex hw, ?_⟩
  have hx := abs_lt.1 (ex.trans_le (min_le_right _ _))
  have hz := abs_lt.1 (ez.trans_le (min_le_right _ _))
  have hg := abs_lt.1 (eg.trans_le (min_le_right _ _))
  have E := hp.edges
  have e0 : w 0 - w 6 = s • p 0 := by rw [sub_eq_iff_eq_add']; exact hw 1
  have e1 : w 1 - w 6 = s • p 1 := by rw [sub_eq_iff_eq_add']; exact hw 2
  have e2 : w 2 - w 6 = s • p 2 := by rw [sub_eq_iff_eq_add']; exact hw 3
  have h20 : ⟪p 2, p 0⟫ = g := by rw [real_inner_comm]; exact E.h02
  have hss : 0 < s * s := mul_pos hs0 hs0
  have a1 : s * (s * g) ≤ 0 ↔ g ≤ 0 := by
    rw [← mul_assoc]; exact ⟨fun h => by by_contra! h'; exact absurd h (not_le.2 (mul_pos hss h')), fun h => mul_nonpos_of_nonneg_of_nonpos hss.le h⟩
  have d01 : w 0 - w 1 = s • (p 0 - p 1) := by rw [smul_sub, ← e0, ← e1]; abel
  have d34 : w 3 - w 4 = (s * (x - z)) • (p 1 - p 0) := by
    have f3 : w 3 = w 6 + s • (z • p 0 + x • p 1 + x • p 2) := hw 4
    have f4 : w 4 = w 6 + s • (x • p 0 + z • p 1 + x • p 2) := hw 5
    rw [f3, f4]; module
  have hd : 0 < ‖p 0 - p 1‖ := by
    rw [norm_pos_iff, ← inner_self_ne_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right, E.h0, E.h1, E.h01, real_inner_comm, E.h01]
    linarith only [hg]
  have a2 : dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4) ↔ 1 / 2 ≤ x - z := by
    rw [dist_eq_norm, dist_eq_norm, d01, d34, norm_smul, norm_smul, norm_sub_rev (p 1), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0,
      abs_of_pos (mul_pos hs0 (by linarith only [hxz₀, hx, hz]))]
    have hsd := mul_pos hs0 hd
    constructor
    · intro h; by_contra! h'; nlinarith only [hsd, h, h']
    · intro h; nlinarith only [hsd, h]
  rw [AnglesAndTriangles, angle_iff, angle_iff, angle_iff, e0, e1, e2, a2]
  simp only [real_inner_smul_left, real_inner_smul_right, E.h01, E.h12, h20, a1, and_self]

/-- Near `v`, a solid that is not Rupert is symmetric and satisfies the two conditions, if this holds for the symmetry (`hU`). -/
theorem Base.eventually_only_if (H : Base v D x₀ z₀ 0 L q) (hx1 : x₀ ≤ 9 / 10) (hz : 1 / 10 ≤ z₀) (hxz₀ : 1 / 2 ≤ x₀ - z₀)
    (hU : ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < δ) → IsRupert (Finset.univ.image w) ∨ Symm w) :
    ∀ᶠ w in 𝓝 v, ¬ IsRupert (Finset.univ.image w) → Symm w ∧ AnglesAndTriangles w := by
  obtain ⟨δ, hδ, U⟩ := hU
  have hU : ∀ᶠ w in 𝓝 v, IsRupert (Finset.univ.image w) ∨ Symm w := by
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun w hw => U w fun i => ?_⟩
    have h1 := (dist_pi_lt_iff hδ).1 hw i
    rwa [dist_eq_norm] at h1
  filter_upwards [H.eventually_shape_walls hxz₀ one_pos, hU] with w h1 h3 hn
  have hs := h3.resolve_left hn
  obtain ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, -, hw, hiff⟩ := h1 hs
  have hx := abs_lt.1 (ex.trans_le (min_le_right _ _))
  have hz := abs_lt.1 (ez.trans_le (min_le_right _ _))
  have hg := abs_lt.1 (eg.trans_le (min_le_right _ _))
  rw [hw] at hn
  refine ⟨hs, hiff.2 ⟨?_, ?_⟩⟩
  · by_contra! hg0
    exact hn (isLocallyRupert_cap hs0 hp hg0 (by linarith only [hg, hg0]) (by linarith) (by linarith) (by linarith)
      (by linarith only [hx1, hx, hg, hg0])).isRupert
  · by_contra! hxz
    exact hn (isLocallyRupert_cap_small hs0 hp (by linarith) (by linarith only [hxz₀, hx, hz, hg, hxz])
      (by linarith only [hxz₀, hx, hz, hxz]) hxz).isRupert

/-- Near `v`, a symmetric solid that satisfies the two conditions is not Rupert. -/
theorem Base.eventually_if (H : Base v D x₀ z₀ 0 L q) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2) (hxz₀ : 1 / 2 ≤ x₀ - z₀)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀))
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (z₀ / x₀) q u → RigidWithSides x₀ z₀ q u) :
    ∀ᶠ w in 𝓝 v, Symm w ∧ AnglesAndTriangles w → ¬ IsRupert (Finset.univ.image w) := by
  obtain ⟨ε, hε, N⟩ := no_pass_near_sides hx1 hz hzx hxz₀ hk hS H.sym hfit hrig
  filter_upwards [H.eventually_shape_walls hxz₀ hε] with w h1
  rintro ⟨hs, hc⟩ hR
  obtain ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, ep, hw, hiff⟩ := h1 hs
  obtain ⟨hg0, hxz⟩ := hiff.1 hc
  rw [hw] at hR
  obtain ⟨Ri, hRi, Ro, hRo, o, hP⟩ := exists_pass_of_isRupert hR
  exact N x z g p hxz (ex.trans_le (min_le_left _ _)) (ez.trans_le (min_le_left _ _)) (eg.trans_le (min_le_left _ _)) hg0 hp
    (fun i => (ep i).trans_le (min_le_left _ _)) Ri hRi Ro hRo _ (Pass.unscale hs0 hP)

/-- **The solids near `v` that are not Rupert** are those with the symmetry of a triangular pyramid that satisfy the two conditions. The hypotheses
are facts about the single solid `v`: near it only symmetric solids can be Noperts (`hU`), its shadows fit into its closed shadows only in the trivial
ways (`hfit`), and it is rigid to first order with the rows of the sides at all views except the mirror normals and the six arcs (`hrig`). -/
theorem Base.exists_radius_walls (H : Base v D x₀ z₀ 0 L q) (hx1 : x₀ ≤ 9 / 10) (hz : 1 / 10 ≤ z₀) (hzx : z₀ < x₀ ^ 2) (hxz₀ : 1 / 2 ≤ x₀ - z₀)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀))
    (hU : ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < δ) → IsRupert (Finset.univ.image w) ∨ Symm w)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x₀ z₀ q i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x₀ z₀ q j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (q i) = sh Ro (q (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (z₀ / x₀) q u → RigidWithSides x₀ z₀ q u) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - v i‖ < ε) →
      (¬ IsRupert (Finset.univ.image w) ↔ Symm w ∧ AnglesAndTriangles w) :=
  Base.exists_radius_of_eventually <| ((H.eventually_only_if hx1 hz hxz₀ hU).and
    (H.eventually_if (by linarith) (by linarith) hzx hxz₀ hk hS hfit hrig)).mono fun _ h => ⟨h.1, h.2⟩

end Walls

/-! ## The Septopert -/

/-- The Septopert. -/
noncomputable def m7 : Fin 7 → ℝ³ :=
  ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3], !₂[7, 7, 7]]

/-- The squares of the distances between the vertices of the Septopert. -/
def sqdM7 : Fin 7 → Fin 7 → ℕ :=
  ![![0, 392, 392, 342, 146, 146, 196], ![392, 0, 392, 146, 342, 146, 196], ![392, 392, 0, 146, 146, 342, 196],
    ![342, 146, 146, 0, 98, 98, 258], ![146, 342, 146, 98, 0, 98, 258], ![146, 146, 342, 98, 98, 0, 258],
    ![196, 196, 196, 258, 258, 258, 0]]

/-- The edges of the Septopert at its apex, divided by their length `14`. -/
noncomputable def edgesM7 : Fin 3 → ℝ³ := ![!₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1]]

theorem sym_edgesM7 : Sym 0 edgesM7 := by
  intro i j
  rw [inner3]
  fin_cases i <;> fin_cases j <;> simp [edgesM7]

theorem m7_eq (i : Fin 7) : m7 (![6, 0, 1, 2, 3, 4, 5] i) = m7 6 + (14 : ℝ) • cap (11 / 14) (2 / 7) edgesM7 i := by
  fin_cases i <;> ext j <;> fin_cases j <;> simp [m7, cap, capSolid, edgesM7] <;> norm_num

theorem labels_up_m7 : ∀ a b c d : Fin 7, sqdM7 b a = 196 → sqdM7 c a = 196 → sqdM7 d a = 196 → sqdM7 b c = 392 → sqdM7 b d = 392 →
    sqdM7 c d = 392 → a = 6 ∧ ∃ ρ : Equiv.Perm (Fin 3), b = up (ρ 0) ∧ c = up (ρ 1) ∧ d = up (ρ 2) := by decide +kernel

theorem labels_low_m7 : ∀ (e : Fin 7) (k : Fin 3), sqdM7 e (up k) = 342 → e = low k := by decide

theorem base_m7 : Base m7 sqdM7 (11 / 14) (2 / 7) 0 14 edgesM7 where
  sq_norm i j := by
    rw [← real_inner_self_eq_norm_sq, inner3]
    fin_cases i <;> fin_cases j <;> simp [m7, sqdM7] <;> norm_num
  labels σ h := by
    obtain ⟨h6, ρ, h0, h1, h2⟩ := labels_up_m7 (σ 6) (σ 0) (σ 1) (σ 2) (h 0 6) (h 1 6) (h 2 6) (h 0 1) (h 0 2) (h 1 2)
    have hu : ∀ k, σ (up k) = up (ρ k) := by
      intro k; fin_cases k
      exacts [h0, h1, h2]
    refine ⟨h6, ρ, fun k => ⟨hu k, labels_low_m7 _ _ ?_⟩⟩
    rw [← hu, h]
    revert k; decide
  one_le := by norm_num
  g_ge := by norm_num
  g_le := le_rfl
  sym := sym_edgesM7
  eq := m7_eq

end ThreefoldNear

namespace MinimalityExtra

open ThreefoldNear Robust

/-- **The Noperts near the Septopert**, from two facts about the Septopert alone: its shadows fit into its closed shadows only in the trivial ways, and it
is rigid to first order with the rows of the sides, at all views except the mirror normals and the six arcs. -/
theorem nopertsNearSeptopert_of
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (11 / 14) (2 / 7) edgesM7 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (11 / 14) (2 / 7) edgesM7 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM7 i) = sh Ro (edgesM7 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (4 / 11) edgesM7 u → RigidWithSides (11 / 14) (2 / 7) edgesM7 u) :
    NopertsNearSeptopert :=
  base_m7.exists_radius_walls (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) septopertIsLocallyUnique hfit
    (by rw [show (2 / 7 : ℝ) / (11 / 14) = 4 / 11 by norm_num]; exact hrig)

theorem nopertsNearSeptopertSatisfy : NopertsNearSeptopertSatisfy :=
  Base.exists_radius_of_eventually (base_m7.eventually_only_if (by norm_num) (by norm_num) (by norm_num) septopertIsLocallyUnique)

end MinimalityExtra
