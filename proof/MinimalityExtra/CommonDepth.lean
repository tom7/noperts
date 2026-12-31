module

public import MinimalityExtra
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.SidePlane

/-!
# Two parallel faces with parallel tangents at a common depth

Proof of `ParallelTangentsAtACommonDepthIsLocallyRupert`. The views are tilted a little from a direction parallel to the faces. The outline
then contains one chain of each face.

- `hasInwardMotion_of_support` is a general criterion for such views. The motion is a turn about the normal `n` of the faces, and a much smaller turn that moves the point `v` up by an
  affine function `S v`. The conditions are inequalities for the support lines of the two chains, seen from above.
- `Hidden S M u`: the points of `M` are strictly inside the shadow of `S` along `u`. The criterion allows such points.
- `chain` checks these inequalities for `S v = μ (depth - o)` plus a small multiple of a function that separates the two tangents.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.CommonDepth

/-! ### Points inside of the shadow -/

/-- The points of `M` are strictly inside the shadow of `S` along `u`. -/
def Hidden (S M : Finset ℝ³) (u : ℝ³) : Prop := ∀ v ∈ M, ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ y ∈ S, ⟪m, v⟫ < ⟪m, y⟫

theorem hidden_empty (S : Finset ℝ³) (u : ℝ³) : Hidden S ∅ u := fun v hv => absurd hv (notMem_empty v)

theorem Hidden.neg {S M : Finset ℝ³} {u : ℝ³} (h : Hidden S M u) : Hidden S M (-u) := fun v hv m m0 e =>
  h v hv m m0 (by rw [inner_neg_right] at e; linarith)

theorem Hidden.image_add {S M : Finset ℝ³} {u : ℝ³} (h : Hidden S M u) (z : ℝ³) :
    Hidden (S.image fun x => z + x) (M.image fun x => z + x) u := by
  intro v hv m m0 e
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
  obtain ⟨y, hy, l⟩ := h w hw m m0 e
  exact ⟨z + y, mem_image_of_mem _ hy, by rw [inner_add_right, inner_add_right]; linarith⟩

/-- Strictly inside is an open condition on the view. -/
theorem Hidden.eventually {S M : Finset ℝ³} {u : ℝ³} (h : Hidden S M u) : ∀ᶠ w in 𝓝 u, Hidden S M w := by
  have key : ∀ᶠ w in 𝓝 u, ∀ v ∈ M, ∀ m ∈ Metric.sphere (0 : ℝ³) 1, ⟪m, w⟫ = 0 → ∃ y ∈ S, ⟪m, v⟫ < ⟪m, y⟫ := by
    refine (eventually_all_finset M).2 fun v hv => ?_
    refine (isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
      (P := fun w m => ⟪m, w⟫ = 0 → ∃ y ∈ S, ⟪m, v⟫ < ⟪m, y⟫) fun m hm => ?_
    have m0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have c1 : IsClosed {z : ℝ³ × ℝ³ | ⟪z.2, z.1⟫ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
    have c2 : IsClosed {z : ℝ³ × ℝ³ | ∀ y ∈ S, ⟪z.2, y⟫ ≤ ⟪z.2, v⟫} := by
      have : {z : ℝ³ × ℝ³ | ∀ y ∈ S, ⟪z.2, y⟫ ≤ ⟪z.2, v⟫} = ⋂ y ∈ S, {z : ℝ³ × ℝ³ | ⟪z.2, y⟫ ≤ ⟪z.2, v⟫} := by
        ext z; simp
      rw [this]
      exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
    have bad : (u, m) ∈ ({z : ℝ³ × ℝ³ | ⟪z.2, z.1⟫ = 0} ∩ {z : ℝ³ × ℝ³ | ∀ y ∈ S, ⟪z.2, y⟫ ≤ ⟪z.2, v⟫})ᶜ := by
      rintro ⟨a, b⟩
      obtain ⟨y, hy, l⟩ := h v hv m m0 a
      exact absurd (b y hy) (not_le.2 l)
    refine Filter.mem_of_superset ((c1.inter c2).isOpen_compl.mem_nhds bad) fun z hz e => ?_
    by_contra hc
    push Not at hc
    exact hz ⟨e, hc⟩
  filter_upwards [key] with w hw v hv m m0 e
  have n0 : 0 < ‖m‖ := norm_pos_iff.2 m0
  obtain ⟨y, hy, l⟩ := hw v hv (‖m‖⁻¹ • m) (by simp [norm_smul, n0.ne']) (by rw [real_inner_smul_left, e, mul_zero])
  rw [real_inner_smul_left, real_inner_smul_left] at l
  exact ⟨y, hy, lt_of_mul_lt_mul_left l (inv_nonneg.2 n0.le)⟩

/-! ### The criterion -/

/-- **A criterion for views that are almost parallel to the faces.** `S v = ⟪B, v⟫ + s₀` is the speed upward. At a vertex `v` of the upper face, `t` is the
slope of a line that supports the near chain there; at the lower face, `-t` is the slope of a line that supports the far chain. The points of `M` are inside of
the shadow of `V`, and stay there for all views close to `u`. -/
theorem hasInwardMotion_of_support {M V : Finset ℝ³} {n u B f₁ f₂ g₁ g₂ : ℝ³} {o s₀ c : ℝ} (hn : n ≠ 0) (hu : u ≠ 0)
    (hnu : ⟪n, u⟫ = 0) (hV : ∀ v ∈ V, ⟪n, v⟫ = 0 ∨ ⟪n, v⟫ = 1)
    (hf₁ : f₁ ∈ V ∧ ⟪n, f₁⟫ = 1) (hf₂ : f₂ ∈ V ∧ ⟪n, f₂⟫ = 1) (hg₁ : g₁ ∈ V ∧ ⟪n, g₁⟫ = 0) (hg₂ : g₂ ∈ V ∧ ⟪n, g₂⟫ = 0)
    (hF : ∀ v ∈ V, ⟪n, v⟫ = 1 → ⟪cross n u, f₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, f₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, f₂⟫ → o < ⟪u, v⟫))
    (hG : ∀ v ∈ V, ⟪n, v⟫ = 0 → ⟪cross n u, g₁⟫ ≤ ⟪cross n u, v⟫ ∧ ⟪cross n u, v⟫ ≤ ⟪cross n u, g₂⟫ ∧
      (⟪cross n u, v⟫ = ⟪cross n u, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪cross n u, v⟫ = ⟪cross n u, g₂⟫ → o < ⟪u, v⟫))
    (hB : ⟪n, B⟫ = 0) (hc : 0 < c)
    (hcF : ∀ v ∈ V, ⟪n, v⟫ = 1 → ∀ t : ℝ,
      (∀ w ∈ V, ⟪n, w⟫ = 1 → t * ⟪cross n u, w⟫ - ⟪u, w⟫ ≤ t * ⟪cross n u, v⟫ - ⟪u, v⟫) →
      c * (|t| + 1) ≤ t * (⟪u, v⟫ - o) - (⟪B, v⟫ + s₀))
    (hcG : ∀ v ∈ V, ⟪n, v⟫ = 0 → ∀ t : ℝ,
      (∀ w ∈ V, ⟪n, w⟫ = 0 → t * ⟪cross n u, w⟫ + ⟪u, w⟫ ≤ t * ⟪cross n u, v⟫ + ⟪u, v⟫) →
      c * (|t| + 1) ≤ t * (⟪u, v⟫ - o) + (⟪B, v⟫ + s₀))
    (hH : Hidden V M u) :
    HasInwardMotion (V ∪ M) := by
  classical
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  set e := cross n u with he
  set N := ⟪n, n⟫ with hNd
  set U := ⟪u, u⟫ with hUd
  have hfr := SidePlane.frame hnu
  have hee : ⟪e, e⟫ = N * U := by
    have := SidePlane.cross_side hnu u
    rwa [← he] at this
  have hne : ⟪n, e⟫ = 0 := SidePlane.cross_perp_left n u
  have hue : ⟪u, e⟫ = 0 := by
    have := SidePlane.cross_depth n u u
    have h0 : ⟪cross n u, u⟫ = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [h0, neg_zero] at this
    exact this
  have hNU : 0 < N * U := mul_pos hN hU
  have hlrF : ⟪e, f₁⟫ < ⟪e, f₂⟫ := by
    refine lt_of_le_of_ne (hF f₂ hf₂.1 hf₂.2).1 fun h => ?_
    linarith [(hF f₁ hf₁.1 hf₁.2).2.2.1 rfl, (hF f₁ hf₁.1 hf₁.2).2.2.2 h]
  -- the motion: a turn about `n`, and `ε` times a turn that moves points up and down
  obtain ⟨ω', hω'⟩ := ScreenAxis.exists_turn (n := n) (b := e + N • B) hn (by
    rw [real_inner_comm]
    simp only [inner_add_right, real_inner_smul_right, hne, hB]; ring)
  set s := (o / U) • e with hs
  set r := s₀ • n with hr
  have hes : ⟪e, s⟫ = N * o := by rw [hs, real_inner_smul_right, hee]; field_simp
  have hns : ⟪n, s⟫ = 0 := by rw [hs, real_inner_smul_right, hne, mul_zero]
  have hus : ⟪u, s⟫ = 0 := by rw [hs, real_inner_smul_right, hue, mul_zero]
  have hnr : ⟪n, r⟫ = N * s₀ := by rw [hr, real_inner_smul_right, ← hNd]; ring
  -- its speed at a vertex
  set A : ℝ³ → ℝ := fun v => ⟪e, cross ω' v + r⟫ with hA
  set D : ℝ³ → ℝ := fun v => ⟪u, cross ω' v + r⟫ with hD
  set T : ℝ³ → ℝ := fun v => N * (⟪B, v⟫ + s₀) with hT
  -- all conditions for a small tilt
  have evF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ t P : ℝ, c * (|t| + 1) ≤ P → -(N * P) + ε * ((t + 0) * A v + -D v) < 0 :=
    (eventually_all_finset V).2 fun v _ => SidePlane.neg_of_margin hc hN 0 (A v) (-D v)
  have evG : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ t P : ℝ, c * (|t| + 1) ≤ P → -(N * P) + ε * ((t + 0) * A v + D v) < 0 :=
    (eventually_all_finset V).2 fun v _ => SidePlane.neg_of_margin hc hN 0 (A v) (D v)
  -- vertices of `F` below, and of `G` above: right and left ends
  have sF : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ⟪n, v⟫ = 1 →
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, v⟫ - ⟪u, g₁⟫)) ≤ a * (⟪e, v⟫ - ⟪e, g₁⟫) →
        a * (⟪e, f₂⟫ - ⟪e, v⟫) ≤ β * ε * (⟪u, v⟫ - ⟪u, f₂⟫) →
        -(a * N * (⟪u, v⟫ - o)) + β * ε * (-T v) + ε * a * A v + β * ε ^ 2 * D v < 0) ∧
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, v⟫ - ⟪u, g₁⟫)) ≤ a * (⟪e, g₁⟫ - ⟪e, v⟫) →
        a * (⟪e, v⟫ - ⟪e, f₁⟫) ≤ β * ε * (⟪u, v⟫ - ⟪u, f₁⟫) →
        -(a * N * (o - ⟪u, v⟫)) + β * ε * (-T v) + ε * a * (-A v) + β * ε ^ 2 * D v < 0) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ⟪n, v⟫ = 1
    · filter_upwards [SidePlane.neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hF v hv h).2.1)
        fun h0 => sub_pos.2 ((hF v hv h).2.2.2 (by linarith)),
        SidePlane.neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hF v hv h).1)
        fun h0 => sub_pos.2 ((hF v hv h).2.2.1 (by linarith only [h0]))] with ε k1 k2 _ using ⟨k1, k2⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have sG : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ⟪n, v⟫ = 0 →
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, f₁⟫ - ⟪u, v⟫)) ≤ a * (⟪e, v⟫ - ⟪e, f₁⟫) →
        a * (⟪e, g₂⟫ - ⟪e, v⟫) ≤ β * ε * (⟪u, g₂⟫ - ⟪u, v⟫) →
        -(a * N * (⟪u, v⟫ - o)) + β * ε * (T v) + ε * a * A v + β * ε ^ 2 * (-D v) < 0) ∧
      (∀ a β : ℝ, 0 < a → 0 ≤ β → β * (1 - ε * (⟪u, f₁⟫ - ⟪u, v⟫)) ≤ a * (⟪e, f₁⟫ - ⟪e, v⟫) →
        a * (⟪e, v⟫ - ⟪e, g₁⟫) ≤ β * ε * (⟪u, g₁⟫ - ⟪u, v⟫) →
        -(a * N * (o - ⟪u, v⟫)) + β * ε * (T v) + ε * a * (-A v) + β * ε ^ 2 * (-D v) < 0) := by
    refine (eventually_all_finset V).2 fun v hv => ?_
    by_cases h : ⟪n, v⟫ = 0
    · filter_upwards [SidePlane.neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hG v hv h).2.1)
        fun h0 => sub_pos.2 ((hG v hv h).2.2.2 (by linarith)),
        SidePlane.neg_of_side hN _ _ _ _ _ _ _ _ (sub_nonneg.2 (hG v hv h).1)
        fun h0 => sub_pos.2 ((hG v hv h).2.2.1 (by linarith only [h0]))] with ε k1 k2 _ using ⟨k1, k2⟩
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ v ∈ V, ∀ w ∈ V, ε * (⟪u, v⟫ - ⟪u, w⟫) < 1 := by
    refine (eventually_all_finset V).2 fun v _ => (eventually_all_finset V).2 fun w _ => ?_
    have hcont : Continuous fun ε : ℝ => ε * (⟪u, v⟫ - ⟪u, w⟫) := by fun_prop
    exact (hcont.continuousAt.eventually (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  -- the tilted view shows three corners
  have hdet : ∀ᶠ ε : ℝ in 𝓝[>] 0, det3 (f₂ - f₁) (g₁ - f₁) (u + (ε * U / N) • n) ≠ 0 := by
    have hcont : Continuous fun ε : ℝ => det3 (f₂ - f₁) (g₁ - f₁) (u + (ε * U / N) • n) := by
      simp only [det3]; fun_prop
    refine (hcont.continuousAt.eventually_ne (x := (0 : ℝ)) ?_).filter_mono nhdsWithin_le_nhds
    simp only [zero_mul, zero_div, zero_smul, add_zero]
    intro h0
    have h := SidePlane.det3_mul_normal hnu (f₂ - f₁) (g₁ - f₁)
    rw [h0, inner_sub_right n, inner_sub_right n, hf₁.2, hf₂.2, hg₁.2, inner_sub_right (cross n u) f₂] at h
    rw [← he] at h
    linarith
  have evH : ∀ᶠ ε : ℝ in 𝓝[>] 0, Hidden V M (u + (ε * U / N) • n) := by
    have hcont : Continuous fun ε : ℝ => u + (ε * U / N) • n := by fun_prop
    have t := hcont.tendsto 0
    simp only [zero_mul, zero_div, zero_smul, add_zero] at t
    exact (t.eventually hH.eventually).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hHε, ⟨⟨⟨⟨⟨hεF, hεG⟩, hεF'⟩, hεG'⟩, hεd⟩, hε1⟩, hε⟩ := (evH.and ((((((evF.and evG).and sF).and sG).and hdet).and ev1).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0))).exists
  have hε : 0 < ε := hε
  have hw : u + (ε * U / N) • n ≠ 0 := by
    intro h
    have h' := congrArg (fun z => ⟪u, z⟫) h
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm n u, hnu, mul_zero, add_zero, inner_zero_right] at h'
    exact hU.ne' h'
  refine EdgeShadow.hasInwardMotion_of_normals (V := V ∪ M) (ω := -n + ε • ω') (τ := s + ε • r) hw (mem_union_left _ hf₁.1) (mem_union_left _ hf₂.1)
    (mem_union_left _ hg₁.1) hεd fun v hv m hm hmw hmax => ?_
  rcases mem_union.1 hv with hv | hvM
  swap
  · have m0 : m ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨y, hy, hlt⟩ := hHε v hvM m m0 hmw
    exact absurd (hmax y (mem_union_left _ hy)) (not_le.2 hlt)
  -- coordinates of the normal
  set a := ⟪e, m⟫ / (N * U) with ha
  set t := ⟪n, m⟫ / N with ht
  have hum : ⟪u, m⟫ = -(ε * U * t) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_comm u m, real_inner_comm n m] at hmw
    rw [ht]; field_simp; field_simp at hmw; linarith only [hmw]
  have hmX : ∀ X, ⟪m, X⟫ = a * ⟪e, X⟫ + t * (⟪n, X⟫ - ε * ⟪u, X⟫) := by
    intro X
    have h := hfr m X
    rw [hum] at h
    have a1 : ⟪e, m⟫ = a * (N * U) := by rw [ha]; field_simp
    have a2 : ⟪n, m⟫ = t * N := by rw [ht]; field_simp
    rw [a1, a2] at h
    refine mul_left_cancel₀ hNU.ne' ?_
    linear_combination h
  have hnz : ¬ (a = 0 ∧ t = 0) := by
    rintro ⟨h, h'⟩
    have := hmX m
    rw [h, h', real_inner_self_eq_norm_sq, hm] at this
    norm_num at this
  -- the speed against the normal
  have hv1 : cross (-n + ε • ω') v + (s + ε • r) = (s - cross n v) + ε • (cross ω' v + r) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hev : ⟪e, s - cross n v⟫ = -(N * (⟪u, v⟫ - o)) := by
    rw [inner_sub_right, hes, SidePlane.cross_side hnu]; ring
  have hnv : ⟪n, s - cross n v⟫ = 0 := by rw [inner_sub_right, hns, SidePlane.cross_perp_left, sub_zero]
  have huv : ⟪u, s - cross n v⟫ = ⟪e, v⟫ := by rw [inner_sub_right, hus, SidePlane.cross_depth]; ring
  have hTv : ⟪n, cross ω' v + r⟫ = ⟪e, v⟫ + T v := by
    rw [inner_add_right, hω', hnr, hT]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hspeed : ⟪m, cross (-n + ε • ω') v + (s + ε • r)⟫ =
      -(a * N * (⟪u, v⟫ - o)) + t * ε * T v + ε * a * A v - t * ε ^ 2 * D v := by
    rw [hv1, inner_add_right, real_inner_smul_right, hmX, hmX, hev, hnv, huv, hTv]
    ring
  rw [hspeed]
  have hsup : ∀ y ∈ V, a * ⟪e, y⟫ + t * (⟪n, y⟫ - ε * ⟪u, y⟫) ≤ a * ⟪e, v⟫ + t * (⟪n, v⟫ - ε * ⟪u, v⟫) := fun y hy => by
    rw [← hmX, ← hmX]; exact hmax y (mem_union_left _ hy)
  rcases hV v hv with hv0 | hv1
  · -- a vertex of `G`
    rcases lt_or_ge t 0 with ht0 | ht0
    · -- the visible chain
      have hd : 0 < -t * ε := mul_pos (neg_pos.2 ht0) hε
      set t' := a / (-t * ε) with ht'
      have ea : a = -t * ε * t' := by rw [ht', mul_div_cancel₀ _ hd.ne']
      have hm' := hcG v hv hv0 t' fun w hw hw0 => by
        have h := hsup w hw
        rw [hw0, hv0, ea] at h
        refine le_of_mul_le_mul_left ?_ hd
        linarith only [h]
      have h := mul_neg_of_pos_of_neg hd (hεG v hv t' _ hm')
      refine lt_of_eq_of_lt ?_ h
      rw [ea]; simp only [hT]; ring
    · have k1 := hsup f₁ hf₁.1
      have k2 := hsup g₂ hg₂.1
      have k3 := hsup g₁ hg₁.1
      rw [hf₁.2, hv0] at k1
      rw [hg₂.2, hv0] at k2
      rw [hg₁.2, hv0] at k3
      rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
      · have := (hεG' v hv hv0).2 (-a) t (neg_pos.2 ha0) ht0 (by linarith) (by linarith only [k3])
        linarith only [this]
      · refine absurd ⟨ha0, ?_⟩ hnz
        rw [ha0] at k1
        have k5 := hε1 f₁ hf₁.1 v hv
        by_contra h
        have k6 := mul_pos (lt_of_le_of_ne ht0 (Ne.symm h)) (sub_pos.2 k5)
        linarith only [k1, k6]
      · have := (hεG' v hv hv0).1 a t ha0 ht0 (by linarith only [k1]) (by linarith only [k2])
        linarith only [this]
  · rcases lt_or_ge 0 t with ht0 | ht0
    · have hd : 0 < t * ε := mul_pos ht0 hε
      set t' := a / (t * ε) with ht'
      have ea : a = t * ε * t' := by rw [ht', mul_div_cancel₀ _ hd.ne']
      have hm' := hcF v hv hv1 t' fun w hw hw0 => by
        have h := hsup w hw
        rw [hw0, hv1, ea] at h
        refine le_of_mul_le_mul_left ?_ hd
        linarith only [h]
      have h := mul_neg_of_pos_of_neg hd (hεF v hv t' _ hm')
      refine lt_of_eq_of_lt ?_ h
      rw [ea]; simp only [hT]; ring
    · have k1 := hsup g₁ hg₁.1
      have k2 := hsup f₂ hf₂.1
      have k3 := hsup f₁ hf₁.1
      rw [hg₁.2, hv1] at k1
      rw [hf₂.2, hv1] at k2
      rw [hf₁.2, hv1] at k3
      rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
      · have := (hεF' v hv hv1).2 (-a) (-t) (neg_pos.2 ha0) (neg_nonneg.2 ht0) (by linarith only [k1]) (by linarith only [k3])
        linarith only [this]
      · refine absurd ⟨ha0, ?_⟩ hnz
        rw [ha0] at k1
        have k5 := hε1 v hv g₁ hg₁.1
        by_contra h
        have k6 := mul_neg_of_neg_of_pos (lt_of_le_of_ne ht0 h) (sub_pos.2 k5)
        linarith only [k1, k6]
      · have := (hεF' v hv hv1).1 a (-t) ha0 (neg_nonneg.2 ht0) (by linarith only [k1]) (by linarith only [k2])
        linarith only [this]

/-- A linear function that is positive on a closed set `S` of slopes, and grows where `S` is not bounded, has a margin. -/
theorem exists_margin {S : Set ℝ} (hS : IsClosed S) {Y T : ℝ} (h : ∀ t ∈ S, 0 < t * Y - T) (h1 : 0 < Y ∨ BddAbove S)
    (h2 : Y < 0 ∨ BddBelow S) : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ S, c * (|t| + 1) ≤ t * Y - T := by
  have up : ∃ M : ℝ, 0 < M ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ S, M ≤ t → c * (|t| + 1) ≤ t * Y - T := by
    rcases h1 with hY | ⟨B, hB⟩
    · refine ⟨2 * |T| / Y + 1, by positivity, Y / 2, by linarith, fun t _ ht => ?_⟩
      have e : 2 * |T| / Y * Y = 2 * |T| := div_mul_cancel₀ _ hY.ne'
      have k := mul_le_mul_of_nonneg_right ht hY.le
      have t0 : 0 ≤ t := le_trans (by positivity) ht
      rw [abs_of_nonneg t0]
      linarith [le_abs_self T, abs_nonneg T]
    · exact ⟨|B| + 1, by positivity, 1, one_pos, fun t ht hM => absurd (hB ht) (by linarith [le_abs_self B])⟩
  have down : ∃ M : ℝ, 0 < M ∧ ∃ c : ℝ, 0 < c ∧ ∀ t ∈ S, t ≤ -M → c * (|t| + 1) ≤ t * Y - T := by
    rcases h2 with hY | ⟨B, hB⟩
    · have hY' : 0 < -Y := by linarith
      refine ⟨2 * |T| / -Y + 1, by positivity, -Y / 2, by linarith, fun t _ ht => ?_⟩
      have e : 2 * |T| / -Y * -Y = 2 * |T| := div_mul_cancel₀ _ hY'.ne'
      have k := mul_le_mul_of_nonneg_right (neg_le_neg ht) hY'.le
      have t0 : t ≤ 0 := ht.trans (neg_nonpos.2 (by positivity))
      rw [abs_of_nonpos t0]
      linarith [le_abs_self T, abs_nonneg T]
    · exact ⟨|B| + 1, by positivity, 1, one_pos, fun t ht hM => absurd (hB ht) (by linarith [neg_abs_le B])⟩
  obtain ⟨M, hM, c, hc, hu⟩ := up
  obtain ⟨M', hM', c', hc', hd⟩ := down
  have hK : IsCompact (S ∩ Set.Icc (-M') M) := isCompact_Icc.inter_left hS
  obtain ⟨c₀, hc₀, hm⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ t ∈ S ∩ Set.Icc (-M') M, c₀ * (|t| + 1) ≤ t * Y - T := by
    rcases (S ∩ Set.Icc (-M') M).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, by simp [h0]⟩
    · obtain ⟨t₀, ht₀, hmin⟩ := hK.exists_isMinOn h0 (f := fun t => (t * Y - T) / (|t| + 1))
        (Continuous.continuousOn (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity))
      refine ⟨(t₀ * Y - T) / (|t₀| + 1), div_pos (h t₀ ht₀.1) (by positivity), fun t ht => ?_⟩
      exact (le_div_iff₀ (by positivity)).1 (hmin ht)
  refine ⟨min c₀ (min c c'), lt_min hc₀ (lt_min hc hc'), fun t ht => ?_⟩
  have pos : 0 ≤ |t| + 1 := by positivity
  rcases le_total M t with a | a
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) pos).trans (hu t ht a)
  rcases le_total t (-M') with b | b
  · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) pos).trans (hd t ht b)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) pos).trans (hm t ⟨ht, b, a⟩)

/-- **One chain.** Take the point where the tangent of slope `μ` touches the chain as the origin. The left end `(Xl, Yl)` is less deep. The vertex `(X, Y)` is on a line of slope
`t` that supports the chain. Then `(t - μ) Y ≥ 0`, and equality is possible only on the tangent; there, `φ` helps. -/
theorem chain {μ Xl Yl X Y φ : ℝ} (hl : Xl < 0) (hYl : Yl < 0) (h1 : μ * Xl ≤ Yl) (hX : Xl ≤ X) (hv : μ * X ≤ Y)
    (hφ : Y = μ * X → φ < 0) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : ℝ, Y ≤ t * X → Y + t * (Xl - X) ≤ Yl → δ * φ < (t - μ) * Y := by
  have hμ : 0 < μ := by
    by_contra! h
    linarith [mul_nonneg_of_nonpos_of_nonpos h hl.le]
  have hneg : ∀ t : ℝ, Y ≤ t * X → Y + t * (Xl - X) ≤ Yl → X < 0 → Y < 0 := fun t a b hX0 => by
    rcases le_or_gt t 0 with ht | ht
    · linarith [mul_nonneg_of_nonpos_of_nonpos ht (sub_nonpos.2 hX)]
    · linarith [mul_neg_of_pos_of_neg ht hX0]
  have hzero : ∀ t : ℝ, Y ≤ t * X → X = 0 → Y = 0 := fun t a h => by
    subst h; linarith
  have weak : ∀ t : ℝ, Y ≤ t * X → Y + t * (Xl - X) ≤ Yl → 0 ≤ (t - μ) * Y := fun t a b => by
    have k : 0 ≤ (t - μ) * X := by linarith
    rcases lt_trichotomy X 0 with h | h | h
    · have : t - μ ≤ 0 := by by_contra! h'; linarith [mul_neg_of_pos_of_neg h' h]
      exact mul_nonneg_of_nonpos_of_nonpos this (hneg t a b h).le
    · rw [hzero t a h, mul_zero]
    · exact mul_nonneg (nonneg_of_mul_nonneg_left k h) ((mul_pos hμ h).le.trans hv)
  rcases lt_or_ge φ 0 with h | h
  · filter_upwards [self_mem_nhdsWithin] with δ hδ t a b
    exact (mul_neg_of_pos_of_neg hδ h).trans_le (weak t a b)
  have hg : 0 < Y - μ * X := sub_pos.2 (lt_of_le_of_ne hv fun e => absurd (hφ e.symm) (not_lt.2 h))
  -- the margin
  suffices H : ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, Y ≤ t * X → Y + t * (Xl - X) ≤ Yl → κ ≤ (t - μ) * Y by
    obtain ⟨κ, hκ, H⟩ := H
    filter_upwards [Ioo_mem_nhdsGT (show 0 < κ / (φ + 1) by positivity)] with δ hδ t a b
    have := (lt_div_iff₀ (show 0 < φ + 1 by linarith)).1 hδ.2
    linarith [H t a b, hδ.1]
  rcases lt_trichotomy X 0 with hX0 | hX0 | hX0
  · by_cases hY : Y < 0
    · refine ⟨min (μ / 2 * (Y - μ * X)) (μ / 2 * -Y), lt_min (by positivity) (mul_pos (by linarith) (by linarith)), fun t a b => ?_⟩
      rcases le_total (μ / 2) t with ht | ht
      · refine (min_le_left _ _).trans ?_
        have t0 : 0 < t := by linarith
        have k1 : Y - μ * X ≤ (μ - t) * -X := by linarith
        have k2 : 0 ≤ μ - t := by
          by_contra! h'
          linarith [mul_neg_of_neg_of_pos h' (neg_pos.2 hX0)]
        have k3 := mul_le_mul_of_nonneg_left k1 t0.le
        have k4 := mul_le_mul_of_nonneg_left (show t * -X ≤ -Y by linarith) k2
        have k5 := mul_le_mul_of_nonneg_right ht hg.le
        linarith
      · refine (min_le_right _ _).trans ?_
        have := mul_le_mul_of_nonneg_right (show μ / 2 ≤ μ - t by linarith) (show 0 ≤ -Y by linarith)
        linarith
    · exact ⟨1, one_pos, fun t a b => absurd (hneg t a b hX0) hY⟩
  · refine ⟨1, one_pos, fun t a _ => ?_⟩
    rw [hzero t a hX0, hX0] at hg
    linarith
  · refine ⟨μ * (Y - μ * X), mul_pos hμ hg, fun t a b => ?_⟩
    have k1 : Y - μ * X ≤ (t - μ) * X := by linarith
    have k2 : 0 ≤ t - μ := nonneg_of_mul_nonneg_left (hg.le.trans k1) hX0
    have k3 := mul_le_mul_of_nonneg_left hv k2
    have k4 := mul_le_mul_of_nonneg_left k1 hμ.le
    linarith

/-- If all vertices over the left end are less deep than `o`, then so are all points of the edge over it. -/
theorem end_lt {F : Finset ℝ³} {e u P : ℝ³} {x₀ o : ℝ} (hF : ∀ v ∈ F, x₀ ≤ ⟪e, v⟫ ∧ (⟪e, v⟫ = x₀ → ⟪u, v⟫ < o))
    (hP : P ∈ convexHull ℝ (F : Set ℝ³)) (h : ⟪e, P⟫ = x₀) : ⟪u, P⟫ < o := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ v ∈ F, ⟪u, v⟫ - K * (⟪e, v⟫ - x₀) < o := by
    refine Eventually.exists (f := atTop) ((eventually_all_finset F).2 fun v hv => ?_)
    rcases (hF v hv).1.eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun K => ?_
      rw [← h0, sub_self, mul_zero, sub_zero]
      exact (hF v hv).2 h0.symm
    · filter_upwards [eventually_gt_atTop ((⟪u, v⟫ - o) / (⟪e, v⟫ - x₀))] with K hK
      have := (div_lt_iff₀ (sub_pos.2 h0)).1 hK
      linarith
  have hc : Convex ℝ {v : ℝ³ | ⟪u - K • e, v⟫ < o - K * x₀} := convex_halfSpace_lt (innerₛₗ ℝ (u - K • e)).isLinear _
  have hs : (F : Set ℝ³) ⊆ {v : ℝ³ | ⟪u - K • e, v⟫ < o - K * x₀} := fun v hv => by
    have := hK v hv
    simp only [Set.mem_ofPred_eq, inner_sub_left, real_inner_smul_left]
    linarith
  have := convexHull_min hs hc hP
  simp only [Set.mem_ofPred_eq, inner_sub_left, real_inner_smul_left, h] at this
  linarith

theorem le_of_mem_hull {F : Finset ℝ³} {m P : ℝ³} {a : ℝ} (h : ∀ v ∈ F, ⟪m, v⟫ ≤ a) (hP : P ∈ convexHull ℝ (F : Set ℝ³)) : ⟪m, P⟫ ≤ a :=
  convexHull_min (t := {y | ⟪m, y⟫ ≤ a}) h (convex_halfSpace_le (innerₛₗ ℝ m).isLinear _) hP

theorem bddAbove_slopes {F : Finset ℝ³} {x y : ℝ³ → ℝ} {v r : ℝ³} (hr : r ∈ F) (h : x v < x r) :
    BddAbove {t : ℝ | ∀ w ∈ F, t * x w - y w ≤ t * x v - y v} := by
  refine ⟨(y r - y v) / (x r - x v), fun t ht => ?_⟩
  rw [le_div_iff₀ (sub_pos.2 h)]
  linarith [ht r hr]

theorem bddBelow_slopes {F : Finset ℝ³} {x y : ℝ³ → ℝ} {v l : ℝ³} (hl : l ∈ F) (h : x l < x v) :
    BddBelow {t : ℝ | ∀ w ∈ F, t * x w - y w ≤ t * x v - y v} := by
  refine ⟨(y v - y l) / (x v - x l), fun t ht => ?_⟩
  rw [div_le_iff₀ (sub_pos.2 h)]
  linarith [ht l hl]

/-- The margin at one vertex of a chain. `(x, y)` are the coordinates on the screen from above. -/
theorem margin_vertex {F : Finset ℝ³} {x y : ℝ³ → ℝ} {l r v : ℝ³} {o s : ℝ} (hl : l ∈ F) (hr : r ∈ F)
    (hx : x l ≤ x v ∧ x v ≤ x r) (hyl : x v = x l → y v < o) (hyr : x v = x r → o < y v)
    (h : ∀ t : ℝ, (∀ w ∈ F, t * x w - y w ≤ t * x v - y v) → s < t * (y v - o)) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ t : ℝ, (∀ w ∈ F, t * x w - y w ≤ t * x v - y v) → c * (|t| + 1) ≤ t * (y v - o) - s := by
  have hS : IsClosed {t : ℝ | ∀ w ∈ F, t * x w - y w ≤ t * x v - y v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨c, hc, H⟩ := exists_margin hS (Y := y v - o) (T := s) (fun t ht => sub_pos.2 (h t ht))
    (hx.2.eq_or_lt.imp (fun h => sub_pos.2 (hyr h)) (bddAbove_slopes hr))
    (hx.1.eq_or_lt.imp (fun h => sub_neg.2 (hyl h.symm)) (bddBelow_slopes hl))
  filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' t ht
  exact (mul_le_mul_of_nonneg_right hc'.2.le (by positivity)).trans (H t ht)

/-- The case where the tangents are different lines, and the upper face `F` is seen with its near chain. -/
theorem of_distinct_tangents {F G : Finset ℝ³} {n u b P Q : ℝ³} {o : ℝ} (hn : n ≠ 0) (hu : u ≠ 0) (hnu : ⟪n, u⟫ = 0)
    (hF1 : ∀ v ∈ F, ⟪n, v⟫ = 1) (hG0 : ∀ v ∈ G, ⟪n, v⟫ = 0)
    (hFr : ∀ v ∈ F, (∀ w ∈ F, ⟪cross n u, w⟫ ≤ ⟪cross n u, v⟫) → o < ⟪u, v⟫)
    (hFl : ∀ v ∈ F, (∀ w ∈ F, ⟪cross n u, v⟫ ≤ ⟪cross n u, w⟫) → ⟪u, v⟫ < o)
    (hGr : ∀ v ∈ G, (∀ w ∈ G, ⟪cross n u, w⟫ ≤ ⟪cross n u, v⟫) → o < ⟪u, v⟫)
    (hGl : ∀ v ∈ G, (∀ w ∈ G, ⟪cross n u, v⟫ ≤ ⟪cross n u, w⟫) → ⟪u, v⟫ < o)
    (hbn : ⟪b, n⟫ = 0) (hbu : 0 < ⟪b, u⟫) (hP : P ∈ convexHull ℝ (F : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (G : Set ℝ³))
    (hPo : ⟪u, P⟫ = o) (hQo : ⟪u, Q⟫ = o) (hPb : ∀ v ∈ F, ⟪b, P⟫ ≤ ⟪b, v⟫) (hQb : ∀ v ∈ G, ⟪b, v⟫ ≤ ⟪b, Q⟫)
    (hne : ⟪b, P⟫ ≠ ⟪b, Q⟫) : HasInwardMotion (F ∪ G) := by
  classical
  have neF : F.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨P, hP⟩
  have neG : G.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨Q, hQ⟩
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  set e := cross n u with he
  obtain ⟨f₁, hf₁, f₁l⟩ := F.exists_min_image (fun v => ⟪e, v⟫) neF
  obtain ⟨f₂, hf₂, f₂r⟩ := F.exists_max_image (fun v => ⟪e, v⟫) neF
  obtain ⟨g₁, hg₁, g₁l⟩ := G.exists_min_image (fun v => ⟪e, v⟫) neG
  obtain ⟨g₂, hg₂, g₂r⟩ := G.exists_max_image (fun v => ⟪e, v⟫) neG
  have eF : ∀ v ∈ F, ⟪e, f₁⟫ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ ⟪e, f₂⟫ ∧ (⟪e, v⟫ = ⟪e, f₁⟫ → ⟪u, v⟫ < o) ∧ (⟪e, v⟫ = ⟪e, f₂⟫ → o < ⟪u, v⟫) :=
    fun v hv => ⟨f₁l v hv, f₂r v hv, fun h => hFl v hv fun w hw => h.le.trans (f₁l w hw), fun h => hFr v hv fun w hw => (f₂r w hw).trans h.ge⟩
  have eG : ∀ v ∈ G, ⟪e, g₁⟫ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ ⟪e, g₂⟫ ∧ (⟪e, v⟫ = ⟪e, g₁⟫ → ⟪u, v⟫ < o) ∧ (⟪e, v⟫ = ⟪e, g₂⟫ → o < ⟪u, v⟫) :=
    fun v hv => ⟨g₁l v hv, g₂r v hv, fun h => hGl v hv fun w hw => h.le.trans (g₁l w hw), fun h => hGr v hv fun w hw => (g₂r w hw).trans h.ge⟩
  -- the tangents have the slope `μ`
  obtain ⟨μ, κ, hκ, hb⟩ : ∃ μ κ : ℝ, 0 < κ ∧ ∀ v, κ * ⟪b, v⟫ = ⟪u, v⟫ - μ * ⟪e, v⟫ := by
    rw [real_inner_comm] at hbu
    refine ⟨-(⟪e, b⟫ / (⟪n, n⟫ * ⟪u, b⟫)), ⟪u, u⟫ / ⟪u, b⟫, div_pos hU hbu, fun v => ?_⟩
    have h := SidePlane.frame hnu b v
    rw [real_inner_comm b n, hbn, zero_mul, mul_zero, add_zero, ← he] at h
    field_simp
    linarith
  -- the ends, seen from the points `P` and `Q`
  have Pl : ⟪e, f₁⟫ < ⟪e, P⟫ := by
    have h1 := le_of_mem_hull (m := -e) (a := -⟪e, f₁⟫) (fun v hv => by rw [inner_neg_left]; linarith [f₁l v hv]) hP
    rw [inner_neg_left] at h1
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    linarith [end_lt (fun v hv => ⟨(eF v hv).1, (eF v hv).2.2.1⟩) hP h.symm]
  have Qr : ⟪e, Q⟫ < ⟪e, g₂⟫ := by
    refine lt_of_le_of_ne (le_of_mem_hull g₂r hQ) fun h => ?_
    have := end_lt (F := G) (e := -e) (u := -u) (P := Q) (x₀ := -⟪e, g₂⟫) (o := -o) (fun v hv => by
      simp only [inner_neg_left, neg_le_neg_iff, neg_inj, neg_lt_neg_iff]
      exact ⟨(eG v hv).2.1, (eG v hv).2.2.2⟩) hQ (by rw [inner_neg_left, h])
    rw [inner_neg_left] at this
    linarith
  set βP := ⟪b, P⟫ with hβP
  set βQ := ⟪b, Q⟫ with hβQ
  have hsq : 0 < (βQ - βP) * (βQ - βP) := mul_self_pos.2 (sub_ne_zero.2 (Ne.symm hne))
  set φ : ℝ³ → ℝ := fun v => (βQ - βP) * (⟪b, v⟫ - (βP + βQ) / 2) with hφ
  have bP := hb P
  have bQ := hb Q
  rw [hPo] at bP
  rw [hQo] at bQ
  have cF : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ, ⟪u, v⟫ - o ≤ t * (⟪e, v⟫ - ⟪e, P⟫) →
      (⟪u, v⟫ - o) + t * ((⟪e, f₁⟫ - ⟪e, P⟫) - (⟪e, v⟫ - ⟪e, P⟫)) ≤ ⟪u, f₁⟫ - o → δ * φ v < (t - μ) * (⟪u, v⟫ - o) := by
    refine (eventually_all_finset F).2 fun v hv => ?_
    have k1 := mul_le_mul_of_nonneg_left (hPb f₁ hf₁) hκ.le
    have k2 := mul_le_mul_of_nonneg_left (hPb v hv) hκ.le
    refine chain (sub_neg.2 Pl) (sub_neg.2 ((eF f₁ hf₁).2.2.1 rfl)) (by linarith [hb f₁]) (by linarith [f₁l v hv]) (by linarith [hb v]) fun h => ?_
    have : ⟪b, v⟫ = βP := mul_left_cancel₀ hκ.ne' (by linarith [hb v])
    simp only [hφ, this]
    linarith
  have cG : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ v ∈ G, ∀ t : ℝ, -(⟪u, v⟫ - o) ≤ t * -(⟪e, v⟫ - ⟪e, Q⟫) →
      -(⟪u, v⟫ - o) + t * (-(⟪e, g₂⟫ - ⟪e, Q⟫) - -(⟪e, v⟫ - ⟪e, Q⟫)) ≤ -(⟪u, g₂⟫ - o) → δ * -φ v < (t - μ) * -(⟪u, v⟫ - o) := by
    refine (eventually_all_finset G).2 fun v hv => ?_
    have k1 := mul_le_mul_of_nonneg_left (hQb g₂ hg₂) hκ.le
    have k2 := mul_le_mul_of_nonneg_left (hQb v hv) hκ.le
    refine chain (by linarith) (by linarith [(eG g₂ hg₂).2.2.2 rfl]) (by linarith [hb g₂]) (by linarith [g₂r v hv]) (by linarith [hb v]) fun h => ?_
    have : ⟪b, v⟫ = βQ := mul_left_cancel₀ hκ.ne' (by linarith [hb v])
    simp only [hφ, this]
    linarith
  obtain ⟨δ, hδF, hδG⟩ := (cF.and cG).exists
  -- the speed upward
  set S : ℝ³ → ℝ := fun v => μ * (⟪u, v⟫ - o) + δ * φ v with hS
  have mF : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ v ∈ F, ∀ t : ℝ, (∀ w ∈ F, t * ⟪e, w⟫ - ⟪u, w⟫ ≤ t * ⟪e, v⟫ - ⟪u, v⟫) →
      c * (|t| + 1) ≤ t * (⟪u, v⟫ - o) - S v := by
    refine (eventually_all_finset F).2 fun v hv => ?_
    refine margin_vertex (x := fun v => ⟪e, v⟫) (y := fun v => ⟪u, v⟫) hf₁ hf₂ ⟨(eF v hv).1, (eF v hv).2.1⟩ (eF v hv).2.2.1
      (eF v hv).2.2.2 fun t ht => ?_
    have h1 := le_of_mem_hull (m := t • e - u) (fun w hw => by
      rw [inner_sub_left, real_inner_smul_left]; exact ht w hw) hP
    rw [inner_sub_left, real_inner_smul_left, hPo] at h1
    have h2 := hδF v hv t (by linarith) (by linarith [ht f₁ hf₁])
    simp only [hS]
    linarith
  have mG : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ v ∈ G, ∀ t : ℝ, (∀ w ∈ G, t * ⟪e, w⟫ - ⟪-u, w⟫ ≤ t * ⟪e, v⟫ - ⟪-u, v⟫) →
      c * (|-t| + 1) ≤ -t * (⟪-u, v⟫ - -o) - -S v := by
    refine (eventually_all_finset G).2 fun v hv => ?_
    have h := margin_vertex (F := G) (x := fun v => ⟪-e, v⟫) (y := fun v => ⟪-u, v⟫) (l := g₂) (r := g₁) (v := v) (o := -o) (s := -S v) hg₂ hg₁
      (by simp only [inner_neg_left, neg_le_neg_iff]; exact ⟨(eG v hv).2.1, (eG v hv).1⟩)
      (by simp only [inner_neg_left, neg_inj, neg_lt_neg_iff]; exact (eG v hv).2.2.2)
      (by simp only [inner_neg_left, neg_inj, neg_lt_neg_iff]; exact (eG v hv).2.2.1) fun t ht => by
        simp only [inner_neg_left] at ht ⊢
        have h1 := le_of_mem_hull (m := u - t • e) (a := ⟪u, v⟫ - t * ⟪e, v⟫) (fun w hw => by
          rw [inner_sub_left, real_inner_smul_left]; linarith [ht w hw]) hQ
        rw [inner_sub_left, real_inner_smul_left, hQo] at h1
        have h2 := hδG v hv t (by linarith) (by linarith [ht g₂ hg₂])
        simp only [hS]
        linarith
    filter_upwards [h] with c hc t ht
    refine hc (-t) fun w hw => ?_
    have := ht w hw
    simp only [inner_neg_left] at this ⊢
    linarith
  obtain ⟨c, ⟨hcF, hcG⟩, hc⟩ := ((mF.and mG).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have mV : ∀ v ∈ F ∪ G, (v ∈ F ∧ ⟪n, v⟫ = 1) ∨ (v ∈ G ∧ ⟪n, v⟫ = 0) := fun v hv =>
    (mem_union.1 hv).imp (fun h => ⟨h, hF1 v h⟩) fun h => ⟨h, hG0 v h⟩
  have toF : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 1 → v ∈ F := fun v hv h => by
    rcases mV v hv with h' | h'
    · exact h'.1
    · rw [h'.2] at h; norm_num at h
  have toG : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 0 → v ∈ G := fun v hv h => by
    rcases mV v hv with h' | h'
    · rw [h'.2] at h; norm_num at h
    · exact h'.1
  have sS : ∀ v, ⟪μ • u + (δ * (βQ - βP)) • b, v⟫ + (-(μ * o) - δ * (βQ - βP) * ((βP + βQ) / 2)) = S v := fun v => by
    simp only [hS, hφ, inner_add_left, real_inner_smul_left]; ring
  rw [← union_empty (F ∪ G)]
  refine hasInwardMotion_of_support (M := ∅) (B := μ • u + (δ * (βQ - βP)) • b) (s₀ := -(μ * o) - δ * (βQ - βP) * ((βP + βQ) / 2)) (c := c) (o := o) hn hu hnu
    (fun v hv => (mV v hv).symm.imp (fun h => h.2) fun h => h.2)
    ⟨mem_union_left _ hf₁, hF1 _ hf₁⟩ ⟨mem_union_left _ hf₂, hF1 _ hf₂⟩ ⟨mem_union_right _ hg₁, hG0 _ hg₁⟩ ⟨mem_union_right _ hg₂, hG0 _ hg₂⟩
    (fun v hv h => eF v (toF v hv h)) (fun v hv h => eG v (toG v hv h))
    (by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hnu, real_inner_comm, hbn]; ring) hc
    (fun v hv h t ht => ?_) (fun v hv h t ht => ?_) (hidden_empty _ _)
  · rw [sS]
    exact hcF v (toF v hv h) t fun w hw => ht w (mem_union_left _ hw) (hF1 w hw)
  · rw [sS]
    have := hcG v (toG v hv h) t fun w hw => by
      have := ht w (mem_union_right _ hw) (hG0 w hw)
      rw [inner_neg_left, inner_neg_left]; linarith
    rw [inner_neg_left, abs_neg] at this
    linarith

theorem cross_neg_right' (n u : ℝ³) : cross n (-u) = -cross n u := by ext i; fin_cases i <;> simp [cross] <;> ring

/-- Both views, and also the case where the tangents are one line. -/
theorem normalized {F G : Finset ℝ³} {n u b P Q : ℝ³} {o : ℝ} (hnu : ⟪n, u⟫ = 0)
    (hF1 : ∀ v ∈ F, ⟪n, v⟫ = 1) (hG0 : ∀ v ∈ G, ⟪n, v⟫ = 0)
    (hFr : ∀ v ∈ F, (∀ w ∈ F, ⟪cross n u, w⟫ ≤ ⟪cross n u, v⟫) → o < ⟪u, v⟫)
    (hFl : ∀ v ∈ F, (∀ w ∈ F, ⟪cross n u, v⟫ ≤ ⟪cross n u, w⟫) → ⟪u, v⟫ < o)
    (hGr : ∀ v ∈ G, (∀ w ∈ G, ⟪cross n u, w⟫ ≤ ⟪cross n u, v⟫) → o < ⟪u, v⟫)
    (hGl : ∀ v ∈ G, (∀ w ∈ G, ⟪cross n u, v⟫ ≤ ⟪cross n u, w⟫) → ⟪u, v⟫ < o)
    (hbn : ⟪b, n⟫ = 0) (hP : P ∈ convexHull ℝ (F : Set ℝ³)) (hQ : Q ∈ convexHull ℝ (G : Set ℝ³))
    (hPo : ⟪u, P⟫ = o) (hQo : ⟪u, Q⟫ = o) (hPb : ∀ v ∈ F, ⟪b, P⟫ ≤ ⟪b, v⟫) (hQb : ∀ v ∈ G, ⟪b, v⟫ ≤ ⟪b, Q⟫)
    (heq : ⟪b, P⟫ = ⟪b, Q⟫ → (∃ v ∈ F, ⟪b, P⟫ < ⟪b, v⟫) ∧ ∃ v ∈ G, ⟪b, v⟫ < ⟪b, Q⟫) : IsLocallyRupert (F ∪ G) := by
  classical
  have neF : F.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨P, hP⟩
  have neG : G.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨Q, hQ⟩
  obtain ⟨f₁, hf₁, f₁l⟩ := F.exists_min_image (fun v => ⟪cross n u, v⟫) neF
  obtain ⟨f₂, hf₂, f₂r⟩ := F.exists_max_image (fun v => ⟪cross n u, v⟫) neF
  obtain ⟨g₁, hg₁, g₁l⟩ := G.exists_min_image (fun v => ⟪cross n u, v⟫) neG
  obtain ⟨g₂, hg₂, g₂r⟩ := G.exists_max_image (fun v => ⟪cross n u, v⟫) neG
  have hn : n ≠ 0 := by
    rintro rfl
    have := hF1 f₁ hf₁
    simp at this
  have hu : u ≠ 0 := by
    rintro rfl
    have h1 := hFl f₁ hf₁ f₁l
    have h2 := hFr f₂ hf₂ f₂r
    simp only [inner_zero_left] at h1 h2
    linarith
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  -- the tangents are not parallel to the view
  have hbu : ⟪b, u⟫ ≠ 0 := by
    intro h0
    have hb : ∀ v, ⟪n, n⟫ * ⟪u, u⟫ * ⟪b, v⟫ = ⟪cross n u, b⟫ * ⟪cross n u, v⟫ := fun v => by
      have h := SidePlane.frame hnu b v
      rw [real_inner_comm b n, hbn, real_inner_comm b u, h0] at h
      linarith
    have hNU := mul_pos hN hU
    rcases lt_trichotomy ⟪cross n u, b⟫ 0 with h | h | h
    · -- `P` is over the right end of `F`
      have hr : ∀ v ∈ F, ⟪cross n u, v⟫ ≤ ⟪cross n u, P⟫ := fun v hv => by
        have := mul_le_mul_of_nonneg_left (hPb v hv) hNU.le
        rw [hb, hb] at this
        by_contra! h'
        linarith [mul_lt_mul_of_neg_left h' h]
      have := end_lt (F := F) (e := -cross n u) (u := -u) (P := P) (x₀ := -⟪cross n u, P⟫) (o := -o) (fun v hv => by
        simp only [inner_neg_left, neg_le_neg_iff, neg_inj, neg_lt_neg_iff]
        exact ⟨hr v hv, fun e => hFr v hv fun w hw => (hr w hw).trans e.ge⟩) hP (inner_neg_left _ _)
      rw [inner_neg_left] at this
      linarith
    · have z : ∀ v, ⟪b, v⟫ = 0 := fun v => (mul_eq_zero.1 ((hb v).trans (by rw [h, zero_mul]))).resolve_left hNU.ne'
      obtain ⟨⟨v, -, hv⟩, -⟩ := heq (by rw [z, z])
      rw [z, z] at hv
      exact lt_irrefl _ hv
    · have hr : ∀ v ∈ F, ⟪cross n u, P⟫ ≤ ⟪cross n u, v⟫ := fun v hv => by
        have := mul_le_mul_of_nonneg_left (hPb v hv) hNU.le
        rw [hb, hb] at this
        exact le_of_mul_le_mul_left this h
      have := end_lt (F := F) (e := cross n u) (u := u) (P := P) (x₀ := ⟪cross n u, P⟫) (o := o) (fun v hv =>
        ⟨hr v hv, fun e => hFl v hv fun w hw => e.le.trans (hr w hw)⟩) hP rfl
      linarith
  by_cases hne : ⟪b, P⟫ = ⟪b, Q⟫
  · obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := heq hne
    have mF : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 1 → v ∈ F := fun v hv h => (mem_union.1 hv).resolve_right fun h' => by
      rw [hG0 v h'] at h; norm_num at h
    have mG : ∀ v ∈ F ∪ G, ⟪n, v⟫ = 0 → v ∈ G := fun v hv h => (mem_union.1 hv).resolve_left fun h' => by
      rw [hF1 v h'] at h; norm_num at h
    refine MinimalityExtra.endsOnTwoSidesOfAPlaneIsLocallyRupert (F ∪ G) n u b f₁ f₂ g₁ g₂ p q o ⟪b, P⟫ hnu
      (fun v hv => (mem_union.1 hv).symm.imp (hG0 v) (hF1 v)) ⟨mem_union_left _ hf₁, hF1 _ hf₁⟩ ⟨mem_union_left _ hf₂, hF1 _ hf₂⟩
      ⟨mem_union_right _ hg₁, hG0 _ hg₁⟩ ⟨mem_union_right _ hg₂, hG0 _ hg₂⟩ (fun v hv h => ?_) (fun v hv h => ?_) hbn hbu (hPb _ hf₁) (hPb _ hf₂)
      (hne ▸ hQb _ hg₁) (hne ▸ hQb _ hg₂) ⟨mem_union_left _ hp, hF1 _ hp⟩ hp' ⟨mem_union_right _ hq, hG0 _ hq⟩ (hne ▸ hq')
    · have hv := mF v hv h
      exact ⟨f₁l v hv, f₂r v hv, fun h => hFl v hv fun w hw => le_trans h.le (f₁l w hw), fun h => hFr v hv fun w hw => le_trans (f₂r w hw) h.ge⟩
    · have hv := mG v hv h
      exact ⟨g₁l v hv, g₂r v hv, fun h => hGl v hv fun w hw => le_trans h.le (g₁l w hw), fun h => hGr v hv fun w hw => le_trans (g₂r w hw) h.ge⟩
  rcases lt_or_gt_of_ne hbu with h | h
  · -- look from behind
    refine (of_distinct_tangents (u := -u) (o := -o) hn (neg_ne_zero.2 hu) (by rw [inner_neg_right, hnu, neg_zero]) hF1 hG0 ?_ ?_ ?_ ?_ hbn
      (by rw [inner_neg_right]; linarith) hP hQ (by rw [inner_neg_left, hPo]) (by rw [inner_neg_left, hQo]) hPb hQb hne).isLocallyRupert <;>
    simp only [cross_neg_right', inner_neg_left, neg_le_neg_iff, neg_lt_neg_iff]
    exacts [hFl, hFr, hGl, hGr]
  · exact (of_distinct_tangents hn hu hnu hF1 hG0 hFr hFl hGr hGl hbn h hP hQ hPo hQo hPb hQb hne).isLocallyRupert

end Minimality.CommonDepth

namespace MinimalityExtra

/-- The case that `F` is the higher face. -/
theorem parallelTangents_aux {F G : Finset ℝ³} {n l m p q : ℝ³} {a b c : ℝ} (hab : b < a) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b)
    (hnl : ⟪n, l⟫ = 0)
    (hFr : ∀ x ∈ F, (∀ y ∈ F, ⟪l, y⟫ ≤ ⟪l, x⟫) → c < ⟪cross n l, x⟫) (hFl : ∀ x ∈ F, (∀ y ∈ F, ⟪l, x⟫ ≤ ⟪l, y⟫) → ⟪cross n l, x⟫ < c)
    (hGr : ∀ x ∈ G, (∀ y ∈ G, ⟪l, y⟫ ≤ ⟪l, x⟫) → c < ⟪cross n l, x⟫) (hGl : ∀ x ∈ G, (∀ y ∈ G, ⟪l, x⟫ ≤ ⟪l, y⟫) → ⟪cross n l, x⟫ < c)
    (hmn : ⟪m, n⟫ = 0) (hp : p ∈ convexHull ℝ (F : Set ℝ³)) (hq : q ∈ convexHull ℝ (G : Set ℝ³)) (hpc : ⟪cross n l, p⟫ = c) (hqc : ⟪cross n l, q⟫ = c)
    (hpm : ∀ x ∈ F, ⟪m, p⟫ ≤ ⟪m, x⟫) (hqm : ∀ x ∈ G, ⟪m, x⟫ ≤ ⟪m, q⟫)
    (heq : ⟪m, p⟫ = ⟪m, q⟫ → (∃ x ∈ F, ⟪m, p⟫ < ⟪m, x⟫) ∧ ∃ x ∈ G, ⟪m, x⟫ < ⟪m, q⟫) : IsLocallyRupert (F ∪ G) := by
  classical
  have neF : F.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨p, hp⟩
  have neG : G.Nonempty := by simpa using convexHull_nonempty_iff.1 ⟨q, hq⟩
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := neF
    obtain ⟨y, hy⟩ := neG
    have h1 := hF x hx
    have h2 := hG y hy
    simp only [inner_zero_left] at h1 h2
    linarith
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  have hk : 0 < (a - b)⁻¹ := inv_pos.2 (sub_pos.2 hab)
  -- move the higher face to the height 0, and turn the normal around
  set s : ℝ³ := -((a / ⟪n, n⟫) • n) with hs
  set n' : ℝ³ := -((a - b)⁻¹ • n) with hn'
  have ns : ⟪n, s⟫ = -a := by rw [hs, inner_neg_right, real_inner_smul_right, div_mul_cancel₀ _ hN.ne']
  have ls : ⟪l, s⟫ = 0 := by rw [hs, inner_neg_right, real_inner_smul_right, real_inner_comm n l, hnl]; ring
  have ds : ⟪cross n l, s⟫ = 0 := by
    rw [hs, inner_neg_right, real_inner_smul_right, real_inner_comm n (cross n l), ParallelFaces.inner_left_cross]; ring
  have ms : ⟪m, s⟫ = 0 := by rw [hs, inner_neg_right, real_inner_smul_right, hmn]; ring
  have e1 : ∀ x, ⟪n', s + x⟫ = (a - b)⁻¹ * (a - ⟪n, x⟫) := fun x => by
    rw [hn', inner_neg_left, real_inner_smul_left, inner_add_right, ns]; ring
  have e2 : ∀ x, ⟪Minimality.cross n' (cross n l), s + x⟫ = (a - b)⁻¹ * ⟪n, n⟫ * ⟪l, x⟫ := fun x => by
    have : Minimality.cross n' (cross n l) = ((a - b)⁻¹ * ⟪n, n⟫) • l - ((a - b)⁻¹ * ⟪n, l⟫) • n := by
      rw [hn']
      generalize (a - b)⁻¹ = k
      have nn : ⟪n, n⟫ = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      have nl : ⟪n, l⟫ = l 0 * n 0 + l 1 * n 1 + l 2 * n 2 := by
        simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      rw [nn, nl]
      ext i
      fin_cases i <;> simp [Minimality.cross, MinimalityExtra.cross] <;> ring
    rw [this, hnl, mul_zero, zero_smul, sub_zero, real_inner_smul_left, inner_add_right, ls, zero_add]
  have e3 : ∀ x, ⟪cross n l, s + x⟫ = ⟪cross n l, x⟫ := fun x => by rw [inner_add_right, ds, zero_add]
  have e4 : ∀ x, ⟪m, s + x⟫ = ⟪m, x⟫ := fun x => by rw [inner_add_right, ms, zero_add]
  have hkN : 0 < (a - b)⁻¹ * ⟪n, n⟫ := mul_pos hk hN
  have hull : ∀ {H : Finset ℝ³} {x : ℝ³}, x ∈ convexHull ℝ (H : Set ℝ³) → s + x ∈ convexHull ℝ ((H.image fun x => s + x : Finset ℝ³) : Set ℝ³) := by
    intro H x hx
    have : convexHull ℝ ((H.image fun x => s + x : Finset ℝ³) : Set ℝ³) = (fun x => s + x) '' convexHull ℝ (H : Set ℝ³) := by
      rw [coe_image]
      exact convexHull_vadd (𝕜 := ℝ) s (H : Set ℝ³)
    rw [this]
    exact ⟨x, hx, rfl⟩
  refine isLocallyRupert_of_isLocallyRupert_image_add s _ ?_
  rw [union_comm, image_union]
  refine Minimality.CommonDepth.normalized (n := n') (u := cross n l) (b := -m) (P := s + q) (Q := s + p) (o := c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (hull hq) (hull hp) (by rw [e3, hqc]) (by rw [e3, hpc]) ?_ ?_ ?_
  · rw [hn', inner_neg_left, real_inner_smul_left, ParallelFaces.inner_left_cross]; ring
  · simp only [forall_mem_image, e1]
    intro x hx
    rw [hG x hx, inv_mul_cancel₀ (sub_pos.2 hab).ne']
  · simp only [forall_mem_image, e1]
    intro x hx
    rw [hF x hx, sub_self, mul_zero]
  · simp only [forall_mem_image, e2, e3, mul_le_mul_iff_right₀ hkN]; exact hGr
  · simp only [forall_mem_image, e2, e3, mul_le_mul_iff_right₀ hkN]; exact hGl
  · simp only [forall_mem_image, e2, e3, mul_le_mul_iff_right₀ hkN]; exact hFr
  · simp only [forall_mem_image, e2, e3, mul_le_mul_iff_right₀ hkN]; exact hFl
  · rw [hn', inner_neg_left, inner_neg_right, real_inner_smul_right, hmn]; ring
  · simp only [forall_mem_image, inner_neg_left, e4, neg_le_neg_iff]; exact hqm
  · simp only [forall_mem_image, inner_neg_left, e4, neg_le_neg_iff]; exact hpm
  · simp only [exists_mem_image, inner_neg_left, e4, neg_inj, neg_lt_neg_iff]
    exact fun h => (heq h.symm).symm

theorem parallelTangentsAtACommonDepthIsLocallyRupert : ParallelTangentsAtACommonDepthIsLocallyRupert := by
  intro F G n l m p q a b c hab hF hG hnl hFr hFl hGr hGl hmn hp hq hpc hqc hpm hqm heq
  rcases lt_or_gt_of_ne hab with h | h
  · rw [union_comm]
    refine parallelTangents_aux (m := -m) h hG hF hnl hGr hGl hFr hFl (by rw [inner_neg_left, hmn, neg_zero]) hq hp hqc hpc ?_ ?_ ?_ <;>
      simp only [inner_neg_left, neg_le_neg_iff, neg_inj, neg_lt_neg_iff]
    · exact hqm
    · exact hpm
    · exact fun h => (heq h.symm).symm
  · exact parallelTangents_aux h hF hG hnl hFr hFl hGr hGl hmn hp hq hpc hqc hpm hqm heq

end MinimalityExtra

end
