module

public import MinimalityExtra.EdgeShadowLevel

@[expose] public section

/-!
# Some vertices with the same shadow are enough

Proof of `FreeViewOfSomeVerticesIsEnough`. We test a motion on the outer normals `n` of the shadow (`hasInwardMotion_of_normals`). Suppose that it
fails at the views `d + ε (ω × d)` for `ε → 0`, always at the vertex `v`. The normals have a limit `n` (`ε = 0` below), a normal of the shadow
along `d` at `v`. Write `v = m - s d`. Since `m` is not beyond `v` in the direction of the normals, `s ⟪n, ω × d⟫ ≥ 0`, and this remains true in the limit.
Then the velocity of `v` satisfies `⟪n, ω × v + τ⟫ = ⟪n, ω × m + τ⟫ - s ⟪n, ω × d⟫ < 0`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

namespace Minimality.FreeCorners

/-- The part of `u` in the direction `n ⊥ d`, in the frame `A`, `B`, `d`. -/
theorem inner_frame {A B d n : ℝ³} (hn : ⟪n, d⟫ = 0) (hD : det3 A B d ≠ 0) (u : ℝ³) :
    det3 A B d * ⟪n, u⟫ = det3 u B d * ⟪n, A⟫ + det3 A u d * ⟪n, B⟫ := by
  obtain ⟨x, y, z, rfl⟩ := exists_coords hD u
  have e1 : det3 (x • A + y • B + z • d) B d = x * det3 A B d := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : det3 A (x • A + y • B + z • d) d = y * det3 A B d := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e1, e2]
  simp only [inner_add_right, real_inner_smul_right, hn]; ring

theorem eq_zero_of_frame {A B d n : ℝ³} (hD : det3 A B d ≠ 0) (h1 : ⟪n, A⟫ = 0) (h2 : ⟪n, B⟫ = 0)
    (h3 : ⟪n, d⟫ = 0) : n = 0 := by
  obtain ⟨x, y, z, h⟩ := exists_coords hD n
  have : ⟪n, x • A + y • B + z • d⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, h1, h2, h3]; ring
  rw [← h] at this
  exact inner_self_eq_zero.1 this

/-- A `TiltCert` in terms of the outer normals. -/
theorem neg_of_tiltCert {W : Finset ℝ³} {d ω τ x n : ℝ³} (h : TiltCert W d ω τ x) (hn : n ≠ 0) (hnd : ⟪n, d⟫ = 0)
    (hmax : ∀ y ∈ W, ⟪n, y⟫ ≤ ⟪n, x⟫) : ⟪n, cross ω x + τ⟫ < 0 := by
  rcases h with ⟨y₀, hy₀, y₁, hy₁, h0, h1, h2⟩ | ⟨a, ha, b, hb, c, hc, h0, h1, h2, h3⟩
  · have key := inner_frame hnd h0.ne' (cross ω x + τ)
    have e : det3 (x - y₀) (cross ω x + τ) d = det3 (cross ω x + τ) (y₀ - x) d := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e] at h2
    have n1 : ⟪n, y₁ - x⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hmax _ hy₁]
    have n0 : ⟪n, y₀ - x⟫ ≤ 0 := by rw [inner_sub_right]; linarith [hmax _ hy₀]
    by_contra hc
    have k0 := mul_nonneg h0.le (not_lt.1 hc)
    have k1 := mul_nonpos_of_nonneg_of_nonpos h2.le n1
    have k2 := mul_nonpos_of_nonneg_of_nonpos h1.le n0
    have z1 := (mul_eq_zero.1 (show det3 (cross ω x + τ) (y₀ - x) d * ⟪n, y₁ - x⟫ = 0 by linarith)).resolve_left h2.ne'
    have z2 := (mul_eq_zero.1 (show det3 (y₁ - x) (cross ω x + τ) d * ⟪n, y₀ - x⟫ = 0 by linarith)).resolve_left h1.ne'
    exact hn (eq_zero_of_frame h0.ne' z1 z2 hnd)
  · exfalso
    -- `x` is inside of the triangle, so `n` is constant on it
    have ma := hmax a ha
    have mb := hmax b hb
    have mc := hmax c hc
    have key := inner_frame hnd h0.ne' (x - a)
    have e2 : det3 (x - a) (c - a) d = det3 (a - c) (x - c) d := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    have e : det3 (b - a) (c - a) d = det3 (b - a) (x - a) d + det3 (c - b) (x - b) d + det3 (a - c) (x - c) d := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e2] at key
    simp only [inner_sub_right] at key
    have k1 := mul_nonneg h1.le (sub_nonneg.2 mc)
    have k2 := mul_nonneg h2.le (sub_nonneg.2 ma)
    have k3 := mul_nonneg h3.le (sub_nonneg.2 mb)
    have k0 : det3 (b - a) (x - a) d * (⟪n, x⟫ - ⟪n, c⟫) + det3 (c - b) (x - b) d * (⟪n, x⟫ - ⟪n, a⟫) +
        det3 (a - c) (x - c) d * (⟪n, x⟫ - ⟪n, b⟫) = 0 := by
      rw [e] at key; linear_combination key
    have z1 := (mul_eq_zero.1 (show det3 (b - a) (x - a) d * (⟪n, x⟫ - ⟪n, c⟫) = 0 by linarith)).resolve_left h1.ne'
    have z2 := (mul_eq_zero.1 (show det3 (c - b) (x - b) d * (⟪n, x⟫ - ⟪n, a⟫) = 0 by linarith)).resolve_left h2.ne'
    have z3 := (mul_eq_zero.1 (show det3 (a - c) (x - c) d * (⟪n, x⟫ - ⟪n, b⟫) = 0 by linarith)).resolve_left h3.ne'
    exact hn (eq_zero_of_frame h0.ne' (by rw [inner_sub_right]; linarith) (by rw [inner_sub_right]; linarith) hnd)

theorem cross_combo (ω x y : ℝ³) (p q : ℝ) : cross ω (p • x + q • y) = p • cross ω x + q • cross ω y := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- If a motion is inward for the normal `n` at the points of `W`, then also at the points of the convex hull. -/
theorem neg_of_mem_convexHull {W : Finset ℝ³} {ω τ n m : ℝ³} {M : ℝ} (hM : ∀ y ∈ W, ⟪n, y⟫ ≤ M)
    (h : ∀ y ∈ W, ⟪n, y⟫ = M → ⟪n, cross ω y + τ⟫ < 0) (hm : m ∈ convexHull ℝ (W : Set ℝ³)) :
    ⟪n, m⟫ ≤ M ∧ (⟪n, m⟫ = M → ⟪n, cross ω m + τ⟫ < 0) := by
  have hc : Convex ℝ {y : ℝ³ | ⟪n, y⟫ ≤ M ∧ (⟪n, y⟫ = M → ⟪n, cross ω y + τ⟫ < 0)} := by
    refine convex_iff_forall_pos.2 fun x hx y hy p q hp hq hpq => ?_
    obtain ⟨x1, x2⟩ := hx
    obtain ⟨y1, y2⟩ := hy
    have k1 := mul_nonneg hp.le (sub_nonneg.2 x1)
    have k2 := mul_nonneg hq.le (sub_nonneg.2 y1)
    have hs : p * M + q * M = M := by rw [← add_mul, hpq, one_mul]
    have hτ : p * ⟪n, τ⟫ + q * ⟪n, τ⟫ = ⟪n, τ⟫ := by rw [← add_mul, hpq, one_mul]
    simp only [Set.mem_ofPred_eq, cross_combo, inner_add_right, real_inner_smul_right] at x2 y2 ⊢
    refine ⟨by linarith, fun e => ?_⟩
    have z1 := (mul_eq_zero.1 (show p * (M - ⟪n, x⟫) = 0 by linarith)).resolve_left hp.ne'
    have z2 := (mul_eq_zero.1 (show q * (M - ⟪n, y⟫) = 0 by linarith)).resolve_left hq.ne'
    have l1 := mul_neg_of_pos_of_neg hp (x2 (by linarith))
    have l2 := mul_neg_of_pos_of_neg hq (y2 (by linarith))
    linarith
  have hs : (W : Set ℝ³) ⊆ {y : ℝ³ | ⟪n, y⟫ ≤ M ∧ (⟪n, y⟫ = M → ⟪n, cross ω y + τ⟫ < 0)} :=
    fun y hy => ⟨hM y hy, h y hy⟩
  exact convexHull_min hs hc hm

theorem hasInwardMotion_of_subset {V W : Finset ℝ³} {d ω τ : ℝ³} (hWV : W ⊆ V) (hW : W.Nonempty)
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • d ∈ convexHull ℝ (W : Set ℝ³)) (h : ∀ x ∈ W, TiltCert W d ω τ x) :
    HasInwardMotion V := by
  classical
  -- the shadow is not a segment
  obtain ⟨p, hp, q, hq, r, hr, hD⟩ : ∃ p ∈ V, ∃ q ∈ V, ∃ r ∈ V, det3 (q - p) (r - p) d ≠ 0 := by
    obtain ⟨x, hx⟩ := hW
    rcases h x hx with ⟨y₀, hy₀, y₁, hy₁, h0, -⟩ | ⟨a, ha, b, hb, c, hc, h0, -⟩
    · exact ⟨x, hWV hx, y₁, hWV hy₁, y₀, hWV hy₀, h0.ne'⟩
    · exact ⟨a, hWV ha, b, hWV hb, c, hWV hc, h0.ne'⟩
  choose! s hs using hsh
  set t := cross ω d with ht
  have hc0 : ContinuousAt (fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t)) 0 := by
    have : Continuous fun ε : ℝ => det3 (q - p) (r - p) (d + ε • t) := by unfold det3; fun_prop
    exact this.continuousAt
  have ev1 : ∀ᶠ ε in 𝓝 (0 : ℝ), det3 (q - p) (r - p) (d + ε • t) ≠ 0 :=
    hc0.eventually_ne (by simpa using hD)
  -- no bad normals for small `ε`
  have ev2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ V, ∀ n ∈ Metric.sphere (0 : ℝ³) 1,
      ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧ 0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫) := by
    refine (eventually_all_finset V).2 fun x hx => ?_
    refine (isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
      (P := fun ε n => ¬ (⟪n, d + ε • t⟫ = 0 ∧ (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) ∧ 0 ≤ s x * ⟪n, t⟫ ∧ 0 ≤ ⟪n, cross ω x + τ⟫))
      fun n hn => ?_
    have hcl : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0 ∧ (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) ∧
        0 ≤ s x * ⟪z.2, t⟫ ∧ 0 ≤ ⟪z.2, cross ω x + τ⟫} := by
      have c1 : IsClosed {z : ℝ × ℝ³ | ⟪z.2, d + z.1 • t⟫ = 0} := isClosed_eq (by fun_prop) (by fun_prop)
      have c2 : IsClosed {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by
        have : {z : ℝ × ℝ³ | ∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} = ⋂ y ∈ V, {z : ℝ × ℝ³ | ⟪z.2, y⟫ ≤ ⟪z.2, x⟫} := by
          ext z; simp
        rw [this]
        exact isClosed_biInter fun y _ => isClosed_le (by fun_prop) (by fun_prop)
      have c3 : IsClosed {z : ℝ × ℝ³ | 0 ≤ s x * ⟪z.2, t⟫} := isClosed_le (by fun_prop) (by fun_prop)
      have c4 : IsClosed {z : ℝ × ℝ³ | 0 ≤ ⟪z.2, cross ω x + τ⟫} := isClosed_le (by fun_prop) (by fun_prop)
      exact c1.inter (c2.inter (c3.inter c4))
    refine hcl.isOpen_compl.mem_nhds fun hbad => ?_
    obtain ⟨b1, b2, b3, b4⟩ := hbad
    simp only [zero_smul, add_zero] at b1 b2 b3 b4
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    -- the point `m` in the convex hull of `W`
    have em : ⟪n, x + s x • d⟫ = ⟪n, x⟫ := by rw [inner_add_right, real_inner_smul_right, b1]; ring
    have h1 := (neg_of_mem_convexHull (ω := ω) (τ := τ) (fun y hy => b2 y (hWV hy)) (fun y hy e =>
      neg_of_tiltCert (h y hy) hn0 b1 fun z hz => (b2 z (hWV hz)).trans e.ge) (hs x hx)).2 em
    have h2 : cross ω (x + s x • d) = cross ω x + s x • t := by
      have := cross_combo ω x d 1 (s x)
      rwa [one_smul, one_smul] at this
    rw [h2] at h1
    simp only [inner_add_right, real_inner_smul_right] at h1 b4
    linarith
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((ev1.and ev2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ))).exists
  have hε : 0 < ε := hε
  refine hasInwardMotion_of_normals (w := d + ε • t) (ω := ω) (τ := τ) ?_ hp hq hr h1 fun x hx n hn hnw hmax => ?_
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

end Minimality.FreeCorners

namespace MinimalityExtra

theorem freeViewOfSomeVerticesIsEnough : FreeViewOfSomeVerticesIsEnough := by
  rintro V W d hWV hW hsh ⟨ω, τ, h⟩
  refine (Minimality.FreeCorners.hasInwardMotion_of_subset (ω := ω) (τ := τ) hWV hW hsh fun x hx => ?_).isLocallyRupert
  have e : ∀ a b c : ℝ³, det3 a b c = Minimality.det3 a b c := fun a b c => by rw [Minimality.det3_expand]; rfl
  have h1 := h x hx
  simp only [TiltCert, e] at h1
  exact h1

end MinimalityExtra
