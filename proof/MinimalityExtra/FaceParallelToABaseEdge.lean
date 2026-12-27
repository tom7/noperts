module

public import MinimalityExtra.TwoLargeCaps
public import MinimalityExtra.OuterFaceOrder

/-!
# A face at the hub that is parallel to an edge of the base

Proofs of `TricappedWithFaceParallelToABaseEdgeIsLocallyRupert` and `OuterFacesOfTricappedNopertsAreVisibleInOneView`. The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, and the caps `p`, `q`, `r` are opposite to `i`, `j`, `k`.
The plane of the face `0kp` is parallel to the edge `ij` if `b i j = d i`.

* `heights`: In the view along `ij`, the cap `r` has the height of the hub, and `i` and `k` are lower.
* `isLocallyRupert_of_le_one`: The pentagon `i k p 0 r`, with `j` hidden, and `level_i`. `distances`: The two orders of `i` and `k` need the same inequality.
* `isLocallyRupert_of_one_lt`: The quadrilateral `k i r 0`, if the outer face `ijr` is closer to `k` than to the hub.
* `strict_order`: So `d i < b i j` and `b j i < d j`, or both the other way round, if `d k ≠ 1`.
* `visible`: The geometric meaning of `b j k < d j`, as in `hidden_iff`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.FaceParallelToABaseEdge

open Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-! ### The view along the edge `ij` -/

/-- The heights in the view along the edge `ij`, with `j` in front. The cap `r` has the height of the hub: `inner_cap_nonneg` gives one inequality for each of the two directions. -/
theorem heights (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) :
    d j < b j i ∧ ⟪x r - x 0, x j - x i⟫ = 0 ∧ ⟪x k - x 0, x j - x i⟫ < 0 ∧ ⟪x i - x 0, x j - x i⟫ < 0 := by
  have h1 : d j < b j i := one_lt_of_fold H.ij e.le H.ci.b0 H.cj.b0
  have hk : ⟪x k - x 0, x j - x i⟫ < 0 := by
    have := (lt_iff_inner_lt H.rot hx hN).1.1 h1
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right]; linarith
  have hr : ⟪x r - x 0, x j - x i⟫ = 0 := by
    have r1 := inner_cap_nonneg H.rot hx hN e.ge
    have r2 := inner_cap_nonneg H.swap hx hN h1.le
    rw [show x i - x j = -(x j - x i) by abel, inner_neg_right] at r1
    linarith
  refine ⟨h1, hr, hk, ?_⟩
  have c := H.ck.inner (x j - x i)
  have s := height_step x j i
  simp only [real_inner_comm _ (x j - x i)] at c
  rw [hr, s] at c
  have b1 := H.ck.b0
  have b2 := H.ck.b1
  have t1 := mul_neg_of_pos_of_neg H.ck.d0 hk
  have t2 := mul_nonneg b2.le (real_inner_self_nonneg (x := x j - x i))
  exact neg_of_mul_neg_right (a := b k i + b k j) (by linarith) (by linarith)

/-! ### The outer face at `ij` is closer to the hub -/

/-- An affine function of `τ` that is not zero has a value that is not zero at `1/3` or at `2/3`. -/
theorem pick_tilt {A B : ℝ} (h : A - B ≠ 0) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ A - τ * B ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 := hn (1 / 3) (by norm_num) (by norm_num)
  have h2 := hn (2 / 3) (by norm_num) (by norm_num)
  exact h (by linarith)

/-- A continuous function `g + ε h` with `g` or `h` not zero has no zero next to `0`. -/
theorem ne_near {g h : ℝ} (hg : g ≠ 0 ∨ h ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g + ε * h ≠ 0 := by
  by_cases g0 : g = 0
  · filter_upwards [self_mem_nhdsWithin] with ε e0
    rw [g0, zero_add]
    exact mul_ne_zero (ne_of_gt e0) (hg.resolve_left (not_not.2 g0))
  · have c : Continuous fun ε : ℝ => g + ε * h := by fun_prop
    exact (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using g0)

/-- The two distances have the same difference, for the level of `i` and for the level of `k`. -/
theorem distances {di dk bkj a c : ℝ} (hQ : 0 ≤ (1 - dk) * (1 + di * (1 - a - c)) + (bkj - di) * (1 - a)) :
    (1 + bkj * (1 - a - c)) * (di - di * a) ≤ (1 + di * (1 - a - c)) * (1 - dk + bkj * (1 - a)) ∧
      (1 + di * (1 - c - a)) * (dk - bkj * c) ≤ (1 + bkj * (1 - c - a)) * (1 - di + di * (1 - c)) :=
  ⟨by linarith, by linarith⟩

/-- **The pentagon.** Next to the view along `ij` the outline is `i k p 0 r`, and `j` is hidden. -/
theorem isLocallyRupert_of_le_one (H : Tent x d b i j k p q r) (hx : Function.Injective x) (e : b i j = d i) (h : d k < 1 ∨ d k = 1 ∧ d i ≤ b k j) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨h1, -, hk, hi⟩ := heights H hx hN e
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have di := H.ci.d0
  have dk := H.ck.d0
  have b2 := H.ck.b1
  have N : 0 < ⟪x i - x k, x i - x k⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne hn.2.1.2.1))
  -- the direction in which we tilt
  obtain ⟨τ, τ0, τ1, hτ⟩ := pick_tilt (A := ⟪x i - x 0, x i - x 0⟫ - ⟪x k - x 0, x i - x 0⟫) (B := ⟪x i - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) (by
    have E : ⟪x i - x k, x i - x k⟫ = ⟪x i - x 0, x i - x 0⟫ - ⟪x k - x 0, x i - x 0⟫ - (⟪x i - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) := by
      rw [show x i - x k = (x i - x 0) - (x k - x 0) by abel, inner_sub_left, inner_sub_right _ (x i - x 0) (x k - x 0), inner_sub_right _ (x i - x 0) (x k - x 0)]; ring
    exact (E ▸ N).ne')
  have hv : ∀ (l : Fin 7) (ε : ℝ), ⟪x l - x 0, view x i j k (1 - ε) (τ * ε)⟫ =
      ⟪x l - x 0, x j - x i⟫ + ε * (⟪x l - x 0, x i - x 0⟫ - τ * ⟪x l - x 0, x k - x 0⟫) := fun l ε => by
    rw [inner_view', show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right _ (x j - x 0) (x i - x 0)]; ring
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x i - x 0, view x i j k (1 - ε) (τ * ε)⟫ ≠ ⟪x k - x 0, view x i j k (1 - ε) (τ * ε)⟫ :=
    (ne_near (g := ⟪x i - x 0, x j - x i⟫ - ⟪x k - x 0, x j - x i⟫) (Or.inr hτ)).mono fun ε h h' => h (by rw [hv, hv] at h'; linarith)
  have li : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪x i - x 0, view x i j k (1 - ε) (τ * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simpa using hi)
  have lk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪x k - x 0, view x i j k (1 - ε) (τ * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simpa using hk)
  have hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ (1 - d k) * (1 + d i * (1 - (1 - ε) - τ * ε)) + (b k j - d i) * (1 - (1 - ε)) := by
    rcases h with h | ⟨h, h'⟩
    · exact (ev0 (f := fun ε => (1 - d k) * (1 + d i * (1 - (1 - ε) - τ * ε)) + (b k j - d i) * (1 - (1 - ε))) (by fun_prop) (by simpa using h)).mono fun _ h => h.le
    · filter_upwards [pos] with ε e0
      have := mul_nonneg (sub_nonneg.2 h') e0.le
      rw [h]; linarith
  have base : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside d j (1 - ε) (τ * ε) ∧ b i j * (1 - ε) < d i ∧ b k j * (τ * ε) < d k ∧ d j * (1 - ε) < b j i ∧ d j * (τ * ε) < b j k := by
    filter_upwards [pos, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d j * (1 - (1 - ε) - τ * ε)) (by fun_prop) (by simp),
      ev0 (f := fun ε => d k - b k j * (τ * ε)) (by fun_prop) (by simpa using dk), ev0 (f := fun ε => b j k - d j * (τ * ε)) (by fun_prop) (by simpa using H.cj.b1)]
      with ε e0 e1 e2 e3 e4
    refine ⟨⟨e1, mul_pos τ0 e0, by linarith [mul_pos (sub_pos.2 τ1) e0], by linarith⟩, ?_, by linarith, ?_, by linarith⟩
    · rw [e]; linarith [mul_pos di e0]
    · linarith [mul_pos H.cj.d0 e0]
  obtain ⟨ε, ⟨hI, a1, a2, a3, a4⟩, hQ, li, lk, ne⟩ := (base.and (hQ.and (li.and (lk.and ne)))).exists
  obtain ⟨D1, D2⟩ := distances hQ
  rcases lt_or_gt_of_ne ne with g | g
  · refine hN (level_i H.swap hx hI.symm a2 a1 a4 a3 ?_ ?_ (by rw [e]; exact D2)) <;> rw [view_symm]
    · linarith
    · exact g
  · exact hN (level_i H hx hI a1 a2 a3 a4 (by linarith) g (by rw [e]; exact D1))

/-! ### The outer face at `ij` is closer to `k` -/

/-- **The quadrilateral.** Tilt the view along `ij` such that the outer face `ijr` is visible, and the caps `p` and `q` are hidden. The outline is `k i r 0`. -/
theorem isLocallyRupert_of_one_lt (H : Tent x d b i j k p q r) (hx : Function.Injective x) (e : b i j = d i) (h : 1 < d k) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨h1, hr, hk, hi⟩ := heights H hx hN e
  have di := H.ci.d0
  have dk := H.ck.d0
  obtain ⟨t, t1, t2⟩ := exists_between h
  have hv : ∀ (l : Fin 7) (ε : ℝ), ⟪x l - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ =
      ⟪x l - x 0, x j - x i⟫ + ε * (t * ⟪x l - x 0, x k - x 0⟫ - (t - 1) * ⟪x l - x 0, x i - x 0⟫) := fun l ε => by
    rw [inner_view', show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right _ (x j - x 0) (x i - x 0)]; ring
  have lk : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -⟪x k - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simpa using hk)
  have li : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪x r - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ - ⟪x i - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ := by
    simp only [hv]; exact ev0 (by fun_prop) (by simp only [hr]; simpa using hi)
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, lk, li, g1, g2, g3, g4, g5⟩ := (pos.and (lk.and (li.and
    ((ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => b i k - b i j * (t * ε)) (by fun_prop) (by simpa using H.ci.b1)).and
    ((ev0 (f := fun ε => b j i - d j * (1 + (t - 1) * ε)) (by fun_prop) (by simpa using h1)).and
    ((ev0 (f := fun ε => -(t * ε) * b k i + (1 + (t - 1) * ε) * d k) (by fun_prop) (by simpa using dk)).and
    (ev0 (f := fun ε => (b k j * (1 + (t - 1) * ε) + b k i) * (b i k - b i j * (t * ε)) - (b k j * -(t * ε) - d k) * (b i j * (1 + (t - 1) * ε) - d i)) (by fun_prop)
      (by simp only [e]; simpa using mul_pos (add_pos H.ck.b1 H.ck.b0) H.ci.b1))))))))).exists
  have p1 : 0 < t * ε := mul_pos (by linarith) e0
  have p2 : 0 < (t - 1) * ε := mul_pos (by linarith) e0
  have p3 := mul_pos (sub_pos.2 t2) e0
  have p4 := mul_pos H.ck.b1 p1
  have p5 := mul_pos H.cj.d0 p1
  have p6 := mul_pos di p2
  have p7 := mul_pos H.ck.b1 p2
  have T := H.swap
  have s : 1 - -(t * ε) - (1 + (t - 1) * ε) = ε := by ring
  have c1 : -(t * ε) + (1 + (t - 1) * ε) < 1 := by linarith
  have c2 : d j * (1 - -(t * ε) - (1 + (t - 1) * ε)) < 1 := by rw [s]; linarith
  have c3 : b k j * -(t * ε) < d k := by linarith
  have c4 : d j * -(t * ε) < b j k := by linarith [H.cj.b1]
  have hO : HasOutline x (view x k j i (-(t * ε)) (1 + (t - 1) * ε)) ![k, i, r, 0] := by
    refine ⟨T.view_ne _ _, fun l => ?_⟩
    fin_cases l
    · exact tilt_side_ik T c1 c2
    · exact tilt_side_kp T c1 c2 (by rw [s]; linarith) c3 c4 (by linarith)
    · exact tilt_side_p0 T (by linarith [H.ck.b0, H.ck.b1]) c3 c4 (by linarith) g4 (by linarith)
    · exact tilt_side_0i T (by linarith) (by linarith) (by rw [e]; linarith)
  have inj : Function.Injective ![k, i, r, 0] := by
    have hn := H.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have L0 : ⟪x 0 - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ = 0 := by simp
  have y1 : ⟪x k - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ < ⟪x 0 - x 0, view x k j i (-(t * ε)) (1 + (t - 1) * ε)⟫ := by linarith
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) inj hO 2 fun t t1 t2 => ?_)
  fin_cases t
  exacts [Or.inl (inner_lt y1), Or.inr (inner_lt (sub_pos.1 li)), absurd rfl t1, absurd rfl t2]

/-- **The plane of the face `0kp` is parallel to the edge `ij`.** -/
theorem isLocallyRupert_of_parallel (H : Tent x d b i j k p q r) (hx : Function.Injective x) (e : b i j = d i) (h : d k ≠ 1 ∨ d i ≤ b k j) : IsLocallyRupert (univ.image x) := by
  rcases lt_trichotomy (d k) 1 with g | g | g
  · exact isLocallyRupert_of_le_one H hx e (Or.inl g)
  · exact isLocallyRupert_of_le_one H hx e (Or.inr ⟨g, h.resolve_left (not_not.2 g)⟩)
  · exact isLocallyRupert_of_one_lt H hx e g

/-- **The order is strict.** `T i j < 1 < T j i`, or the other way round. -/
theorem strict_order (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h : d k ≠ 1) :
    b i j < d i ∧ d j < b j i ∨ d i < b i j ∧ b j i < d j := by
  have n1 : b i j ≠ d i := fun e => hN (isLocallyRupert_of_parallel H hx e (Or.inl h))
  have n2 : b j i ≠ d j := fun e => hN (isLocallyRupert_of_parallel H.swap.rot.rot hx e (Or.inl h))
  rcases lt_or_gt_of_ne n1 with g | g
  · exact Or.inl ⟨g, one_lt_of_fold H.ij g.le H.ci.b0 H.cj.b0⟩
  · refine Or.inr ⟨g, lt_of_le_of_ne (not_lt.1 fun g' => hN ?_) n2⟩
    exact no_tie H.rot hx g' g

/-! ### Visible outer faces -/

/-- If the outer face `jkp` is not parallel to the edge `0i`, then `d i ≠ 1`. -/
theorem ne_one (H : Tent x d b i j k p q r) {o : ℝ³} (ho : IsOuterNormal x {j, k, p} o) (h : ⟪o, x i - x 0⟫ ≠ 0) : d i ≠ 1 := by
  intro h1
  have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
  have o1 := on ho k j (by simp) (by simp)
  have o2 := on ho p j (by simp) (by simp)
  rw [w] at o1 o2
  have c := H.ci.inner o
  simp only [D, h1] at c
  exact h (by linear_combination c - (b i j + b i k) * o2 + b i k * o1)

/-- Look along the line of the planes `0iq` and `ijk`, from the side where `0ir` is visible. If `b j k < d j`, then the outer face `jkp` is visible. -/
theorem visible (H : Tent x d b i j k p q r) (hT : b j k < d j) {m n m' o u : ℝ³} (hm : IsOuterNormal x {0, i, q} m) (hn : IsOuterNormal x {i, j, k} n)
    (hm' : IsOuterNormal x {0, i, r} m') (ho : IsOuterNormal x {j, k, p} o) (u1 : ⟪m, u⟫ = 0) (u2 : ⟪n, u⟫ = 0) (u3 : 0 < ⟪m', u⟫) : 0 < ⟪o, u⟫ := by
  have hd := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hd
  obtain ⟨a1, a2, a3, hu⟩ := H.span u
  have hU : ∀ m, ⟪m, u⟫ = a1 * ⟪m, x i - x 0⟫ + a2 * ⟪m, x j - x 0⟫ + a3 * ⟪m, x k - x 0⟫ := fun m => by
    rw [hu]; simp only [inner_add_right, real_inner_smul_right]
  have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
  have n1 := on hn j i (by simp) (by simp)
  have n2 := on hn k i (by simp) (by simp)
  have n3 := off' hn i 0 (by simp) (by simp only [mem_insert, mem_singleton]; grind)
  have m1 := on hm i 0 (by simp) (by simp)
  have m2 := on hm q 0 (by simp) (by simp)
  have m3 := H.cj.inner m
  have m4 := off hm k 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
  have m1' := on hm' i 0 (by simp) (by simp)
  have m2' := on hm' r 0 (by simp) (by simp)
  have m3' := H.ck.inner m'
  have m4' := off hm' j 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
  have o1 := on ho k j (by simp) (by simp)
  have o2 := off ho i j (by simp only [mem_insert, mem_singleton]; grind) (by simp)
  rw [w] at n1 n2 o1 o2
  rw [m1, m2] at m3
  rw [m1', m2'] at m3'
  have dj := H.cj.d0
  have dk := H.ck.d0
  have h1 : a1 + a2 + a3 = 0 := by
    have : (a1 + a2 + a3) * ⟪n, x i - x 0⟫ = 0 := by rw [hU] at u2; linear_combination u2 - a2 * n1 - a3 * n2
    exact (mul_eq_zero.1 this).resolve_right n3.ne'
  have h2 : a2 * b j k + a3 * d j = 0 := by
    have : (a2 * b j k + a3 * d j) * ⟪m, x k - x 0⟫ = 0 := by rw [hU, m1] at u1; linear_combination d j * u1 - a2 * m3
    exact (mul_eq_zero.1 this).resolve_right m4.ne
  have e1 : d j * d k * ⟪m', u⟫ = a2 * ((b j k * b k j - d j * d k) * -⟪m', x j - x 0⟫) := by
    rw [hU, m1']; linear_combination d k * ⟪m', x k - x 0⟫ * h2 - b j k * a2 * m3'
  have a0 : 0 < a2 := pos_of_mul_pos_left (e1 ▸ mul_pos (mul_pos dj dk) u3) (mul_pos (sub_pos.2 H.jk) (neg_pos.2 m4')).le
  have e2 : d j * ⟪o, u⟫ = a2 * (d j - b j k) * -(⟪o, x i - x 0⟫ - ⟪o, x j - x 0⟫) := by
    rw [hU]; linear_combination d j * a3 * o1 + d j * ⟪o, x i - x 0⟫ * h1 - (⟪o, x i - x 0⟫ - ⟪o, x j - x 0⟫) * h2
  exact pos_of_mul_pos_right (e2 ▸ mul_pos (mul_pos a0 (sub_pos.2 hT)) (neg_pos.2 o2)) dj.le

/-- The theorem at the corner `i`. -/
theorem corner_visible (hS : Solid x) (hN : ¬ IsLocallyRupert (univ.image x)) (H : Tent x d b i j k p q r) {o : ℝ³} (ho : IsOuterNormal x {j, k, p} o) (h : ⟪o, x i - x 0⟫ ≠ 0)
    (hh : ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫) : b j k < d j := by
  have g1 := (lt_iff_inner_lt H hS.injective hN).1.2 hh
  rcases strict_order H.rot.rot hS.injective hN (ne_one H ho h) with g | g
  · exact g.1
  · exact absurd g1 g.2.not_gt

/-! ### The theorems -/

theorem _root_.MinimalityExtra.tricappedWithFaceParallelToABaseEdgeIsLocallyRupert : TricappedWithFaceParallelToABaseEdgeIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₃ b₃₁ b₃₂ hS c1 c3 e h
  replace hS : Solid x := hS
  obtain ⟨d, b, T⟩ := tent_of_solid hS
  obtain ⟨rfl, rfl⟩ := cap_unique T c1 (by ring)
  obtain ⟨rfl, rfl⟩ := cap_unique T.swap (b₁ := b₃₂) (b₂ := b₃₁) (d₁ := d₃) (D₁ := 1 + b₃₁ + b₃₂ - d₃) (by rw [← show _ = _ from c3]; abel) (by ring)
  exact isLocallyRupert_of_parallel T hS.injective e h

theorem _root_.MinimalityExtra.outerFacesOfTricappedNopertsAreVisibleInOneView : OuterFacesOfTricappedNopertsAreVisibleInOneView := by
  intro x hS hN s hs
  replace hS : Solid x := hS
  obtain ⟨d, b, T⟩ := tent_of_solid hS
  have key : ∀ {i j k p q r : Fin 7}, Tent x d b i j k p q r → {j, k, p} ∈ faces → ({1, 2, 3} : Finset (Fin 7)) = {i, j, k} →
      (∀ o, IsOuterNormal x {j, k, p} o → ⟪o, x i - x 0⟫ ≠ 0) → ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫ →
        IsVisibleAlong x {0, i, q} {1, 2, 3} {0, i, r} {j, k, p} := by
    intro i j k p q r H h1 h2 ho hh m n m' o hm hn hm' ho' u u1 u2 u3
    exact visible H (corner_visible hS hN H ho' (ho o ho') hh) hm (h2 ▸ hn) hm' ho' u1 u2 u3
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key T (by decide) (by decide)
  · exact key T.rot.rot.swap (by decide) (by decide)
  · exact key T.rot.rot (by decide) (by decide)
  · exact key T.rot.swap (by decide) (by decide)
  · exact key T.rot (by decide) (by decide)
  · exact key T.swap (by decide) (by decide)

/-! ### Examples -/

/-- The outer face `124` is closer to the hub than to `3`. -/
noncomputable def ex1 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[2 / 7, 4 / 7, -1 / 7], !₂[-1 / 3, 1 / 3, 2 / 3], !₂[4 / 5, -2 / 5, 1 / 5]]

/-- The outer face `124` is closer to `3` than to the hub. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 3, 5 / 6, -1 / 3], !₂[-1 / 3, 1 / 3, 2 / 3], !₂[4 / 5, -2 / 5, 1 / 5]]

theorem ex1_solid : Solid ex1 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex1 j⟫ = ⟪!₂[a, c, e], ex1 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex1 j⟫ < ⟪!₂[a, c, e], ex1 i⟫)) →
      ∃ m, IsOuterNormal ex1 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-4) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-2) ?_
  on_goal 4 => refine key _ (-2) 0 (-1) ?_
  on_goal 5 => refine key _ (-1) (-1) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-1) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex1, inner3] <;> norm_num)

theorem ex2_solid : Solid ex2 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex2 j⟫ = ⟪!₂[a, c, e], ex2 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex2 j⟫ < ⟪!₂[a, c, e], ex2 i⟫)) →
      ∃ m, IsOuterNormal ex2 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-2) (-5) ?_
  on_goal 2 => refine key _ 0 (-1) (-2) ?_
  on_goal 3 => refine key _ (-1) 0 (-1) ?_
  on_goal 4 => refine key _ (-2) 0 (-1) ?_
  on_goal 5 => refine key _ (-1) (-1) 0 ?_
  on_goal 6 => refine key _ (-1) (-2) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (1 / 2) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex2, inner3] <;> norm_num)

theorem ex1_isLocallyRupert : IsLocallyRupert (univ.image ex1) := by
  refine tricappedWithFaceParallelToABaseEdgeIsLocallyRupert ex1 1 1 2 (1 / 2) 1 2 ex1_solid ?_ ?_ rfl (Or.inl (by norm_num))
  all_goals ext l; fin_cases l <;> norm_num [ex1]

theorem ex2_isLocallyRupert : IsLocallyRupert (univ.image ex2) := by
  refine tricappedWithFaceParallelToABaseEdgeIsLocallyRupert ex2 1 1 2 2 2 5 ex2_solid ?_ ?_ rfl (Or.inl (by norm_num))
  all_goals ext l; fin_cases l <;> norm_num [ex2]

end Minimality.FaceParallelToABaseEdge
