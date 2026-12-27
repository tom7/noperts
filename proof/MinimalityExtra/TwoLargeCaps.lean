module

public import MinimalityExtra.HubInFront

/-!
# The two caps next to the first corner of a tetrahedron with three caps

Proofs of `TricappedNopertsHaveTwoLargeCaps`, `TricappedWithHubNearOuterFacesIsLocallyRupert` and `ViewAlongAnOuterFaceIsLocallyRupert`. The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, the caps `p`, `q`, `r` are opposite to `i`, `j`,
`k`, and `T i j = b i j / d i`. Here `j` is the corner with `T i j ≤ 1` and `T k j ≤ 1`.

* `acute_identity`: A combination of `inner_cap_nonneg` and of the inequality for the cap `r` at one end of `interval`. `acute`: So `i` and `k` are on the same side of the level of the hub, in all views in the base plane from `ik` to `j`.
* `level_i`: In the outline `i k p 0 r`, the level of `i` meets the side `kp`. This gives a condition on the distances from this side.
* `isLocallyRupert_of_caps`: In the limit, the condition is linear in the position of the view, and it is the same for `i` and `k`.
* `hexagon_level_cap`, `pentagon_level_corner`: The two outlines next to a view along the outer face `136`. The distances follow from `isLocallyRupert_of_caps`.
-/

@[expose] public section

open scoped RealInnerProductSpace EuclideanGeometry Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-! ### Two acute angles -/

/-- Here `ii`, `ij`, ... are the scalar products of the edges at the hub, and `α = T i j`, `β = T i k`. On the right side, the factor of `bkj` is the inequality for the cap `p` along `kj`, and the last three lines are the inequality for the cap `r`. -/
theorem acute_identity (ii ij ik jj jk kk α β dk bki bkj : ℝ) :
    bki * (ii - ij) = bki * (1 - α) * (ik - ij) + (dk - bkj) * (ik - (1 - α) * kk - α * jk) + bkj * (α + β - 1) * (kk - jk) +
      bkj * (-(ij - ik) + α * (jj - jk) + β * (jk - kk)) +
      (-dk * (ik - (1 - α) * kk - α * jk) + bki * (ii - (1 - α) * ik - α * ij) + bkj * (ij - (1 - α) * jk - α * jj)) := by ring

/-- If `j` is not below the level of `k`, then this contradicts the inequality for the cap `q` along `ki`. -/
theorem acute_k {ii ij ik jk kk dj bji bjk : ℝ} (hd : 0 < dj) (h1 : dj < bji) (h2 : dj < bjk) (hW : jk < ik) (hY : ij < ik) (hn : 0 < ii - 2 * ik + kk)
    (hq : 0 ≤ -dj * (jk - ij) + bjk * (kk - ik) + bji * (ik - ii)) : 0 < kk - jk := by
  by_contra h
  have hX : ik - jk < ii - ik := by linarith
  have k1 := mul_pos (sub_pos.2 h1) ((sub_pos.2 hW).trans hX)
  have k2 := mul_pos hd (sub_pos.2 hX)
  have k3 := mul_pos hd (sub_pos.2 hY)
  have k4 := mul_nonneg (hd.trans h2).le (by linarith : 0 ≤ ik - kk)
  linarith

theorem inner_cap_ki (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d k < b k i) :
    0 ≤ -(d j) * (⟪x j - x 0, x k - x 0⟫ - ⟪x i - x 0, x j - x 0⟫) + b j k * (⟪x k - x 0, x k - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) +
      b j i * (⟪x i - x 0, x k - x 0⟫ - ⟪x i - x 0, x i - x 0⟫) := by
  have h := inner_cap_nonneg H.rot.rot hx hN hT.le
  have e := height_along H.rot.rot.ci
  have h' := mul_nonneg H.rot.rot.ci.D0.le h
  rw [e] at h'
  have w : ∀ y : ℝ³, ⟪y, x k - x i⟫ = ⟪y, x k - x 0⟫ - ⟪y, x i - x 0⟫ := fun y => by rw [← inner_sub_right]; congr 1; abel
  rw [w, w, w, real_inner_comm (x i - x 0) (x j - x 0), real_inner_comm (x i - x 0) (x k - x 0)] at h'
  exact h'

theorem inner_cap_jk (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d j < b j k) :
    0 ≤ -(d i) * (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) + b i j * (⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) +
      b i k * (⟪x j - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) := by
  have h' := mul_nonneg H.ci.D0.le (inner_cap_nonneg H hx hN hT.le)
  rw [height_along H.ci] at h'
  have w : ∀ y : ℝ³, ⟪y, x j - x k⟫ = ⟪y, x j - x 0⟫ - ⟪y, x k - x 0⟫ := fun y => by rw [← inner_sub_right]; congr 1; abel
  rw [w, w, w, real_inner_comm (x j - x 0) (x k - x 0)] at h'
  exact h'

/-- The end of the interval where the hub, `k` and the cap `p` are in a line. -/
theorem interval_end (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (hT : d j < b j i) (h1 : b i j ≤ d i) {α : ℝ}
    (hα : b i j = α * d i) :
    0 ≤ ⟪x i - x 0, x k - x 0⟫ - (1 - α) * ⟪x k - x 0, x k - x 0⟫ - α * ⟪x j - x 0, x k - x 0⟫ ∧
    0 ≤ -(d k) * (⟪x i - x 0, x k - x 0⟫ - (1 - α) * ⟪x k - x 0, x k - x 0⟫ - α * ⟪x j - x 0, x k - x 0⟫) +
      b k i * (⟪x i - x 0, x i - x 0⟫ - (1 - α) * ⟪x i - x 0, x k - x 0⟫ - α * ⟪x i - x 0, x j - x 0⟫) +
      b k j * (⟪x i - x 0, x j - x 0⟫ - (1 - α) * ⟪x j - x 0, x k - x 0⟫ - α * ⟪x j - x 0, x j - x 0⟫) := by
  have di := H.ci.d0
  have a1 : α ≤ 1 := by
    by_contra h
    linarith [mul_pos di (sub_pos.2 (not_le.1 h))]
  have a2 : d j ≤ b j i * α := by
    have := H.ij
    rw [hα] at this
    exact le_of_mul_le_mul_left (a := d i) (by linarith) di
  obtain ⟨g1, g2, -, -⟩ := interval H.rot hx hN hT a2 a1 (by linarith)
  have e := H.ck.inner (view x k i j (1 - α) α)
  have g3 := mul_nonneg H.ck.D0.le g2
  rw [real_inner_comm] at g3
  rw [e] at g3
  simp only [real_inner_comm _ (view x k i j (1 - α) α)] at g3
  rw [inner_view'] at g1
  rw [inner_view', inner_view', inner_view'] at g3
  rw [real_inner_comm (x i - x 0) (x k - x 0), real_inner_comm (x j - x 0) (x k - x 0)] at g1 g3
  rw [real_inner_comm (x i - x 0) (x j - x 0)] at g3
  exact ⟨g1, g3⟩

/-- The case in which `i` is the last corner of the ranking. -/
theorem acute_of_lt (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : b i j ≤ d i) (h2 : b k j ≤ d k)
    (hT : d k < b k i) (hV : d j < b j i) (hF : d j < b j k) (hY : ⟪x i - x 0, x j - x 0⟫ < ⟪x i - x 0, x k - x 0⟫)
    (hW : ⟪x j - x 0, x k - x 0⟫ < ⟪x i - x 0, x k - x 0⟫) :
    0 < ⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x j - x 0⟫ ∧ 0 < ⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫ := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have N : 0 < ⟪x i - x 0, x i - x 0⟫ - 2 * ⟪x i - x 0, x k - x 0⟫ + ⟪x k - x 0, x k - x 0⟫ := by
    rw [← real_inner_sub_sub_self]
    exact real_inner_self_pos.2 (sub_ne_zero.2 fun h => hx.ne hn.2.1.2.1 (sub_left_injective h))
  have K := acute_k H.cj.d0 hV hF hW hY N (inner_cap_ki H hx hN hT)
  refine ⟨?_, K⟩
  have di := H.ci.d0
  obtain ⟨α, hα⟩ : ∃ α, b i j = α * d i := ⟨b i j / d i, by field_simp⟩
  obtain ⟨β, hβ⟩ : ∃ β, b i k = β * d i := ⟨b i k / d i, by field_simp⟩
  obtain ⟨e1, e2⟩ := interval_end H hx hN hV h1 hα
  have e3 := inner_cap_jk H hx hN hF
  have s : 0 < α + β - 1 := by
    have := one_lt_D H.rot hx hN
    simp only [D, hα, hβ] at this
    exact pos_of_mul_pos_left (b := d i) (by linarith only [this]) di.le
  have a1 : 0 ≤ 1 - α := nonneg_of_mul_nonneg_left (b := d i) (by linarith only [h1, hα]) di
  rw [hα, hβ] at e3
  have e4 : 0 ≤ -(⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x k - x 0⟫) + α * (⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) +
      β * (⟪x j - x 0, x k - x 0⟫ - ⟪x k - x 0, x k - x 0⟫) := nonneg_of_mul_nonneg_left (b := d i) (by linarith only [e3]) di
  have id := acute_identity ⟪x i - x 0, x i - x 0⟫ ⟪x i - x 0, x j - x 0⟫ ⟪x i - x 0, x k - x 0⟫ ⟪x j - x 0, x j - x 0⟫ ⟪x j - x 0, x k - x 0⟫
    ⟪x k - x 0, x k - x 0⟫ α β (d k) (b k i) (b k j)
  have b1 := H.ck.b0
  have b2 := H.ck.b1
  have t1 := mul_nonneg (mul_nonneg b1.le a1) (sub_pos.2 hY).le
  have t2 := mul_nonneg (sub_nonneg.2 h2) e1
  have t3 := mul_pos (mul_pos b2 s) K
  have t4 := mul_nonneg b2.le e4
  exact pos_of_mul_pos_right (a := b k i) (by linarith only [e2, t1, t2, t3, t4]) b1.le

theorem one_lt_of_fold {a b c d : ℝ} (h : a * d < b * c) (hb : b ≤ a) (hb0 : 0 < b) (hc : 0 < c) : d < c := by
  have := mul_le_mul_of_nonneg_right hb hc.le
  exact lt_of_mul_lt_mul_left (a := a) (by linarith) (hb0.trans_le hb).le

/-- **Two acute angles.** Let `j` be the first corner of the ranking. The first two inequalities say that the angles `0ij` and `0kj` are acute. -/
theorem acute (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : b i j ≤ d i) (h2 : b k j ≤ d k) :
    (0 < ⟪x i - x 0, x i - x 0⟫ - ⟪x i - x 0, x j - x 0⟫ ∧ 0 < ⟪x k - x 0, x k - x 0⟫ - ⟪x j - x 0, x k - x 0⟫) ∧
      (⟪x i - x 0, x j - x 0⟫ < ⟪x i - x 0, x k - x 0⟫ ∧ ⟪x j - x 0, x k - x 0⟫ < ⟪x i - x 0, x k - x 0⟫) ∧ d j < b j i ∧ d j < b j k := by
  have hV : d j < b j i := one_lt_of_fold H.ij h1 H.ci.b0 H.cj.b0
  have hF : d j < b j k := one_lt_of_fold (by linarith [H.jk]) h2 H.ck.b1 H.cj.b1
  have hY := inner_lt_inner H.rot.rot.swap hx hN hF
  have hW := inner_lt_inner H.rot hx hN hV
  rw [real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)] at hW
  refine ⟨?_, ⟨hY, hW⟩, hV, hF⟩
  rcases le_or_gt (b k i) (d k) with g | g
  · have hT : d i < b i k := one_lt_of_fold (by linarith [H.ik]) g H.ck.b0 H.ci.b1
    have := acute_of_lt H.swap hx hN h2 h1 hT hF hV (by rwa [real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)])
      (by rwa [real_inner_comm (x i - x 0) (x j - x 0), real_inner_comm (x i - x 0) (x k - x 0)])
    rw [real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x j - x 0)] at this
    exact this.symm
  · exact acute_of_lt H hx hN h1 h2 g hV hF hY hW

/-! ### The level of `i` -/

/-- The value at `r` on the screen, if the side `kp` has the value 1, and `i` has the value `1 - e`. -/
theorem side_value {di bij dk bki bkj a c e Dr R : ℝ} (hD : Dr = 1 - dk + bki + bkj) (D0 : 0 < Dr) (h1 : bij * a < di) (he : (di - bij * a) * e = 1 + bij * (1 - a - c))
    (hR : Dr * R = (bki + bkj * a) * (1 - e) + (bkj * c - dk) * 1)
    (hd : (1 + bkj * (1 - a - c)) * (di - bij * a) ≤ (1 + bij * (1 - a - c)) * (1 - dk + bkj * (1 - a))) : 1 - e ≤ R := by
  have A := sub_pos.2 h1
  refine le_of_mul_le_mul_left (a := Dr) ?_ D0
  have k : 1 + bkj * (1 - a - c) ≤ e * (1 - dk + bkj * (1 - a)) := by
    refine le_of_mul_le_mul_left (a := di - bij * a) ?_ A
    rw [← mul_assoc, he]; linarith
  rw [hR, hD]
  linarith

/-- The outline is `i k p 0 r`, and `j` is hidden. The corner `k` is below `i`, and `i` is below the hub. Then `r` is farther than `i` from the side `kp`. -/
theorem level_i (H : Tent x d b i j k p q r) (hx : Function.Injective x) {a c : ℝ} (h : Inside d j a c) (h1 : b i j * a < d i) (h2 : b k j * c < d k)
    (h3 : d j * a < b j i) (h4 : d j * c < b j k) (hi : ⟪x i - x 0, view x i j k a c⟫ < 0) (hk : ⟪x k - x 0, view x i j k a c⟫ < ⟪x i - x 0, view x i j k a c⟫)
    (hd : (1 + b k j * (1 - a - c)) * (d i - b i j * a) ≤ (1 + b i j * (1 - a - c)) * (1 - d k + b k j * (1 - a))) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have O := outline_pent H h h1 h2 h3 h4
  obtain ⟨cp, cr⟩ := caps_above_hub H hx hN O
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have s : ∀ a' c', Side x (view x i j k a c) a' c' → Side x (view x i j k a c) c' a' := fun _ _ => Side.symm
  have hO : HasOutline x (view x i j k a c) ![i, r, 0, p, k] := by
    refine ⟨H.view_ne a c, fun l => ?_⟩
    fin_cases l
    exacts [s _ _ (O.2 4), s _ _ (O.2 3), s _ _ (O.2 2), s _ _ (O.2 1), s _ _ (O.2 0)]
  have inj : Function.Injective ![i, r, 0, p, k] := by
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have A : 0 < d i - b i j * a := by linarith
  obtain ⟨e, he⟩ : ∃ e, (d i - b i j * a) * e = 1 + b i j * (1 - a - c) := ⟨(1 + b i j * (1 - a - c)) / (d i - b i j * a), by field_simp⟩
  have e0 : 0 < e := pos_of_mul_pos_right (a := d i - b i j * a) (by rw [he]; have := mul_pos H.ci.b0 (sub_pos.2 h.lt); linarith) A.le
  obtain ⟨m, m0, mi, mk, -, mp, -, mr⟩ := H.form a c (1 - e) 1
  have mp' : ⟪m, x p - x 0⟫ = 1 := by
    refine mul_left_cancel₀ H.ci.D0.ne' ?_
    rw [mp]; simp only [D]; linear_combination he
  have mr' := side_value rfl H.ck.D0 h1 he mr hd
  have w : ∀ a c : Fin 7, ⟪-m, x a - x c⟫ = ⟪m, x c - x 0⟫ - ⟪m, x a - x 0⟫ := fun a c => by
    rw [inner_neg_left, ← inner_neg_right, ← inner_sub_right]; congr 1; abel
  have L : ∀ a' c' : Fin 7, ⟪x a' - x 0, view x i j k a c⟫ < ⟪x c' - x 0, view x i j k a c⟫ → ⟪view x i j k a c, x a'⟫ < ⟪view x i j k a c, x c'⟫ := fun a' c' h => by
    rw [real_inner_comm, real_inner_comm (x c')]; exact inner_lt h
  have L0 : ⟪x 0 - x 0, view x i j k a c⟫ = 0 := by simp
  refine hN (HubInFront.level (k := 4) (a := 3) (g := -m) inj hO (by norm_num) (by norm_num) (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) (by rw [inner_neg_left, m0, neg_zero]) ?_ ?_ ?_ ?_)
  · interval_cases l
    · exact L i r (by linarith)
    · exact L i 0 (by linarith)
    · exact L i p (by linarith)
  · interval_cases l
    exact L k i hk
  · show ⟪-m, x k - x p⟫ = 0
    rw [w, mp', mk, sub_self]
  · show 0 < ⟪-m, x i - x p⟫
    rw [w, mp', mi]; linarith
  · show ⟪-m, x r - x i⟫ ≤ 0
    rw [w, mi]; linarith
  · show ⟪-m, x k - x i⟫ ≤ 0
    rw [w, mi, mk]; linarith

/-! ### The choice of the view -/

theorem pick_one {g0 g1 φ N : ℝ} (hN : N ≠ 0) (h : 0 < g1) : ∃ t, 0 < t ∧ t < 1 ∧ 0 < (1 - t) * g0 + t * g1 ∧ φ + t * N ≠ 0 := by
  have e1 := ev0 (f := fun ε => ε * g0 + (1 - ε) * g1) (by fun_prop) (by simpa using h)
  have e2 := ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ + (1 - ε) * N ≠ 0 := by
    by_cases h0 : φ + N = 0
    · filter_upwards [self_mem_nhdsWithin] with ε e he
      exact (mul_pos_iff.1 (mul_self_pos.2 (mul_ne_zero (ne_of_gt e) hN))).elim (fun _ => mul_ne_zero (ne_of_gt e) hN (by linarith)) fun _ => mul_ne_zero (ne_of_gt e) hN (by linarith)
    · have c : Continuous fun ε : ℝ => φ + (1 - ε) * N := by fun_prop
      exact (c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_ne (by simpa using h0)
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, h0, h1, h2, h3⟩ := (e0.and (e1.and (e2.and e3))).exists
  exact ⟨1 - ε, h2, by linarith, by simpa using h1, h3⟩

theorem pick {g0 g1 φ N : ℝ} (hN : N ≠ 0) (h : 0 < g0 ∨ 0 < g1) : ∃ t, 0 < t ∧ t < 1 ∧ 0 < (1 - t) * g0 + t * g1 ∧ φ + t * N ≠ 0 := by
  rcases h with h | h
  · obtain ⟨t, t0, t1, t2, t3⟩ := pick_one (g0 := g1) (φ := φ + N) (neg_ne_zero.2 hN) h
    exact ⟨1 - t, by linarith, by linarith, by linarith, fun h => t3 (by linarith)⟩
  · exact pick_one hN h

/-- **Two caps that are not too large.** The caps `p` and `r` are next to the corner `j`, and `j` is the first corner of the ranking. There is no condition on the third cap, and none on the lengths and angles. -/
theorem isLocallyRupert_of_caps (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : b i j ≤ d i) (h2 : b k j ≤ d k)
    (hd : (d i + d k < 1 + b i j ∨ d i + d k < 1 + b k j) ∨ d i + d k = 1 + b i j ∧ d i + d k = 1 + b k j) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨⟨hH, hK⟩, ⟨hY, hW⟩, hV, hF⟩ := acute H hx hN h1 h2
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have b1 := H.ci.b0
  have b2 := H.ck.b1
  have dj := H.cj.d0
  have N : 0 < ⟪x i - x 0, x i - x 0⟫ - 2 * ⟪x i - x 0, x k - x 0⟫ + ⟪x k - x 0, x k - x 0⟫ := by
    rw [← real_inner_sub_sub_self]
    exact real_inner_self_pos.2 (sub_ne_zero.2 fun h => hx.ne hn.2.1.2.1 (sub_left_injective h))
  -- the point of the side `ik`
  obtain ⟨t, t0, t1, hG, hφ⟩ : ∃ t, 0 < t ∧ t < 1 ∧ ((0 < (1 - t) * (1 + b i j - d i - d k) + t * (1 + b k j - d i - d k)) ∨ d i + d k = 1 + b i j ∧ d i + d k = 1 + b k j) ∧
      (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x i - x 0⟫ - ⟪x j - x 0, x k - x 0⟫ + ⟪x i - x 0, x k - x 0⟫) +
        t * (⟪x i - x 0, x i - x 0⟫ - 2 * ⟪x i - x 0, x k - x 0⟫ + ⟪x k - x 0, x k - x 0⟫) ≠ 0 := by
    rcases hd with hd | hd
    · obtain ⟨t, t0, t1, t2, t3⟩ := pick (g0 := 1 + b i j - d i - d k) (g1 := 1 + b k j - d i - d k) N.ne' (hd.imp (fun h => by linarith) fun h => by linarith)
      exact ⟨t, t0, t1, Or.inl t2, t3⟩
    · obtain ⟨t, t0, t1, -, t3⟩ := pick (g0 := 1) (g1 := 1) N.ne' (Or.inl one_pos)
      exact ⟨t, t0, t1, Or.inr hd, t3⟩
  have t1' := sub_pos.2 t1
  -- the heights in the base plane
  have ei : ⟪x i - x 0, view x i j k (1 - t) t⟫ = ⟪x i - x 0, x j - x 0⟫ - (1 - t) * ⟪x i - x 0, x i - x 0⟫ - t * ⟪x i - x 0, x k - x 0⟫ := inner_view' _ _ _
  have ek : ⟪x k - x 0, view x i j k (1 - t) t⟫ = ⟪x j - x 0, x k - x 0⟫ - (1 - t) * ⟪x i - x 0, x k - x 0⟫ - t * ⟪x k - x 0, x k - x 0⟫ := by
    rw [inner_view', real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)]
  have i0 : ⟪x i - x 0, view x i j k (1 - t) t⟫ < 0 := by rw [ei]; linarith only [mul_pos t1' hH, mul_pos t0 (sub_pos.2 hY)]
  have k0 : ⟪x k - x 0, view x i j k (1 - t) t⟫ < 0 := by rw [ek]; linarith [mul_pos t1' (sub_pos.2 hW), mul_pos t0 hK]
  have ne : ⟪x i - x 0, view x i j k (1 - t) t⟫ - ⟪x k - x 0, view x i j k (1 - t) t⟫ ≠ 0 :=
    fun h => hφ (by rw [ei, ek] at h; linarith only [h])
  -- the distances
  have hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 + b k j * (1 - (1 - ε) * (1 - t) - (1 - ε) * t)) * (d i - b i j * ((1 - ε) * (1 - t))) ≤
        (1 + b i j * (1 - (1 - ε) * (1 - t) - (1 - ε) * t)) * (1 - d k + b k j * (1 - (1 - ε) * (1 - t))) ∧
      (1 + b i j * (1 - (1 - ε) * t - (1 - ε) * (1 - t))) * (d k - b k j * ((1 - ε) * t)) ≤
        (1 + b k j * (1 - (1 - ε) * t - (1 - ε) * (1 - t))) * (1 - d i + b i j * (1 - (1 - ε) * t)) := by
    rcases hG with g | ⟨g1, g2⟩
    · have e1 := ev0 (f := fun ε => (1 + b i j * (1 - (1 - ε) * (1 - t) - (1 - ε) * t)) * (1 - d k + b k j * (1 - (1 - ε) * (1 - t))) -
        (1 + b k j * (1 - (1 - ε) * (1 - t) - (1 - ε) * t)) * (d i - b i j * ((1 - ε) * (1 - t)))) (by fun_prop) (by ring_nf at g ⊢; linarith)
      have e2 := ev0 (f := fun ε => (1 + b k j * (1 - (1 - ε) * t - (1 - ε) * (1 - t))) * (1 - d i + b i j * (1 - (1 - ε) * t)) -
        (1 + b i j * (1 - (1 - ε) * t - (1 - ε) * (1 - t))) * (d k - b k j * ((1 - ε) * t))) (by fun_prop) (by ring_nf at g ⊢; linarith)
      filter_upwards [e1, e2] with ε h1 h2
      exact ⟨(sub_pos.1 h1).le, (sub_pos.1 h2).le⟩
    · refine Eventually.of_forall fun ε => ?_
      have e1 : b k j = b i j := by linarith only [g1, g2]
      have e2 : d k = 1 + b i j - d i := by linarith only [g1]
      rw [e1, e2]
      exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩
  have c : Continuous fun ε : ℝ => view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t) := by unfold view; fun_prop
  have v0 : view x i j k ((1 - 0) * (1 - t)) ((1 - 0) * t) = view x i j k (1 - t) t := by norm_num
  have ci := ev0 (f := fun ε => -⟪x i - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫) (by fun_prop) (by simp only [v0]; linarith)
  have ck := ev0 (f := fun ε => -⟪x k - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫) (by fun_prop) (by simp only [v0]; linarith)
  have base : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Inside d j ((1 - ε) * (1 - t)) ((1 - ε) * t) ∧ b i j * ((1 - ε) * (1 - t)) < d i ∧ b k j * ((1 - ε) * t) < d k ∧
      d j * ((1 - ε) * (1 - t)) < b j i ∧ d j * ((1 - ε) * t) < b j k := by
    filter_upwards [self_mem_nhdsWithin, ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp), ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp)] with ε e0 e1 e2
    replace e0 : 0 < ε := e0
    have l1 : (1 - ε) * (1 - t) < 1 := by linarith [mul_pos e1 t0]
    have l2 : (1 - ε) * t < 1 := by linarith [mul_pos e1 t1']
    refine ⟨⟨mul_pos e1 t1', mul_pos e1 t0, by linarith, by linarith⟩, ?_, ?_, ?_, ?_⟩
    · linarith [mul_pos b1 (sub_pos.2 l1)]
    · linarith [mul_pos b2 (sub_pos.2 l2)]
    · linarith [mul_pos dj (sub_pos.2 l1)]
    · linarith [mul_pos dj (sub_pos.2 l2)]
  rcases lt_or_gt_of_ne ne with g | g
  · have cc := ev0 (f := fun ε => ⟪x k - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫ - ⟪x i - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫) (by fun_prop)
      (by simp only [v0]; linarith)
    obtain ⟨ε, ⟨hI, a1, a2, a3, a4⟩, ⟨-, hD2⟩, hk, hc⟩ := (base.and (hD.and (ck.and cc))).exists
    refine hN (level_i H.swap hx hI.symm a2 a1 a4 a3 ?_ ?_ hD2) <;> rw [view_symm]
    · linarith
    · linarith
  · have cc := ev0 (f := fun ε => ⟪x i - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫ - ⟪x k - x 0, view x i j k ((1 - ε) * (1 - t)) ((1 - ε) * t)⟫) (by fun_prop)
      (by simp only [v0]; linarith)
    obtain ⟨ε, ⟨hI, a1, a2, a3, a4⟩, ⟨hD1, -⟩, hi, hc⟩ := (base.and (hD.and (ci.and cc))).exists
    exact hN (level_i H hx hI a1 a2 a3 a4 (by linarith) (by linarith) hD1)

/-! ### The theorems -/

/-- The numbers `d`, `b` of a cap are determined by the cap. -/
theorem cap_unique (H : Tent x d b i j k p q r) {b₁ b₂ d₁ D₁ : ℝ} (e : x 0 + b₁ • x j + b₂ • x k = d₁ • x i + D₁ • x p) (s : 1 + b₁ + b₂ = d₁ + D₁) :
    d₁ = d i ∧ b₁ = b i j := by
  obtain ⟨f1, f2, f3, ⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, r1, r2, r3⟩ := H.dual
  have hD : D d b i j k = 1 - d i + b i j + b i k := rfl
  have e' : D₁ • (x p - x 0) = -d₁ • (x i - x 0) + b₁ • (x j - x 0) + b₂ • (x k - x 0) := by
    have h : D₁ • x p = x 0 + b₁ • x j + b₂ • x k - d₁ • x i := by rw [e]; abel
    have h2 : D₁ = 1 + b₁ + b₂ - d₁ := by linarith only [s]
    rw [smul_sub, h, h2]; module
  have K : ∀ m, D₁ * ⟪m, x p - x 0⟫ = -d₁ * ⟪m, x i - x 0⟫ + b₁ * ⟪m, x j - x 0⟫ + b₂ * ⟪m, x k - x 0⟫ := fun m => by
    have := congrArg (fun z => ⟪m, z⟫) e'
    simpa only [inner_add_right, real_inner_smul_right] using this
  have a1 := K f1
  have a2 := K f2
  have a3 := K f3
  have c1 := H.ci.inner f1
  have c2 := H.ci.inner f2
  have c3 := H.ci.inner f3
  rw [p1, p2, p3] at a1 c1
  rw [q1, q2, q3] at a2 c2
  rw [r1, r2, r3] at a3 c3
  have D0 := H.ci.D0
  generalize D d b i j k = D' at *
  have g1 : D₁ * (1 - ⟪f1, x p - x 0⟫ - ⟪f2, x p - x 0⟫ - ⟪f3, x p - x 0⟫) = 1 := by linarith
  have g2 : D' * (1 - ⟪f1, x p - x 0⟫ - ⟪f2, x p - x 0⟫ - ⟪f3, x p - x 0⟫) = 1 := by linarith only [hD, c1, c2, c3]
  have g : D₁ = D' := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one g2) (g1.trans g2.symm)
  subst g
  exact ⟨by linarith only [a1, c1], by linarith only [a2, c2]⟩

theorem acute_angle {a c o : ℝ³} (h : 0 < ⟪a - o, a - o⟫ - ⟪a - o, c - o⟫) : ∠ o a c < Real.pi / 2 := by
  have e : ⟪o - a, c - a⟫ = ⟪a - o, a - o⟫ - ⟪a - o, c - o⟫ := by
    rw [show o - a = -(a - o) by abel, show c - a = (c - o) - (a - o) by abel, inner_neg_left, inner_sub_right]; ring
  rw [← e] at h
  show Real.arccos (⟪o - a, c - a⟫ / (‖o - a‖ * ‖c - a‖)) < Real.pi / 2
  rw [Real.arccos_lt_pi_div_two]
  exact div_pos h (h.trans_le (real_inner_le_norm _ _))

/-- The ranking, from the values of the caps. -/
theorem first_of_values (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x))
    (h1 : ⟪x i - x 0, x j - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) (h2 : ⟪x j - x 0, x k - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) : b i j ≤ d i ∧ b k j ≤ d k := by
  refine ⟨not_lt.1 fun h => ?_, not_lt.1 fun h => ?_⟩
  · have := inner_lt_inner H.swap hx hN h
    rw [real_inner_comm (x j - x 0) (x k - x 0), real_inner_comm (x i - x 0) (x k - x 0)] at this
    linarith
  · linarith [inner_lt_inner H hx hN h]

theorem two_large_caps (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x))
    (h1 : ⟪x i - x 0, x j - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) (h2 : ⟪x j - x 0, x k - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) :
    (∠ (x 0) (x i) (x j) < Real.pi / 2 ∧ ∠ (x 0) (x k) (x j) < Real.pi / 2) ∧
      ∀ b₁ b₂ d₁ D₁ c₁ c₂ e₁ E₁ : ℝ, x 0 + b₁ • x j + b₂ • x k = d₁ • x i + D₁ • x p → 1 + b₁ + b₂ = d₁ + D₁ →
        x 0 + c₁ • x j + c₂ • x i = e₁ • x k + E₁ • x r → 1 + c₁ + c₂ = e₁ + E₁ →
        1 + b₁ ≤ d₁ + e₁ ∧ 1 + c₁ ≤ d₁ + e₁ ∧ (1 + b₁ < d₁ + e₁ ∨ 1 + c₁ < d₁ + e₁) := by
  obtain ⟨g1, g2⟩ := first_of_values H hx hN h1 h2
  obtain ⟨⟨a1, a2⟩, -⟩ := acute H hx hN g1 g2
  refine ⟨⟨acute_angle a1, acute_angle (by rwa [real_inner_comm (x j - x 0) (x k - x 0)])⟩, fun b₁ b₂ d₁ D₁ c₁ c₂ e₁ E₁ h3 h4 h5 h6 => ?_⟩
  obtain ⟨rfl, rfl⟩ := cap_unique H h3 h4
  obtain ⟨rfl, rfl⟩ := cap_unique H.swap h5 h6
  have key := fun h => hN (isLocallyRupert_of_caps H hx g1 g2 h)
  refine ⟨not_lt.1 fun h => key (Or.inl (Or.inl h)), not_lt.1 fun h => key (Or.inl (Or.inr h)), ?_⟩
  by_contra h
  push Not at h
  rcases h.1.lt_or_eq with l | l
  · exact key (Or.inl (Or.inl l))
  · rcases h.2.lt_or_eq with l' | l'
    · exact key (Or.inl (Or.inr l'))
    · exact key (Or.inr ⟨l, l'⟩)

/-- `d i` is the ratio of the distances of the hub and of `i` from the outer face `jkp`. -/
theorem d_le_half (H : Tent x d b i j k p q r) {t : Finset (Fin 7)} (ht : t = {j, k, p}) (h : ∃ m, IsOuterNormal x t m)
    (hm : ∀ m, IsOuterNormal x t m → 2 * ⟪m, x j - x 0⟫ ≤ ⟪m, x j - x i⟫) : d i ≤ 1 / 2 := by
  subst ht
  obtain ⟨m, hm'⟩ := h
  have g := hm m hm'
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have w : ∀ a c : Fin 7, ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun a c => by rw [← inner_sub_right]; congr 1; abel
  have o1 := on hm' k j (by simp) (by simp)
  have o2 := on hm' p j (by simp) (by simp)
  have o3 := off hm' i j (by simp only [mem_insert, mem_singleton]; grind) (by simp)
  rw [w] at o1 o2 o3
  rw [w j i] at g
  have e := H.ci.inner m
  simp only [D] at e
  rw [show ⟪m, x k - x 0⟫ = ⟪m, x j - x 0⟫ by linarith, show ⟪m, x p - x 0⟫ = ⟪m, x j - x 0⟫ by linarith] at e
  by_contra hd
  have := mul_pos (sub_pos.2 (not_le.1 hd)) (by linarith only [o3] : 0 < ⟪m, x j - x 0⟫ - ⟪m, x i - x 0⟫)
  linarith

theorem near_outer_faces (H : Tent x d b i j k p q r) (hx : Function.Injective x) (h1 : d i ≤ 1 / 2) (h2 : d k ≤ 1 / 2)
    (g1 : ⟪x i - x 0, x j - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) (g2 : ⟪x j - x 0, x k - x 0⟫ ≤ ⟪x i - x 0, x k - x 0⟫) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨a1, a2⟩ := first_of_values H hx hN g1 g2
  exact hN (isLocallyRupert_of_caps H hx a1 a2 (Or.inl (Or.inl (by linarith only [h1, h2, H.ci.b0]))))

theorem _root_.MinimalityExtra.tricappedNopertsHaveTwoLargeCaps : TricappedNopertsHaveTwoLargeCaps := by
  intro x h hN s hs
  replace h : Solid x := h
  obtain ⟨d, b, T⟩ := tent_of_solid h
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact two_large_caps T.rot.swap h.injective hN
  · exact two_large_caps T h.injective hN
  · exact two_large_caps T.rot.rot.swap h.injective hN

theorem _root_.MinimalityExtra.tricappedWithHubNearOuterFacesIsLocallyRupert : TricappedWithHubNearOuterFacesIsLocallyRupert := by
  intro x h h1 h2 h3
  replace h : Solid x := h
  obtain ⟨d, b, T⟩ := tent_of_solid h
  have d1 := d_le_half T rfl (h _ (by decide)) h1
  have d2 := d_le_half T.rot.rot (t := {1, 3, 6}) (by decide) (h _ (by decide)) h2
  have d3 := d_le_half T.rot (by decide) (h _ (by decide)) h3
  have T' := T.rot.swap
  have T'' := T.rot.rot.swap
  rcases le_total ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ with g1 | g1 <;> rcases le_total ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ with g2 | g2 <;>
    rcases le_total ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ with g3 | g3
  all_goals first
    | exact near_outer_faces T h.injective d1 d3 (by linarith) (by linarith)
    | exact near_outer_faces T' h.injective d2 d3 (by rw [real_inner_comm]; linarith) (by linarith only [g2])
    | exact near_outer_faces T'' h.injective d1 d2 (by linarith only [g1]) (by rw [real_inner_comm]; linarith)

/-! ### An example -/

/-- A solid with `d = 3/4`, `b = 3/5` for the two caps next to the corner `2`. -/
noncomputable def exampleCaps : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[45 / 79, 24 / 79, -30 / 79], !₂[-15 / 29, 12 / 29, 12 / 29], !₂[1 / 2, -1 / 3, 1 / 2]]

theorem exampleCaps_solid : Solid exampleCaps := by
  intro t ht
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exampleCaps j⟫ = ⟪!₂[a, c, e], exampleCaps i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], exampleCaps j⟫ < ⟪!₂[a, c, e], exampleCaps i⟫)) → ∃ m, IsOuterNormal exampleCaps t m := fun t a c e h => ⟨_, h⟩
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-5) (-4) ?_
  on_goal 2 => refine key _ 0 (-3) (-2) ?_
  on_goal 3 => refine key _ (-2) 0 (-3) ?_
  on_goal 4 => refine key _ (-4) 0 (-5) ?_
  on_goal 5 => refine key _ (-4) (-5) 0 ?_
  on_goal 6 => refine key _ (-2) (-3) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 3 3 (-1) ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ (-1) 3 3 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exampleCaps, inner3] <;> norm_num)

/-- The conditions of `TricappedNopertsHaveTwoLargeCaps` contradict each other for this solid, with `j = 2`. -/
theorem exampleCaps_isLocallyRupert : IsLocallyRupert (univ.image exampleCaps) := by
  by_contra hN
  have h := (tricappedNopertsHaveTwoLargeCaps exampleCaps exampleCaps_solid hN (1, 2, 3, 5, 4) (by decide) (by simp [exampleCaps, inner3]) (by simp [exampleCaps, inner3])).2
    (3 / 5) (3 / 5) (3 / 4) (29 / 20) (3 / 5) (9 / 8) (3 / 4) (79 / 40) (by ext l; fin_cases l <;> norm_num [exampleCaps]) (by norm_num)
    (by ext l; fin_cases l <;> norm_num [exampleCaps]) (by norm_num)
  norm_num at h

/-- The solid `example30` satisfies the conditions of `TricappedWithHubNearOuterFacesIsLocallyRupert`, with equality. -/
theorem example30_near : (∀ m, IsOuterNormal example30 {2, 3, 5} m → 2 * ⟪m, example30 2 - example30 0⟫ ≤ ⟪m, example30 2 - example30 1⟫) ∧
    (∀ m, IsOuterNormal example30 {1, 3, 6} m → 2 * ⟪m, example30 3 - example30 0⟫ ≤ ⟪m, example30 3 - example30 2⟫) ∧
    ∀ m, IsOuterNormal example30 {1, 2, 4} m → 2 * ⟪m, example30 1 - example30 0⟫ ≤ ⟪m, example30 1 - example30 3⟫ := by
  refine ⟨fun m h => ?_, fun m h => ?_, fun m h => ?_⟩
  · have h1 := on h 3 2 (by simp) (by simp)
    have h2 := on h 5 2 (by simp) (by simp)
    simp [example30, inner3] at h1 h2 ⊢; linarith
  · have h1 := on h 1 3 (by simp) (by simp)
    have h2 := on h 6 3 (by simp) (by simp)
    simp [example30, inner3] at h1 h2 ⊢; linarith
  · have h1 := on h 2 1 (by simp) (by simp)
    have h2 := on h 4 1 (by simp) (by simp)
    simp [example30, inner3] at h1 h2 ⊢; linarith

end Minimality.TricappedInterval

namespace Minimality.HubInFront

open Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³}

/-! ### Views along an outer face -/

/-- A linear function with given values at the corners of the base. -/
theorem Frame.form (F : Frame x d b e f g) (a₁ a₂ a₃ : ℝ) : ∃ h : ℝ³, ⟪h, x 1 - x 0⟫ = a₁ ∧ ⟪h, x 2 - x 0⟫ = a₂ ∧ ⟪h, x 3 - x 0⟫ = a₃ := by
  refine ⟨a₁ • e + a₂ • f + a₃ • g, ?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, real_inner_smul_left, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] <;> ring

/-- The hexagon. The side `63` has the value 0, the corner `1` has the value `E2`, and the corner `2` has the value `N`. -/
theorem hexagon_level_cap (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : 0 < E2 d e f g u) (hN : E2 d e f g u < b 2 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫)
    (k1 : 1 + b 2 1 ≤ d 2 + d 3) (k2 : 1 + b 3 1 ≤ d 2 + d 3) (a1 : ⟪u, x 4⟫ < ⟪u, x 1⟫) (a6 : ⟪u, x 4⟫ < ⟪u, x 6⟫)
    (a2 : ⟪u, x 2⟫ < ⟪u, x 4⟫) (a3 : ⟪u, x 3⟫ < ⟪u, x 4⟫) (a5 : ⟪u, x 5⟫ < ⟪u, x 4⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨s1, s2, s3, s4⟩ := sides hS F h
  obtain ⟨s5, s6⟩ := hexagon_outline hS F h h2
  have hO : HasOutline x u ![4, 1, 6, 3, 5, 2] := ⟨h.ne, fun l => by fin_cases l; exacts [s2, s5, s6, s3, s4, s1]⟩
  have hE : E2 d e f g u = d 2 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪f, u⟫ := rfl
  generalize E2 d e f g u = E at *
  obtain ⟨N, eN⟩ : ∃ N, N = b 2 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫ := ⟨_, rfl⟩
  rw [← eN] at hN
  -- the value at the hub is `d 2 * N - b 2 1 * E`
  obtain ⟨m, m1, m2, m3⟩ := F.form (E - (d 2 * N - b 2 1 * E)) (N - (d 2 * N - b 2 1 * E)) (0 - (d 2 * N - b 2 1 * E))
  have m0 : ⟪m, u⟫ = 0 := by rw [F.inner_eq m u, m1, m2, m3]; linear_combination E * eN - N * hE
  have c6 := F.T.cj.inner m
  have c4 := F.T.ck.inner m
  have D6 := F.T.cj.D0
  have D4 := F.T.ck.D0
  rw [m1, m2, m3] at c6 c4
  have m6 : ⟪m, x 6 - x 0⟫ = 0 - (d 2 * N - b 2 1 * E) := mul_left_cancel₀ D6.ne' (by rw [c6]; simp only [D]; ring)
  have q2 : N - (d 2 * N - b 2 1 * E) ≤ ⟪m, x 4 - x 0⟫ := by
    refine le_of_mul_le_mul_left (a := D d b 3 1 2) ?_ D4
    rw [c4]; simp only [D]
    linarith only [mul_nonneg (sub_nonneg.2 k2) (sub_pos.2 hN).le, mul_nonneg (sub_nonneg.2 k1) h2.le]
  have q1 : E - (d 2 * N - b 2 1 * E) ≤ ⟪m, x 4 - x 0⟫ := by linarith only [hN, q2]
  have w : ∀ a c : Fin 7, ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun a c => by rw [← inner_sub_right]; congr 1; abel
  refine level (k := 5) (a := 2) (g := m) (r := ![4, 1, 6, 3, 5, 2]) (by decide) hO (by norm_num) (by norm_num) (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases l
    exacts [a1, a6]
  · interval_cases l
    exacts [a3, a5, a2]
  · show ⟪m, x 3 - x 6⟫ = 0
    rw [w, m3, m6, sub_self]
  · show 0 < ⟪m, x 4 - x 6⟫
    rw [w, m6]; linarith only [h2, hN, q2]
  · show ⟪m, x 1 - x 4⟫ ≤ 0
    rw [w, m1]; linarith only [hN, q2]
  · show ⟪m, x 2 - x 4⟫ ≤ 0
    rw [w, m2]; linarith only [q2]

/-- The pentagon. The side `42` has the value 0, the corner `1` has the value `E`, and the corner `3` has the value `M`. -/
theorem pentagon_level_corner (hS : Solid x) (F : Frame x d b e f g) (h : HubAt d b e f g u) (h2 : E2 d e f g u < 0)
    (k2 : 1 + b 3 1 ≤ d 2 + d 3) (a4 : ⟪u, x 1⟫ < ⟪u, x 4⟫) (a2 : ⟪u, x 2⟫ < ⟪u, x 1⟫) (a3 : ⟪u, x 3⟫ < ⟪u, x 1⟫) (a5 : ⟪u, x 5⟫ < ⟪u, x 1⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨s1, s2, s3, s4⟩ := sides hS F h
  have s5 := pentagon_outline hS F h h2
  have hO : HasOutline x u ![1, 4, 2, 5, 3] := ⟨h.ne, fun l => by fin_cases l; exacts [s2.symm, s1.symm, s4.symm, s3.symm, s5.symm]⟩
  simp only [E2] at h2
  have h3 := h.E3
  have hs := h.s
  obtain ⟨E, eE⟩ : ∃ E, E = d 3 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) - -⟪g, u⟫ := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M, M = b 3 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫ := ⟨_, rfl⟩
  rw [← eE] at h3
  have q : M ≤ E := by rw [eM, eE]; linarith only [h2, mul_nonneg (sub_nonneg.2 k2) hs.le]
  obtain ⟨m, m1, m2, m3⟩ := F.form (E - (d 3 * M - b 3 1 * E)) (0 - (d 3 * M - b 3 1 * E)) (M - (d 3 * M - b 3 1 * E))
  have m0 : ⟪m, u⟫ = 0 := by rw [F.inner_eq m u, m1, m2, m3]; linear_combination E * eM - M * eE
  have c4 := F.T.ck.inner m
  have D4 := F.T.ck.D0
  rw [m1, m2, m3] at c4
  have m4 : ⟪m, x 4 - x 0⟫ = 0 - (d 3 * M - b 3 1 * E) := mul_left_cancel₀ D4.ne' (by rw [c4]; simp only [D]; ring)
  have w : ∀ a c : Fin 7, ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun a c => by rw [← inner_sub_right]; congr 1; abel
  refine level (k := 4) (a := 1) (g := m) (r := ![1, 4, 2, 5, 3]) (by decide) hO (by norm_num) (by norm_num) (fun l l1 l2 => ?_) (fun l l1 l2 => ?_) m0 ?_ ?_ ?_ ?_
  · interval_cases l
    exact a4
  · interval_cases l
    exacts [a2, a5, a3]
  · show ⟪m, x 2 - x 4⟫ = 0
    rw [w, m2, m4, sub_self]
  · show 0 < ⟪m, x 1 - x 4⟫
    rw [w, m1, m4]; linarith only [h3]
  · show ⟪m, x 4 - x 1⟫ ≤ 0
    rw [w, m1, m4]; linarith
  · show ⟪m, x 3 - x 1⟫ ≤ 0
    rw [w, m1, m3]; linarith

theorem _root_.MinimalityExtra.viewAlongAnOuterFaceIsLocallyRupert : ViewAlongAnOuterFaceIsLocallyRupert := by
  intro x u h hm v1 v2 low ne a6
  obtain ⟨m, hm, m0⟩ := hm
  have hS : Solid x := fun t ht => by
    by_cases h0 : t = {1, 3, 6}
    · exact ⟨m, h0 ▸ hm⟩
    · have : t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}} : Finset (Finset (Fin 7))) ∨ t ∈ ({{1, 2, 3}, {1, 2, 4}, {2, 3, 5}} : Finset (Finset (Fin 7))) := by
        revert h0; revert t; decide +kernel
      rcases this with h1 | h1
      · obtain ⟨m, hm, -⟩ := h.1 t h1; exact ⟨m, hm⟩
      · obtain ⟨m, hm, -⟩ := h.2 t h1; exact ⟨m, hm⟩
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨K, K0, k⟩ := F.signs.2.2.2.2.2.2.2.2.1 m hm
  have z : E2 d e f g u = 0 := by rw [k u] at m0; exact (mul_eq_zero.1 (neg_eq_zero.1 m0)).resolve_left K0.ne'
  have hH := (⟨F.most h (by decide +kernel) (by decide +kernel), F.row13 h (by decide)⟩ : HubAt d b e f g u)
  have mm : 0 < ⟪m, m⟫ := real_inner_self_pos.2 fun h0 => by
    have := off hm 2 1
    rw [h0, inner_zero_left] at this; exact lt_irrefl _ this
  by_contra hN
  -- the inequalities for the caps `6` and `4`
  obtain ⟨g1, g2⟩ := first_of_values F.T.rot.swap hS.injective hN (by rwa [real_inner_comm]) v2
  have k1 : 1 + b 2 1 ≤ d 2 + d 3 := not_lt.1 fun h => hN (isLocallyRupert_of_caps F.T.rot.swap hS.injective g1 g2 (Or.inl (Or.inl h)))
  have k2 : 1 + b 3 1 ≤ d 2 + d 3 := not_lt.1 fun h => hN (isLocallyRupert_of_caps F.T.rot.swap hS.injective g1 g2 (Or.inl (Or.inr h)))
  have c : ∀ n : ℝ³, Tendsto (fun t : ℝ => u + t • n) (𝓝[>] 0) (𝓝 u) := fun n => by
    have : Continuous fun t : ℝ => u + t • n := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have E2m : ∀ t : ℝ, -(K * E2 d e f g (u + t • m)) = t * ⟪m, m⟫ := fun t => by rw [← k, inner_add_right, m0, zero_add, real_inner_smul_right]
  obtain ⟨l2, l2'⟩ := low 2 (by decide)
  obtain ⟨l3, l3'⟩ := low 3 (by decide)
  obtain ⟨l5, l5'⟩ := low 5 (by decide)
  rcases lt_or_gt_of_ne ne with a | a
  · obtain ⟨t, ⟨w1, w2, w3, w4, w5⟩, t0⟩ := (((c m).eventually ((near_hub hH).and ((near_lt a).and ((near_lt l2).and ((near_lt l3).and (near_lt l5)))))).and self_mem_nhdsWithin).exists
    have t0 : 0 < t := t0
    have := pos_of_mul_pos_right (a := K) (b := -E2 d e f g (u + t • m)) (by linarith [E2m t, mul_pos t0 mm]) K0.le
    exact hN (pentagon_level_corner hS F w1 (neg_pos.1 this) k2 w2 w3 w4 w5)
  · have hN0 : 0 < b 2 1 * (-⟪e, u⟫ + -⟪f, u⟫ + -⟪g, u⟫) + -⟪e, u⟫ - E2 d e f g u := by
      refine pos_of_mul_pos_right (a := d 2) ?_ F.T.cj.d0.le
      have := hH.r21
      rw [z]; simp only [E2] at z
      linear_combination this - b 2 1 * z
    obtain ⟨t, ⟨w1, w2, w3, w4, w5, w6, w7⟩, t0⟩ := (((c (-m)).eventually ((near_hub hH).and ((near_lt a).and ((near_lt l2').and ((near_lt l3').and ((near_lt l5').and ((near_lt (a6 a)).and
      (near (G := fun w => b 2 1 * (-⟪e, w⟫ + -⟪f, w⟫ + -⟪g, w⟫) + -⟪e, w⟫ - E2 d e f g w) (by unfold E2; fun_prop) hN0)))))))).and self_mem_nhdsWithin).exists
    have t0 : 0 < t := t0
    have e0 : u + t • -m = u + (-t) • m := by module
    have := pos_of_mul_pos_right (a := K) (b := E2 d e f g (u + t • -m)) (by rw [e0]; linarith only [E2m (-t), mul_pos t0 mm]) K0.le
    exact hN (hexagon_level_cap hS F w1 this (sub_pos.1 w7) k1 k2 w2 w6 w3 w4 w5)

/-- An example for `ViewAlongAnOuterFaceIsLocallyRupert`. -/
noncomputable def exampleView : Fin 7 → ℝ³ :=
  ![0, !₂[1, 1, 0], !₂[-1, 0, 1], !₂[0, 0, 1], !₂[-7 / 23, 8 / 23, 5 / 23], !₂[-5 / 6, -1 / 3, 1], !₂[9 / 8, 1 / 2, -1 / 8]]

theorem exampleView_normal : ∀ s ∈ ([({0, 1, 4}, -1, 1, -3), ({0, 1, 6}, -1, 1, -5), ({0, 2, 4}, -4, -1, -4), ({0, 2, 5}, -2, -1, -2), ({0, 3, 5}, 2, -5, 0), ({0, 3, 6}, 4, -9, 0),
    ({1, 2, 3}, 0, 1, 1), ({1, 2, 4}, -1, 2, 0), ({2, 3, 5}, 0, 0, 2), ({1, 3, 6}, 1, 0, 1)] : List (Finset (Fin 7) × ℝ × ℝ × ℝ)),
    IsOuterNormal exampleView s.1 !₂[s.2.1, s.2.2.1, s.2.2.2] := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exampleView, inner3] <;> norm_num)

theorem exampleView_isLocallyRupert : IsLocallyRupert (univ.image exampleView) := by
  have n := exampleView_normal
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := n
  refine viewAlongAnOuterFaceIsLocallyRupert exampleView !₂[1, -1, -1] ⟨fun t ht => ?_, fun t ht => ?_⟩ ⟨_, n10, by simp [inner3]⟩ (by simp [exampleView, inner3]) (by simp [exampleView, inner3])
    (fun a ha => ?_) (by simp [exampleView, inner3]; norm_num) (fun _ => by simp [exampleView, inner3]; norm_num)
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, n1, by simp [inner3]; norm_num⟩, ⟨_, n2, by simp [inner3]; norm_num⟩, ⟨_, n3, by simp [inner3]⟩, ⟨_, n4, by simp [inner3]⟩,
      ⟨_, n5, by simp [inner3]; norm_num⟩, ⟨_, n6, by simp [inner3]; norm_num⟩]
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [⟨_, n7, by simp [inner3]⟩, ⟨_, n8, by simp [inner3]; norm_num⟩, ⟨_, n9, by simp [inner3]⟩]
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> constructor <;> simp [exampleView, inner3] <;> norm_num

end Minimality.HubInFront
