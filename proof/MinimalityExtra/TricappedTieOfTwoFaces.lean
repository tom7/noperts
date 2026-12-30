module

public import MinimalityExtra.TricappedInterval
public import MinimalityExtra.FaceParallelToABaseEdge
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.LeverPentagon

/-!
# A tie of two faces: the outer face `ijr` is parallel to `0k`, and the plane of `0kp` is parallel to `ij`

The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, and the caps `p`, `q`, `r` are opposite to `i`, `j`, `k`.
Here `b i j = d i` and `d k = 1`. So the faces `0kp` and `ijr` are parallel. `FaceParallelToABaseEdge` settles this case if `d i ≤ b k j`.
If the solid is not locally Rupert, then

* `cap_perp`: The edge from the hub to the cap `r` is perpendicular to both faces.
* `angle_nonneg`: Seen along this edge, the angle at the hub between `i` and `j` is not obtuse, if `b k j < d i`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open Minimality.TricappedInterval Minimality.FaceParallelToABaseEdge

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- The values at the vertices of a linear function on the screen of `view x i j k α β`, with the value `y` at `i` and `z` at `k`. -/
structure Vals (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i j k p q r : Fin 7) (α β y z : ℝ) (v : Fin 7 → ℝ) : Prop where
  v0 : v 0 = 0
  vi : v i = y
  vk : v k = z
  vj : v j = α * y + β * z
  vp : D d b i j k * v p = (b i j * α - d i) * y + (b i j * β + b i k) * z
  vq : D d b j i k * v q = (b j i - d j * α) * y + (b j k - d j * β) * z
  vr : D d b k i j * v r = (b k i + b k j * α) * y + (b k j * β - d k) * z

theorem side (H : Tent x d b i j k p q r) {α β : ℝ} (y z M : ℝ) {a c : Fin 7}
    (h : ∀ v, Vals d b i j k p q r α β y z v → v a = M ∧ v c = M ∧ ∀ l, l ≠ a → l ≠ c → v l < M) : Side x (view x i j k α β) a c := by
  obtain ⟨m, m0, mi, mk, mj, mp, mq, mr⟩ := H.form α β y z
  obtain ⟨h1, h2, h3⟩ := h (fun l => ⟪m, x l - x 0⟫) ⟨by simp, mi, mk, mj, mp, mq, mr⟩
  exact side_of m0 h1 h2 h3

theorem val_eq {D v M X : ℝ} (hD : 0 < D) (e : D * v = X) (h : X = D * M) : v = M := mul_left_cancel₀ hD.ne' (e.trans h)

/-- The height of a vertex in the view. -/
theorem height_view (x : Fin 7 → ℝ³) (i j k l : Fin 7) (α β : ℝ) : ⟪x l - x 0, view x i j k α β⟫ =
    ⟪x l - x 0, x j - x 0⟫ - α * ⟪x l - x 0, x i - x 0⟫ - β * ⟪x l - x 0, x k - x 0⟫ := inner_view' _ _ _

/-! ### Views next to the edge `ij` -/

/-- The outline for `perp_nonneg`. -/
theorem outline_hidden (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) (h1 : d j < b j i) {ε : ℝ} (e0 : 0 < ε)
    (E1 : 0 < 1 - ε * (1 + d i + d i * ε + b k j + b k j * ε)) (E2 : 0 < b j i - d j * (1 + ε ^ 2)) (E3 : 0 < b j k - d j * ε)
    (E4 : 0 < 1 - ε * (b k i + 1)) : HasOutline x (view x i j k (1 + ε ^ 2) ε) ![k, j, r, 0] := by
  have di := H.ci.d0
  have dj := H.cj.d0
  have bik := H.ci.b1
  have bjk := H.cj.b1
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have ε1 : ε < 1 := by
    have := mul_pos e0 (add_pos_of_pos_of_nonneg di (mul_pos di e0).le)
    have := mul_pos e0 (add_pos_of_pos_of_nonneg bkj (mul_pos bkj e0).le)
    linarith
  have e2 : 0 < ε ^ 2 := by positivity
  have e2' : ε ^ 2 < ε := by nlinarith
  have k1 := mul_pos di e0
  have k2 := mul_pos bkj e0
  have k3 := mul_pos di e2
  have k4 := mul_pos bkj e2
  have k5 := mul_pos bki e0
  have hD1 : D d b i j k = 1 + b i k := by simp only [D, e]; ring
  have hD2 : D d b j i k = 1 - d j + b j i + b j k := rfl
  have hD3 : D d b k i j = b k i + b k j := by simp only [D, e']; ring
  have P1 := H.ci.D0
  have P2 := H.cj.D0
  have P3 := H.ck.D0
  refine ⟨H.view_ne _ _, fun l => ?_⟩
  fin_cases l
  · -- `k j`
    change Side x _ k j
    refine side H (1 - ε) (1 + ε ^ 2) (1 + ε ^ 2) fun v V => ⟨V.vk, by rw [V.vj]; ring, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; linarith
    · rw [V.vi]; linarith
    · exact absurd rfl n2
    · exact absurd rfl n1
    · refine lt_of P1 V.vp ?_
      rw [hD1, e]
      nlinarith
    · refine lt_of P2 V.vq ?_
      rw [hD2]
      nlinarith
    · refine lt_of P3 V.vr ?_
      rw [hD3, e']
      nlinarith
  · -- `j r`
    change Side x _ j r
    have K : 0 < 1 + ε ^ 2 + b k i * ε := by positivity
    refine side H (1 + b k i * ε) (-(b k i * ε ^ 2)) (1 + ε ^ 2 + b k i * ε) fun v V => ⟨by rw [V.vj]; ring, val_eq P3 V.vr (by rw [hD3, e']; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; exact K
    · rw [V.vi]; linarith
    · exact absurd rfl n1
    · rw [V.vk]; nlinarith
    · refine lt_of P1 V.vp ?_
      rw [hD1, e]
      have := mul_pos bki e2
      nlinarith [mul_pos (mul_pos bki e2) bik, mul_pos (mul_pos bki e2) k1]
    · refine lt_of P2 V.vq ?_
      rw [hD2]
      have := mul_pos (mul_pos bki e2) (show 0 < b j k - d j * ε from E3)
      nlinarith [mul_pos bjk K, mul_pos dj e2, mul_pos (mul_pos dj e2) k5, mul_pos (show 0 < b j i - d j by linarith) e2]
    · exact absurd rfl n2
  · -- `r 0`
    change Side x _ r 0
    have T : 0 < 1 - b k j * ε := by nlinarith
    refine side H (-(1 - b k j * ε)) (-(b k i + b k j * (1 + ε ^ 2))) 0 fun v V => ⟨val_eq P3 V.vr (by rw [e']; ring), V.v0, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n2
    · rw [V.vi]; linarith
    · rw [V.vj]; nlinarith [mul_pos T e2, mul_pos e0 bki, mul_pos e0 bkj, mul_pos k2 e2]
    · rw [V.vk]; nlinarith
    · refine lt_of P1 V.vp ?_
      rw [e]
      nlinarith [mul_pos k3 T, mul_pos (add_pos k1 bik) (show 0 < b k i + b k j * (1 + ε ^ 2) by positivity)]
    · refine lt_of P2 V.vq ?_
      nlinarith [mul_pos (show 0 < b j i - d j * (1 + ε ^ 2) from E2) T, mul_pos (show 0 < b j k - d j * ε from E3) (show 0 < b k i + b k j * (1 + ε ^ 2) by positivity)]
    · exact absurd rfl n1
  · -- `0 k`
    change Side x _ 0 k
    refine side H (-1) 0 0 fun v V => ⟨V.v0, V.vk, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n1
    · rw [V.vi]; norm_num
    · rw [V.vj]; linarith
    · exact absurd rfl n2
    · refine lt_of P1 V.vp ?_
      rw [e]; linarith
    · refine lt_of P2 V.vq ?_
      linarith
    · refine lt_of P3 V.vr ?_
      nlinarith

/-- The outline for `perp_nonpos`. -/
theorem outline_visible (H : Tent x d b i j k p q r) (e : b i j = d i) (e' : d k = 1) (h1 : d j < b j i) {ε : ℝ} (e0 : 0 < ε)
    (E1 : 0 < 1 - ε * (1 + d i + d j + b k i)) (E2 : 0 < b j i - d j * (1 + ε ^ 2)) (E4 : 0 < b i k - d i * ε) :
    HasOutline x (view x i j k (1 + ε ^ 2) (-ε)) ![k, i, j, r, 0] := by
  have di := H.ci.d0
  have dj := H.cj.d0
  have bik := H.ci.b1
  have bjk := H.cj.b1
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have k1 := mul_pos di e0
  have k2 := mul_pos bkj e0
  have k6 := mul_pos dj e0
  have k5 := mul_pos bki e0
  have ε1 : ε < 1 := by linarith
  have e2 : 0 < ε ^ 2 := by positivity
  have e2' : ε ^ 2 < ε := by nlinarith
  have k3 := mul_pos di e2
  have k4 := mul_pos bkj e2
  have hD1 : D d b i j k = 1 + b i k := by simp only [D, e]; ring
  have hD2 : D d b j i k = 1 - d j + b j i + b j k := rfl
  have hD3 : D d b k i j = b k i + b k j := by simp only [D, e']; ring
  have P1 := H.ci.D0
  have P2 := H.cj.D0
  have P3 := H.ck.D0
  have K : 0 < 1 - b k i * ε := by linarith
  have Q0 : 0 < b j k + d j * ε := by positivity
  refine ⟨H.view_ne _ _, fun l => ?_⟩
  fin_cases l
  · -- `k i`
    change Side x _ k i
    refine side H 1 1 1 fun v V => ⟨V.vk, V.vi, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; norm_num
    · exact absurd rfl n2
    · rw [V.vj]; linarith
    · exact absurd rfl n1
    · refine lt_of P1 V.vp ?_
      rw [hD1, e]; nlinarith
    · refine lt_of P2 V.vq ?_
      rw [hD2]; nlinarith [mul_pos dj e2]
    · refine lt_of P3 V.vr ?_
      rw [hD3, e']; nlinarith
  · -- `i j`
    change Side x _ i j
    refine side H 1 ε 1 fun v V => ⟨V.vi, by rw [V.vj]; ring, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; norm_num
    · exact absurd rfl n1
    · exact absurd rfl n2
    · rw [V.vk]; exact ε1
    · refine lt_of P1 V.vp ?_
      rw [hD1, e]; nlinarith [mul_pos bik (sub_pos.2 ε1)]
    · refine lt_of P2 V.vq ?_
      rw [hD2]; nlinarith [mul_pos bjk (sub_pos.2 ε1)]
    · refine lt_of P3 V.vr ?_
      rw [hD3, e']; nlinarith
  · -- `j r`
    change Side x _ j r
    have K' : 0 < 1 + ε ^ 2 - b k i * ε := by linarith
    refine side H (1 - b k i * ε) (-(b k i * ε ^ 2)) (1 + ε ^ 2 - b k i * ε) fun v V => ⟨by rw [V.vj]; ring, val_eq P3 V.vr (by rw [hD3, e']; ring), H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · rw [V.v0]; exact K'
    · rw [V.vi]; linarith
    · exact absurd rfl n1
    · rw [V.vk]; nlinarith [mul_pos bki e2]
    · refine lt_of P1 V.vp ?_
      rw [hD1, e]
      nlinarith [mul_pos (mul_pos bki e2) (show 0 < b i k - d i * ε from E4), mul_pos bik K', mul_pos k3 k5]
    · refine lt_of P2 V.vq ?_
      rw [hD2]
      nlinarith [mul_pos (mul_pos bki e2) Q0, mul_pos bjk K', mul_pos (show 0 < b j i - d j by nlinarith [mul_pos dj e2]) e2, mul_pos (mul_pos dj e2) K]
    · exact absurd rfl n2
  · -- `r 0`
    change Side x _ r 0
    have T : 0 < 1 + b k j * ε := by linarith
    have T' : 0 < b k i + b k j * (1 + ε ^ 2) := by positivity
    refine side H (-(1 + b k j * ε)) (-(b k i + b k j * (1 + ε ^ 2))) 0 fun v V => ⟨val_eq P3 V.vr (by rw [e']; ring), V.v0, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n2
    · rw [V.vi]; linarith
    · rw [V.vj]; nlinarith
    · rw [V.vk]; linarith
    · refine lt_of P1 V.vp ?_
      rw [e]
      nlinarith [mul_pos k3 T, mul_pos (show 0 < b i k - d i * ε from E4) T']
    · refine lt_of P2 V.vq ?_
      nlinarith [mul_pos (show 0 < b j i - d j * (1 + ε ^ 2) from E2) T, mul_pos Q0 T']
    · exact absurd rfl n1
  · -- `0 k`
    change Side x _ 0 k
    refine side H (-1) 0 0 fun v V => ⟨V.v0, V.vk, H.all ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> intro n1 n2
    · exact absurd rfl n1
    · rw [V.vi]; norm_num
    · rw [V.vj]; linarith
    · exact absurd rfl n2
    · refine lt_of P1 V.vp ?_
      rw [e]; linarith
    · refine lt_of P2 V.vq ?_
      linarith
    · refine lt_of P3 V.vr ?_
      nlinarith

/-- Look along `ij`, and turn a little so that `i` is hidden behind `j`. The outline is `k j r 0`. -/
theorem perp_nonneg (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1) :
    0 ≤ ⟪x r - x 0, x k - x 0⟫ := by
  by_contra hW
  push Not at hW
  obtain ⟨h1, hr, hk, hi⟩ := heights H hx hN e
  have di := H.ci.d0
  have dj := H.cj.d0
  have bik := H.ci.b1
  have bjk := H.cj.b1
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hr' : ⟪x r - x 0, x j - x 0⟫ = ⟪x r - x 0, x i - x 0⟫ := by
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right] at hr; linarith
  have hk' : ⟪x k - x 0, x j - x 0⟫ - ⟪x k - x 0, x i - x 0⟫ < 0 := by
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right] at hk; linarith
  obtain ⟨ε, e0, E1, E2, E3, E4, E5, E6⟩ := (pos.and
    ((ev0 (f := fun ε => 1 - ε * (1 + d i + d i * ε + b k j + b k j * ε)) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => b j i - d j * (1 + ε ^ 2)) (by fun_prop) (by simpa using h1)).and
    ((ev0 (f := fun ε => b j k - d j * ε) (by fun_prop) (by simpa using bjk)).and
    ((ev0 (f := fun ε => 1 - ε * (b k i + 1)) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => -⟪x r - x 0, x k - x 0⟫ - ε * ⟪x r - x 0, x i - x 0⟫) (by fun_prop) (by simpa using hW)).and
    (ev0 (f := fun ε => -(⟪x k - x 0, x j - x 0⟫ - (1 + ε ^ 2) * ⟪x k - x 0, x i - x 0⟫ - ε * ⟪x k - x 0, x k - x 0⟫)) (by fun_prop) (by simpa using hk')))))))).exists
  have hO := outline_hidden H e e' h1 e0 E1 E2 E3 E4
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have inj : Function.Injective ![k, j, r, 0] := by
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have L0 : ⟪x 0 - x 0, view x i j k (1 + ε ^ 2) ε⟫ = 0 := by simp
  have yk : ⟪x k - x 0, view x i j k (1 + ε ^ 2) ε⟫ < 0 := by rw [height_view]; linarith
  have yr : 0 < ⟪x r - x 0, view x i j k (1 + ε ^ 2) ε⟫ := by
    rw [height_view, hr']; nlinarith [mul_pos e0 E5]
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) inj hO 1 fun t t1 t2 => ?_)
  fin_cases t
  exacts [Or.inl (inner_lt (by simpa using yk)), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt (by simpa using yr))]

/-- Look along `ij`, and turn a little to the other side. The outline is `k i j r 0`. -/
theorem perp_nonpos (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1) :
    ⟪x r - x 0, x k - x 0⟫ ≤ 0 := by
  by_contra hW
  push Not at hW
  obtain ⟨h1, hr, hk, hi⟩ := heights H hx hN e
  have di := H.ci.d0
  have dj := H.cj.d0
  have bik := H.ci.b1
  have bjk := H.cj.b1
  have bki := H.ck.b0
  have bkj := H.ck.b1
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  have N : 0 < ⟪x j - x i, x j - x i⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (Ne.symm hn.2.1.1)))
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have w : ∀ a : ℝ³, ⟪a, x j - x i⟫ = ⟪a, x j - x 0⟫ - ⟪a, x i - x 0⟫ := fun a => by
    rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right]
  have hr' : ⟪x r - x 0, x j - x 0⟫ = ⟪x r - x 0, x i - x 0⟫ := by rw [w] at hr; linarith
  have hk' : ⟪x k - x 0, x j - x 0⟫ - ⟪x k - x 0, x i - x 0⟫ < 0 := by rw [w] at hk; linarith
  have hij : 0 < ⟪x j - x 0, x j - x 0⟫ - ⟪x j - x 0, x i - x 0⟫ - (⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x i - x 0⟫) := by
    rw [← w, ← w, ← inner_sub_left]; convert N using 2; abel
  obtain ⟨ε, e0, E1, E2, E4, E5, E6, E7⟩ := (pos.and
    ((ev0 (f := fun ε => 1 - ε * (1 + d i + d j + b k i)) (by fun_prop) (by simp)).and
    ((ev0 (f := fun ε => b j i - d j * (1 + ε ^ 2)) (by fun_prop) (by simpa using h1)).and
    ((ev0 (f := fun ε => b i k - d i * ε) (by fun_prop) (by simpa using bik)).and
    ((ev0 (f := fun ε => ⟪x r - x 0, x k - x 0⟫ - ε * ⟪x r - x 0, x i - x 0⟫) (by fun_prop) (by simpa using hW)).and
    ((ev0 (f := fun ε => -(⟪x k - x 0, x j - x 0⟫ - (1 + ε ^ 2) * ⟪x k - x 0, x i - x 0⟫ - (-ε) * ⟪x k - x 0, x k - x 0⟫)) (by fun_prop) (by simpa using hk')).and
    (ev0 (f := fun ε => (⟪x j - x 0, x j - x 0⟫ - (1 + ε ^ 2) * ⟪x j - x 0, x i - x 0⟫ - (-ε) * ⟪x j - x 0, x k - x 0⟫) -
      (⟪x i - x 0, x j - x 0⟫ - (1 + ε ^ 2) * ⟪x i - x 0, x i - x 0⟫ - (-ε) * ⟪x i - x 0, x k - x 0⟫)) (by fun_prop) (by simpa using hij)))))))).exists
  have hO := outline_visible H e e' h1 e0 E1 E2 E4
  have inj : Function.Injective ![k, i, j, r, 0] := by
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  have yk : ⟪x k - x 0, view x i j k (1 + ε ^ 2) (-ε)⟫ < 0 := by rw [height_view]; linarith
  have yi : ⟪x i - x 0, view x i j k (1 + ε ^ 2) (-ε)⟫ < ⟪x j - x 0, view x i j k (1 + ε ^ 2) (-ε)⟫ := by
    rw [height_view, height_view]; linarith
  have yr : 0 < ⟪x r - x 0, view x i j k (1 + ε ^ 2) (-ε)⟫ := by
    rw [height_view, hr']; nlinarith [mul_pos e0 E5]
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) inj hO 2 fun t t1 t2 => ?_)
  fin_cases t
  exacts [Or.inl (inner_lt (by simpa using yk)), Or.inr (inner_lt yi), absurd rfl t1, absurd rfl t2, Or.inl (inner_lt (by simpa using yr))]

/-- **The edge from the hub to the cap `r` is perpendicular to the parallel faces `0kp` and `ijr`.** -/
theorem cap_perp (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (e : b i j = d i) (e' : d k = 1) :
    ⟪x r - x 0, x k - x 0⟫ = 0 ∧ ⟪x r - x 0, x j - x 0⟫ = ⟪x r - x 0, x i - x 0⟫ := by
  refine ⟨le_antisymm (perp_nonpos H hx hN e e') (perp_nonneg H hx hN e e'), ?_⟩
  have hr := (heights H hx hN e).2.1
  rw [show x j - x i = (x j - x 0) - (x i - x 0) by abel, inner_sub_right] at hr
  linarith

end Minimality.TieOfTwoFaces
