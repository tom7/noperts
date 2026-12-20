module

public import Minimality.Type29Triangle

/-!
# Type 29: the rim 12364 at the common direction of the facets 012 and 1456

`vW = F0 x F5 = (k a - h c, -(k b + h e), 0)`.  In the frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6` it is `u1 B + u2 C` (up to the factor `s + t - 1`), with `u1 = F8 · vW ≥ 0` and `u2 = F7 · vW ≤ 0`.

* `modesW`: a failure of this rim there is one of `z4 ≤ z6`, `z1 ≤ z6`, (`z1 ≤ z2` and `z1 ≤ z4`), or (`z2 ≤ z3` and `z6 ≤ z3`): four statements for the ten failure modes.
* `z64`: `z6 < z4`, from `OB6` alone.
* `row12_C`: `z1 ≤ z2` at the view `C` (rim 1235), for `k ≤ 1 + c`, `q < 0`.
* `z12`: `z2 < z1` at `vW`, when `t (k - c) ≤ (1 - s) e`.
* `row_vp`: `0 ≤ ⟪vW, p⟫` with `p = -F1 x F2`: the rows 0, 1 and 0, 2 of the rim 0142 at `p`, because `vW = (k - h) (x1 - x0) + h (x2 - x0)`.
* `z12'`: the same when `t (k - c) > (1 - s) e`: then `z1 ≤ z2` and `row12_C` would give `|be B + ga C|^2 ≤ 0`.
* `core_false`: given `z2 < z1` and the inequality `K3`, the other two statements follow from this one inequality and the factorization `X2 p2 - Y2 p1 = (s + t - 1) T J`,
  `J = a (k - 1) - h c > 0`, `T = s p + t q + M > 0` (vertex 6 and the facet 023).

The statements are in terms of `Y = -v`, so the order is reversed: `⟪x i, Y⟫ ≤ ⟪x j, Y⟫` is `z j ≤ z i`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimW
open Minimality.H29.Edge34 Minimality.H29.RimCerts12

def cycW : ZMod 5 → Fin 7 := ![1, 2, 3, 6, 4]
def upW : Finset (Fin 9) := {0, 1, 2, 3, 5, 8}
def dnW : Finset (Fin 9) := {4, 6, 7}

section geom
variable {x : Fin 7 → ℝ³}

/-- **Four statements for the ten failure modes of 12364**, at any view of the closed cone with a direction `d` into the open cone. -/
theorem modesW (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upW then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upW then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upW then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 6 ≤ y 4 ∨ y 6 ≤ y 1 ∨ (y 2 ≤ y 1 ∧ y 4 ≤ y 1) ∨ (y 3 ≤ y 2 ∧ y 3 ≤ y 6) := by
  intro y
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hlin : ∀ i, ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i =
      K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  obtain ⟨B, b', c', d', h1, h2, h3, h4, hm⟩ := CertTree.rim_mode N hN L (m := 5) (by norm_num) (cyc := cycW) (by decide) (U := upW) (D := dnW)
    (by decide) (v := v) (I := ![K * v 0 + d 0, K * v 1 + d 1, K * v 2 + d 2])
    (fun i hi => by
      have h5 := hv i
      have h6 := hKi i
      simp only [hi, ite_true, one_mul] at h5 h6
      refine ⟨h5.elim le_of_lt And.left, ?_⟩
      show 0 < ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i
      rw [hlin]; exact h6)
    (fun i hi => by
      have hi' : i ∉ upW := by revert i; decide
      have h5 := hv i
      have h6 := hKi i
      simp only [hi', ite_false] at h5 h6
      refine ⟨by rcases h5 with h5 | h5 <;> linarith [h5], ?_⟩
      show ffp a b h c e k s t (K * v 0 + d 0) (K * v 1 + d 1) (K * v 2 + d 2) i < 0
      rw [hlin]; linarith)
  have r1 := hm _ (List.mem_cons_self ..)
  have r2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have r3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have r4 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  clear hm
  have r1 : y (cycW (B + b')) ≤ y (cycW B) := r1
  have r2 : y (cycW (B + b')) ≤ y (cycW (B + c')) := r2
  have r3 : y (cycW (B + d')) ≤ y (cycW B) := r3
  have r4 : y (cycW (B + d')) ≤ y (cycW (B + c')) := r4
  have key : ∀ B : ZMod 5, ∀ b' c' d' : Fin 5, 0 < b' → b' < c' → c' < d' →
      (∀ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p ≠ ((6 : Fin 7), (4 : Fin 7)) ∧ p ≠ (6, 1)) →
      ((∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((2 : Fin 7), (1 : Fin 7))) ∧
        (∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((4 : Fin 7), (1 : Fin 7)))) ∨
      ((∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((3 : Fin 7), (2 : Fin 7))) ∧
        (∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((3 : Fin 7), (6 : Fin 7)))) ∨
      ((∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((3 : Fin 7), (2 : Fin 7))) ∧
        (∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((3 : Fin 7), (4 : Fin 7)))) ∨
      ((∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((3 : Fin 7), (1 : Fin 7))) ∧
        (∃ p ∈ [(cycW (B + (b' : ℕ)), cycW B), (cycW (B + (b' : ℕ)), cycW (B + (c' : ℕ))), (cycW (B + (d' : ℕ)), cycW B),
        (cycW (B + (d' : ℕ)), cycW (B + (c' : ℕ)))], p = ((4 : Fin 7), (1 : Fin 7)))) := by
    set_option synthInstance.maxHeartbeats 200000 in
    set_option synthInstance.maxSize 1000 in
    decide
  have hall : ∀ p ∈ [(cycW (B + b'), cycW B), (cycW (B + b'), cycW (B + c')), (cycW (B + d'), cycW B), (cycW (B + d'), cycW (B + c'))],
      y p.1 ≤ y p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3, n4⟩ := hcon
  rcases key B ⟨b', by omega⟩ ⟨c', by omega⟩ ⟨d', h4⟩ h1 h2 h3 (fun p hp => by
    have := hall p hp
    refine ⟨?_, ?_⟩ <;> rintro rfl
    · exact absurd this (not_le.2 n1)
    · exact absurd this (not_le.2 n2)) with
      ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩⟩ | ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩⟩ | ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩⟩ | ⟨⟨_, p, rfl⟩, ⟨_, q, rfl⟩⟩
  · exact absurd (hall _ q) (not_le.2 (n3 (hall _ p)))
  · exact absurd (hall _ q) (not_le.2 (n4 (hall _ p)))
  · exact absurd ((hall _ q).trans n1.le) (not_le.2 (n4 (hall _ p)))
  · have p' : y 3 ≤ y 1 := hall _ p
    have q' : y 4 ≤ y 1 := hall _ q
    rcases le_total (y 2) (y 1) with h | h
    · exact absurd q' (not_le.2 (n3 h))
    · exact absurd (p'.trans n2.le) (not_le.2 (n4 (p'.trans h)))

/-- `z6 < z4` at a view `u1 B + u2 C` with `u1 ≥ 0 ≥ u2`, from `OB6`. -/
theorem z64 (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) {w0 w1 : ℝ}
    (h8 : 0 < ffp a b h c e k s t w0 w1 0 8) (h7 : ffp a b h c e k s t w0 w1 0 7 ≤ 0) : ⟪x 4, Y N w0 w1 0⟫ < ⟪x 6, Y N w0 w1 0⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hY := frame_Y N L w0 w1 0
  rw [mul_zero, zero_smul, zero_add] at hY
  have e1 : (s + t - 1) * ⟪x 4 - x 6, Y N w0 w1 0⟫ =
      -(ffp a b h c e k s t w0 w1 0 8 * ⟪x 4 - x 6, x 4 - x 6⟫ + ffp a b h c e k s t w0 w1 0 7 * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    rw [← real_inner_smul_right, hY, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have p1 := mul_pos h8 hB
  have p2 := mul_nonneg_of_nonpos_of_nonpos h7 hOB.2.2
  by_contra hcon
  push Not at hcon
  have p3 : 0 ≤ ⟪x 4 - x 6, Y N w0 w1 0⟫ := by rw [inner_sub_left]; linarith
  linarith [mul_nonneg hsg.le p3]

/-- **`z1 ≤ z2` at the view `x5 - x6`** (rim 1235), for `k ≤ 1 + c` and `q < 0`. -/
theorem row12_C (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (hq : a * (1 - k) - c * (1 - h) < 0) (hu1 : 0 ≤ s * (k * b + h * e) - (1 - t) * (k * a - h * c)) :
    ⟪x 1 - x 2, x 5 - x 6⟫ ≤ 0 := by
  have hst := H.hst
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have h8 := F8_aux H ht1 h1 hq
  have hs := H.hs
  have ht := H.ht
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hk0 := H.hk
  have f3 := H.x0F8
  have f6 : 0 < e * s + (1 + c - k) * (1 - t) := by
    have p1 := mul_pos H.he hs
    have p2 := mul_nonneg (by linarith : 0 ≤ 1 + c - k) ht0.le
    linarith
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  obtain ⟨X, hX0, hX1, hX2⟩ : ∃ X : ℝ, 0 < X ∧ a * e + b * c < (k * b + h * e) * X ∧ s < (1 - t) * X := by
    have p1 := div_pos hM hH
    have p2 := div_pos hs ht0
    refine ⟨(a * e + b * c) / (k * b + h * e) + s / (1 - t) + 1, by linarith, ?_, ?_⟩
    · rw [← div_lt_iff₀' hH]; linarith
    · rw [← div_lt_iff₀' ht0]; linarith
  have hhs := mul_pos H.hh hs
  have hkt := mul_pos hk0 ht0
  -- the view is `-C`: `Y (-C) = C`
  have r := row_gen N hN ha2 hb0 L 1 (v := ![s, t - 1, 0]) (d := ![X, 0, -1]) (fun i => ?_) 0
  · have e1 : Y N s (t - 1) 0 = x 5 - x 6 := by
      have := diff_Y N L 6 5
      simp [rimCpt] at this
      exact this
    have r' : 0 ≤ ⟪x 2 - x 1, Y N s (t - 1) 0⟫ := r
    rw [e1, ← neg_sub (x 1) (x 2), inner_neg_left] at r'
    linarith
  · fin_cases i
    · right; constructor <;> simp [rimSgn, ffp] <;> linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor <;> simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor <;> simp [rimSgn, ffp] <;> linarith

/-- **`z2 < z1` at a view `u1 B + u2 C`, `u1 > 0 ≥ u2`**, from `z1 ≤ z2` at `C` and `OB6`, when `t (k - c) ≤ (1 - s) e`. -/
theorem z12 (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hC : ⟪x 1 - x 2, x 5 - x 6⟫ ≤ 0) (hbe : 0 < s * k - (1 - t) * c - s * e) (hga : t * (k - c) ≤ (1 - s) * e) {w0 w1 : ℝ}
    (h8 : 0 < ffp a b h c e k s t w0 w1 0 8) (h7 : ffp a b h c e k s t w0 w1 0 7 ≤ 0) : ⟪x 1, Y N w0 w1 0⟫ < ⟪x 2, Y N w0 w1 0⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hY := frame_Y N L w0 w1 0
  rw [mul_zero, zero_smul, zero_add] at hY
  have h12 : (s + t - 1) • (x 1 - x 2) = -(((s + t - 1) * k) • (x 3 - x 6)) + (s * k - (1 - t) * c - s * e) • (x 4 - x 6) +
      (t * (k - c) - (1 - s) * e) • (x 5 - x 6) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
    rw [show x 1 - x 2 = -(x 2 - x 1) by abel, h2, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel,
      show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    module
  have p0 : 0 < ⟪(s + t - 1) • (x 1 - x 2), x 4 - x 6⟫ := by
    rw [h12, inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    have q1 := mul_nonneg (mul_pos hsg H.hk).le (neg_nonneg.2 hOB.1)
    have q2 := mul_pos hbe hB
    have q3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hga) hOB.2.2
    linarith
  rw [real_inner_smul_left] at p0
  have p1 : 0 < ⟪x 1 - x 2, x 4 - x 6⟫ := (mul_pos_iff_of_pos_left hsg).1 p0
  have e1 : (s + t - 1) * ⟪x 1 - x 2, Y N w0 w1 0⟫ =
      -(ffp a b h c e k s t w0 w1 0 8 * ⟪x 1 - x 2, x 4 - x 6⟫ + ffp a b h c e k s t w0 w1 0 7 * ⟪x 1 - x 2, x 5 - x 6⟫) := by
    rw [← real_inner_smul_right, hY, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have p2 := mul_pos h8 p1
  have p3 := mul_nonneg_of_nonpos_of_nonpos h7 hC
  by_contra hcon
  push Not at hcon
  have p4 : 0 ≤ ⟪x 1 - x 2, Y N w0 w1 0⟫ := by rw [inner_sub_left]; linarith
  linarith [mul_nonneg hsg.le p4]

/-- The rows 0, 1 and 0, 2 of the rim 0142 at the line of the facets 015 and 023, `p = -F1 x F2`. -/
theorem rows_p (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hL : h < a) (h1 : h ≤ 1) (hb : b - 1 < a - h) (hJ : h * c < a * (k - 1)) :
    ⟪x 1, Y N (a * (a * (1 - k) - c * (1 - h))) (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))⟫ ≤
      ⟪x 0, Y N (a * (a * (1 - k) - c * (1 - h))) (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))⟫ ∧
    ⟪x 2, Y N (a * (a * (1 - k) - c * (1 - h))) (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))⟫ ≤
      ⟪x 0, Y N (a * (a * (1 - k) - c * (1 - h))) (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))⟫ := by
  have hw := Triangle.wallK N hN L H hL h1 hb hJ
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  have hhc := mul_pos H.hh H.hc
  have hq : a * (1 - k) - c * (1 - h) < 0 := by
    have := mul_nonneg H.hc.le (sub_nonneg.2 h1)
    linarith
  have hhk := hk_of H h1 hq
  have f0 := mul_pos H.x0F4 hM
  have f3 := mul_pos H.ha H.x2F3
  have f5 := mul_pos H.hh (neg_pos.2 hq)
  have f6 := mul_pos H.x24 (sub_pos.2 hJ)
  have f8 : 0 < (1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
      s * (h * (a * (1 - k) - c * (1 - h))) := by
    refine (mul_pos_iff_of_pos_left (mul_pos H.ha H.hh)).1 ?_
    have e8 : a * h * ((1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
        s * (h * (a * (1 - k) - c * (1 - h)))) = s * h * (a * (a * e + a * (1 - k) - c * (1 - b - h))) +
        a * ((1 - t) * a - s * b - s * h + s) * (h * -(a * (1 - k) - c * (1 - h))) := by ring
    rw [e8]
    exact add_pos (mul_pos (mul_pos H.hs H.hh) f3) (mul_pos (mul_pos H.ha H.x0F8) f5)
  unfold D3 at hD
  have ha := H.ha
  have hk0 := H.hk
  obtain ⟨w, hd1, hd2⟩ : ∃ w : ℝ, (a * (1 - k) - c * (1 - h)) * w < -(a * e + b * c) ∧ e < k * w := by
    have p1 := div_pos hM (neg_pos.2 hq)
    have p2 := div_pos H.he hk0
    refine ⟨(a * e + b * c) / (-(a * (1 - k) - c * (1 - h))) + e / k + 1, ?_, ?_⟩
    · have : (a * e + b * c) < -(a * (1 - k) - c * (1 - h)) * ((a * e + b * c) / (-(a * (1 - k) - c * (1 - h))) + e / k + 1) := by
        rw [← div_lt_iff₀' (neg_pos.2 hq)]; linarith
      linarith
    · rw [← div_lt_iff₀' hk0]; linarith
  set v : Fin 3 → ℝ := ![a * (a * (1 - k) - c * (1 - h)), -(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))),
    -(h * (a * (1 - k) - c * (1 - h)))] with hvd
  have hv : ∀ i, 0 < rimSgn12 3 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ rimSgn12 3 i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < rimSgn12 3 i * ffp a b h c e k s t 0 (-w) 1 i) := by
    intro i
    fin_cases i
    · left; simp [rimSgn12, ffp, hvd]; linarith
    · right; constructor <;> simp [rimSgn12, ffp, hvd]
      · linarith
      · exact ha
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn12, ffp, hvd]; ring
      · simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp, hvd]; linarith
    · right; constructor <;> simp [rimSgn12, ffp, hvd] <;> linarith
    · left; simp [rimSgn12, ffp, hvd]; linarith
    · left; simp [rimSgn12, ffp, hvd]; linarith
    · left; simp [rimSgn12, ffp, hvd]; linarith
    · left; simp [rimSgn12, ffp, hvd]; linarith
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hI : ConeS (rimSgn12 3) a b h c e k s t ![K * v 0 + 0, K * v 1 + -w, K * v 2 + 1] := by
    intro i
    show 0 < rimSgn12 3 i * ffp a b h c e k s t (K * v 0 + 0) (K * v 1 + -w) (K * v 2 + 1) i
    have e1 : ffp a b h c e k s t (K * v 0 + 0) (K * v 1 + -w) (K * v 2 + 1) i =
        K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t 0 (-w) 1 i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e1]; have := hKi i; linarith
  have hW : ConeW (rimSgn12 3) a b h c e k s t v := fun i => (hv i).elim le_of_lt And.left
  have r1 := weak_rows12 N hN ha2 hb0 L 3 hI hW 0
  have r2 := weak_rows12 N hN ha2 hb0 L 3 hI hW 2
  exact ⟨r1, r2⟩

/-- **`0 ≤ ⟪vW, p⟫`**, `p = -F1 x F2`, `P = a e - b J`: both rows of `rows_p`. -/
theorem row_vp (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hL : h < a) (h1 : h ≤ 1) (hb : b - 1 < a - h) (hJ : h * c < a * (k - 1)) :
    0 ≤ ⟪Y N (k * a - h * c) (-(k * b + h * e)) 0, Y N (a * (a * (1 - k) - c * (1 - h)))
      (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))⟫ := by
  have hq : a * (1 - k) - c * (1 - h) < 0 := by
    have := mul_nonneg H.hc.le (sub_nonneg.2 h1)
    linarith [mul_pos H.hh H.hc]
  have hhk := hk_of H h1 hq
  obtain ⟨r1, r2⟩ := rows_p N hN ha2 hb0 L H hL h1 hb hJ
  have e1 : Y N (k * a - h * c) (-(k * b + h * e)) 0 = (k - h) • (x 0 - x 1) + h • (x 0 - x 2) := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, coord N L 0, coord N L 2]
    simp [Y, rimCpt]; module
  rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 hhk.le) (sub_nonneg.2 r1)) (mul_nonneg H.hh.le (sub_nonneg.2 r2))

/-- **`z2 < z1` at `u1 B + u2 C`, `u1 > 0 ≥ u2`, when `t (k - c) > (1 - s) e`**: a product of two rows, no linear combination. -/
theorem z12' (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hC : ⟪x 1 - x 2, x 5 - x 6⟫ ≤ 0) (hga : (1 - s) * e < t * (k - c)) {w0 w1 : ℝ}
    (h8 : 0 < ffp a b h c e k s t w0 w1 0 8) (h7 : ffp a b h c e k s t w0 w1 0 7 ≤ 0) : ⟪x 1, Y N w0 w1 0⟫ < ⟪x 2, Y N w0 w1 0⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hY := frame_Y N L w0 w1 0
  rw [mul_zero, zero_smul, zero_add] at hY
  obtain ⟨be, hbe⟩ : ∃ be, be = s * k - (1 - t) * c - s * e := ⟨_, rfl⟩
  obtain ⟨ga, hgad⟩ : ∃ ga, ga = t * (k - c) - (1 - s) * e := ⟨_, rfl⟩
  have hga0 : 0 < ga := by linarith
  have h12 : (s + t - 1) • (x 1 - x 2) = -(((s + t - 1) * k) • (x 3 - x 6)) + (be • (x 4 - x 6) + ga • (x 5 - x 6)) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
    rw [hbe, hgad, show x 1 - x 2 = -(x 2 - x 1) by abel, h2, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel,
      show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    module
  by_contra hcon
  push Not at hcon
  have p0 : 0 ≤ ⟪x 1 - x 2, Y N w0 w1 0⟫ := by rw [inner_sub_left]; linarith
  have e1 : (s + t - 1) * ⟪x 1 - x 2, Y N w0 w1 0⟫ =
      -(ffp a b h c e k s t w0 w1 0 8 * ⟪x 1 - x 2, x 4 - x 6⟫ + ffp a b h c e k s t w0 w1 0 7 * ⟪x 1 - x 2, x 5 - x 6⟫) := by
    rw [← real_inner_smul_right, hY, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hB : ⟪x 1 - x 2, x 4 - x 6⟫ ≤ 0 := by
    by_contra hB
    push Not at hB
    linarith [mul_pos h8 hB, mul_nonneg_of_nonpos_of_nonpos h7 hC, mul_nonneg hsg.le p0]
  have g : ∀ z : ℝ³, (s + t - 1) * ⟪x 1 - x 2, z⟫ = -((s + t - 1) * k * ⟪x 3 - x 6, z⟫) + ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), z⟫ := by
    intro z; rw [← real_inner_smul_left, h12, inner_add_left, inner_neg_left, real_inner_smul_left]
  have hkU := mul_pos hsg H.hk
  have qB : ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), x 4 - x 6⟫ ≤ 0 := by
    have := g (x 4 - x 6)
    linarith [mul_nonneg hsg.le (neg_nonneg.2 hB), mul_nonneg hkU.le (neg_nonneg.2 hOB.1)]
  have qC : ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), x 5 - x 6⟫ ≤ 0 := by
    have := g (x 5 - x 6)
    linarith [mul_nonneg hsg.le (neg_nonneg.2 hC), mul_nonneg hkU.le (neg_nonneg.2 hOB.2.1)]
  rcases le_or_gt be 0 with hb | hb
  · have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at qC
    linarith [mul_pos hga0 hCC, mul_nonneg_of_nonpos_of_nonpos hb hOB.2.2]
  · have hw : ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), be • (x 4 - x 6) + ga • (x 5 - x 6)⟫ ≤ 0 := by
      have e2 : ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), be • (x 4 - x 6) + ga • (x 5 - x 6)⟫ =
          be * ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), x 4 - x 6⟫ + ga * ⟪be • (x 4 - x 6) + ga • (x 5 - x 6), x 5 - x 6⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rw [e2]
      linarith [mul_nonneg hb.le (neg_nonneg.2 qB), mul_nonneg hga0.le (neg_nonneg.2 qC)]
    have hw0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (le_antisymm hw real_inner_self_nonneg)
    let F := s0x_fac29 N.facets
    have n1 : ⟪F.N 7, be • (x 4 - x 6) + ga • (x 5 - x 6)⟫ = 0 := by rw [hw0, inner_zero_right]
    have f4 : ⟪F.N 7, x 4 - x 6⟫ = 0 := by rw [F.inner_sub, F.zero 7 4 (by decide), F.zero 7 6 (by decide), sub_zero]
    have f5 : ⟪F.N 7, x 5 - x 6⟫ < 0 := by
      rw [F.inner_sub, F.zero 7 6 (by decide), sub_zero]; exact F.neg 7 5 (by decide)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, f4, mul_zero, zero_add] at n1
    exact absurd n1 (mul_neg_of_pos_of_neg hga0 f5).ne

/-- **The rim 12364 at `vW`, given `z2 < z1` there** and `K3`: the remaining statements follow from `row_vp`. -/
theorem core_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hJ : h * c < a * (k - 1)) (hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0)
    (z2 : ⟪x 1, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫ < ⟪x 2, Y N (k * a - h * c) (-(k * b + h * e)) 0⟫)
    (hK3 : s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h))) < 0) : False := by
  have ha := H.ha
  have hc := H.hc
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have hst := H.hst
  have hsg : 0 < s + t - 1 := by linarith
  have hhc := mul_pos hh hc
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    have := mul_nonneg ha.le (sub_nonneg.2 hk)
    linarith
  have hL : h < a := by
    have p := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ c) ha.le
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hJ p) hc.le
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos H.hb hc)
  have hch := mul_nonneg hc.le (sub_nonneg.2 h1)
  have hq : a * (1 - k) - c * (1 - h) < 0 := by linarith
  have hhk := hk_of H h1 hq
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hZ := H.x0F4
  have hvp := row_vp N hN ha2 hb0 L H hL h1 hb hJ
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    simp [ffp]; ring
  have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = (1 - s) * (k * b + h * e) - t * (k * a - h * c) := by
    simp [ffp]; ring
  have hv8 : 0 < ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 := by rw [e8]; exact hu1
  have hv7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 ≤ 0 := by rw [e7]; exact hu2
  have z1 := z64 N hOB L H hv8 hv7
  -- the rim 12364 at `vW`
  have hm := modesW N hN L (v := ![k * a - h * c, -(k * b + h * e), 0]) (d := ![0, 0, 1]) (fun i => by
    have p2 := mul_pos (sub_pos.2 hhk) hM
    have p3 := mul_pos hh H.x2F3
    have p3' := mul_pos (sub_pos.2 hhk) ha
    have p4 := mul_pos hk0 hH
    have p6 := mul_pos he hZ
    have p6' := mul_nonneg (by linarith : 0 ≤ 1 + c - k) hH.le
    have p1 := mul_pos hZ hh
    fin_cases i
    · right; constructor
      · refine le_of_eq ?_; simp [upW, ffp]; ring
      · simp [upW, ffp]; linarith
    · left; simp [upW, ffp]; exact p1
    · left; simp [upW, ffp]; linarith
    · left; simp [upW, ffp]; linarith
    · left; simp [upW, ffp]; linarith
    · right; constructor <;> simp [upW, ffp]
    · left; simp [upW, ffp]; linarith
    · right; constructor
      · simp [upW, ffp]; linarith
      · simp [upW, ffp]; exact ht
    · left; simp [upW, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  -- names
  obtain ⟨Yv, hYv⟩ : ∃ Yv, Yv = Y N (k * a - h * c) (-(k * b + h * e)) 0 := ⟨_, rfl⟩
  rw [← hYv] at z1 z2 hm hvp
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = (1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
      s * (h * (a * (1 - k) - c * (1 - h))) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = -D3 a b h c e k s t := ⟨_, rfl⟩
  have hp2p : 0 < p2 := by linarith
  have hp1p : 0 < p1 := by
    have f3 := mul_pos ha H.x2F3
    have f5 := mul_pos hh (neg_pos.2 hq)
    refine (mul_pos_iff_of_pos_left (mul_pos ha hh)).1 ?_
    have e8 : a * h * p1 = s * h * (a * (a * e + a * (1 - k) - c * (1 - b - h))) +
        a * ((1 - t) * a - s * b - s * h + s) * (h * -(a * (1 - k) - c * (1 - h))) := by rw [hp1]; ring
    rw [e8]
    exact add_pos (mul_pos (mul_pos hs hh) f3) (mul_pos (mul_pos ha H.x0F8) f5)
  -- the row in the frame
  have hI : (s + t - 1) * (-(h * (a * (1 - k) - c * (1 - h)))) * ⟪x 3 - x 6, Yv⟫ + p1 * ⟪x 4 - x 6, Yv⟫ + p2 * ⟪x 5 - x 6, Yv⟫ ≤ 0 := by
    have hY := frame_Y N L (a * (a * (1 - k) - c * (1 - h)))
      (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h))))
    have g8 : ffp a b h c e k s t (a * (a * (1 - k) - c * (1 - h)))
      (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h)))) 8 = p1 := by
      rw [hp1]; simp [ffp]; ring
    have g7 : ffp a b h c e k s t (a * (a * (1 - k) - c * (1 - h)))
      (-(h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))) (-(h * (a * (1 - k) - c * (1 - h)))) 7 = p2 := by
      rw [hp2]; simp [ffp, D3]; ring
    rw [g8, g7] at hY
    have p := mul_nonneg hsg.le hvp
    rw [real_inner_comm, ← real_inner_smul_left, hY, inner_neg_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left] at p
    linarith
  have hPB : ⟪x 4 - x 6, Yv⟫ < 0 := by rw [inner_sub_left]; linarith
  -- the two factorizations
  have K1 : 0 < ((1 - t) * c + s * e - s * k + s) * p2 - (t * (1 + c - k) - (s - 1) * e) * p1 := by
    have : ((1 - t) * c + s * e - s * k + s) * p2 - (t * (1 + c - k) - (s - 1) * e) * p1 = (s + t - 1) *
        ((s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) * (a * (k - 1) - h * c)) := by
      rw [hp1, hp2]; unfold D3; ring
    rw [this]; exact mul_pos hsg (mul_pos T6 (sub_pos.2 hJ))
  have K2 : 0 ≤ (k - 1) * p2 + h * (a * (1 - k) - c * (1 - h)) * (t * (1 + c - k) - (s - 1) * e) := by
    have : (k - 1) * p2 + h * (a * (1 - k) - c * (1 - h)) * (t * (1 + c - k) - (s - 1) * e) =
        (a * (k - 1) - h * c) * ((1 - s) * (b * (1 - k) + e * (1 - h)) - t * (a * (1 - k) - c * (1 - h))) := by
      rw [hp2]; unfold D3; ring
    rw [this]
    refine mul_nonneg (sub_pos.2 hJ).le ?_
    have b1 := mul_pos H.hb (sub_pos.2 hk1)
    have b2 := mul_pos he hh
    have b3 := mul_nonneg he.le (sub_nonneg.2 h1)
    have b4 := mul_pos ht (sub_pos.2 hJ)
    have b5 := mul_pos ht (sub_pos.2 hk1)
    rcases le_total 1 s with hs1 | hs1
    · have c1 := mul_nonneg (sub_nonneg.2 hs1) (by linarith : 0 ≤ e - (b * (1 - k) + e * (1 - h)))
      have c2 := H.x2F7
      linarith
    · have c1 : (1 - s) * b ≤ t * a := by
        have d1 := mul_nonneg (sub_nonneg.2 hs1) (mul_pos hh he).le
        have d2 := mul_pos ht hhc
        exact le_of_mul_le_mul_left (by linarith : k * ((1 - s) * b) ≤ k * (t * a)) hk0
      have c2 := mul_le_mul_of_nonneg_right c1 (sub_pos.2 hk1).le
      have c3 := mul_nonneg (sub_nonneg.2 hs1) b3
      have c4 := mul_nonneg ht.le hch
      linarith
  have K3 : 0 < s * p2 - t * p1 := by
    have : s * p2 - t * p1 = (s + t - 1) * -(s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h)))) := by
      rw [hp1, hp2]; unfold D3; ring
    rw [this]; exact mul_pos hsg (neg_pos.2 hK3)
  have h16 : (s + t - 1) • (x 1 - x 6) = s • (x 4 - x 6) + t • (x 5 - x 6) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
      show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    module
  have h32 : (s + t - 1) • (x 3 - x 2) = ((s + t - 1) * (1 - k)) • (x 3 - x 6) + (-((1 - t) * c + s * e - s * k + s)) • (x 4 - x 6) +
      (-(t * (1 + c - k) - (s - 1) * e)) • (x 5 - x 6) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, h2, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel,
      show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    module
  have g16 : (s + t - 1) * ⟪x 1 - x 6, Yv⟫ = s * ⟪x 4 - x 6, Yv⟫ + t * ⟪x 5 - x 6, Yv⟫ := by
    rw [← real_inner_smul_left, h16, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have g32 : (s + t - 1) * ⟪x 3 - x 2, Yv⟫ = (s + t - 1) * (1 - k) * ⟪x 3 - x 6, Yv⟫ + (-((1 - t) * c + s * e - s * k + s)) * ⟪x 4 - x 6, Yv⟫ +
      (-(t * (1 + c - k) - (s - 1) * e)) * ⟪x 5 - x 6, Yv⟫ := by
    rw [← real_inner_smul_left, h32, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  -- `z2 ≤ z3` and `z6 ≤ z3` is impossible
  have G : ¬ (⟪x 3, Yv⟫ ≤ ⟪x 2, Yv⟫ ∧ ⟪x 3, Yv⟫ ≤ ⟪x 6, Yv⟫) := by
    rintro ⟨n1, n2⟩
    have n1' : ⟪x 3 - x 2, Yv⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have n2' : ⟪x 3 - x 6, Yv⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have m1 := mul_nonneg hp2p.le (mul_nonneg hsg.le (neg_nonneg.2 n1'))
    have m2 := mul_nonneg H.x2F7.le (neg_nonneg.2 hI)
    have m3 := mul_nonneg (mul_nonneg hsg.le K2) (neg_nonneg.2 n2')
    have m4 := mul_pos K1 (neg_pos.2 hPB)
    generalize ⟪x 3 - x 6, Yv⟫ = PU at *
    generalize ⟪x 4 - x 6, Yv⟫ = PB at *
    generalize ⟪x 5 - x 6, Yv⟫ = PC at *
    generalize ⟪x 3 - x 2, Yv⟫ = P32 at *
    rw [mul_neg, g32] at m1
    linarith
  -- `z6 < z1`
  have G1 : ⟪x 1, Yv⟫ < ⟪x 6, Yv⟫ := by
    by_contra hcon
    push Not at hcon
    have hPU : 0 < ⟪x 3 - x 6, Yv⟫ := by
      rw [inner_sub_left]
      by_contra h36
      push Not at h36
      exact G ⟨by linarith, by linarith⟩
    have n1 : 0 ≤ ⟪x 1 - x 6, Yv⟫ := by rw [inner_sub_left]; linarith
    have m1 := mul_nonneg hp2p.le (mul_nonneg hsg.le n1)
    have m2 := mul_nonneg ht.le (neg_nonneg.2 hI)
    have m3 := mul_pos (mul_pos ht (mul_pos hsg (mul_pos hh (neg_pos.2 hq)))) hPU
    have m4 := mul_pos K3 (neg_pos.2 hPB)
    rw [g16] at m1
    generalize ⟪x 3 - x 6, Yv⟫ = PU at *
    generalize ⟪x 4 - x 6, Yv⟫ = PB at *
    generalize ⟪x 5 - x 6, Yv⟫ = PC at *
    linarith
  rcases hm with hm | hm | hm | hm
  · linarith
  · linarith
  · linarith [hm.1]
  · exact G hm

/-- **Region W1**: `h c < a (k - 1)`, the view `vW` is in the closed cone of the rim 12364 (`u1 > 0 ≥ u2`), and `x1 - x2` has the signs `+`, `-` on `B`, `C`. -/
structure RegionW1 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hbe : 0 < s * k - (1 - t) * c - s * e
  hga : t * (k - c) ≤ (1 - s) * e

theorem w1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (R : RegionW1 a b h c e k s t) : False := by
  obtain ⟨hJ, hu1, hu2, hbe, hga⟩ := R
  have hq : a * (1 - k) - c * (1 - h) < 0 := by linarith [mul_nonneg H.hc.le (sub_nonneg.2 h1), mul_pos H.hh H.hc]
  have hC := row12_C N hN ha2 hb0 L H ht1 h1 hg hq hu1.le
  have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    simp [ffp]; ring
  have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = (1 - s) * (k * b + h * e) - t * (k * a - h * c) := by
    simp [ffp]; ring
  refine core_false N hN hOB ha2 hb0 L H h1 hg hb T6 hJ hu1 hu2 (z12 N hOB L H hC hbe hga (by rw [e8]; exact hu1) (by rw [e7]; exact hu2)) ?_
  have hL : h < a := by
    have p := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ c) H.ha.le
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hJ p) H.hc.le
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  obtain ⟨p1, hp1⟩ : ∃ p1, p1 = (1 - t) * (-(a * (a * (1 - k) - c * (1 - h)))) + s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) +
      s * (h * (a * (1 - k) - c * (1 - h))) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2, p2 = -D3 a b h c e k s t := ⟨_, rfl⟩
  have hp2p : 0 < p2 := by linarith
  have hp1p : 0 < p1 := by
    refine (mul_pos_iff_of_pos_left (mul_pos H.ha H.hh)).1 ?_
    have e8 : a * h * p1 = s * h * (a * (a * e + a * (1 - k) - c * (1 - b - h))) +
        a * ((1 - t) * a - s * b - s * h + s) * (h * -(a * (1 - k) - c * (1 - h))) := by rw [hp1]; ring
    rw [e8]
    exact add_pos (mul_pos (mul_pos H.hs H.hh) (mul_pos H.ha H.x2F3)) (mul_pos (mul_pos H.ha H.x0F8) (mul_pos H.hh (neg_pos.2 hq)))
  have K1 : ((1 - t) * c + s * e - s * k + s) * p2 - (t * (1 + c - k) - (s - 1) * e) * p1 = (s + t - 1) *
      ((s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) * (a * (k - 1) - h * c)) := by
    rw [hp1, hp2]; unfold D3; ring
  have K1' := mul_pos hsg (mul_pos T6 (sub_pos.2 hJ))
  have K3 : s * p2 - t * p1 = (s + t - 1) * -(s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h)))) := by
    rw [hp1, hp2]; unfold D3; ring
  have q1 := mul_pos hbe hp2p
  have q2 := mul_nonneg (sub_nonneg.2 hga) hp1p.le
  have q3 : 0 < (s + t - 1) * -(s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h)))) := by
    rw [← K3]; linarith
  exact neg_pos.1 ((mul_pos_iff_of_pos_left hsg).1 q3)

/-- **Region W2**: as `RegionW1`, with `t (k - c) > (1 - s) e` and the inequality `K3`. -/
structure RegionW2 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hu2 : (1 - s) * (k * b + h * e) - t * (k * a - h * c) ≤ 0
  hga : (1 - s) * e < t * (k - c)
  hK3 : s * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + t * (a * (a * (1 - k) - c * (1 - h))) < 0

theorem w2_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (R : RegionW2 a b h c e k s t) : False := by
  obtain ⟨hJ, hu1, hu2, hga, hK3⟩ := R
  have hq : a * (1 - k) - c * (1 - h) < 0 := by linarith [mul_nonneg H.hc.le (sub_nonneg.2 h1), mul_pos H.hh H.hc]
  have hC := row12_C N hN ha2 hb0 L H ht1 h1 hg hq hu1.le
  have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    simp [ffp]; ring
  have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = (1 - s) * (k * b + h * e) - t * (k * a - h * c) := by
    simp [ffp]; ring
  exact core_false N hN hOB ha2 hb0 L H h1 hg hb T6 hJ hu1 hu2 (z12' N hOB L H hC hga (by rw [e8]; exact hu1) (by rw [e7]; exact hu2)) hK3

/-- `RegionW1` in the letters of the normal form. -/
def RegionW1N (N : NF29 x) : Prop := RegionW1 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW1N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w1_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith) R

/-- `RegionW2` in the letters of the normal form. -/
def RegionW2N (N : NF29 x) : Prop := RegionW2 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW2_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW2N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w2_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith) R

end geom

/-- The open statement `Triangle.StageGOpen29Q3` with two more hypotheses, the negations of `RegionW1N` and `RegionW2N`. -/
def StageGOpen29Q5 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RegionW1N N → ¬ RegionW2N N → False

theorem stageGOpen29Q3_of_Q5 (hQ : StageGOpen29Q5) : Triangle.StageGOpen29Q3 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK
    (fun R => regionW1_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)
    (fun R => regionW2_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimW
