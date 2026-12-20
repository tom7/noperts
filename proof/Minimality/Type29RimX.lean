module

public import Minimality.Type29RimV

/-!
# Type 29: the rim 12364 at `vW` for `a (k - 1) < h c`

The statements of `RimW.modesW` again, now from one row of the rim 1435: `0 ≤ ⟪x1 - x5, m⟫`, `m = F1 x F6` the line of the facets 015 and 234 (`row15`).
With `E = s B - (s - 1) C = (s + t - 1) (x1 - x5)`, `vW = u1 B + u2 C` and `Z = k a - h c`:
`u1 E = s vW + (s + t - 1) Z C`.

* `w4_G`: `z2 ≤ z3`, `z6 ≤ z3` at `vW` is impossible: `row15` and `row12_C`, the second with a multiplier proportional to `h c - a (k - 1)`.
* `w4_false`: then `z6 < z1` from `row15`, and `z2 < z1` from `z12`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimX
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.RimW

/-- `vW = u1 B + u2 C` (up to the factor `s + t - 1`). -/
def u1 (a b h c e k s t : ℝ) : ℝ := s * (k * b + h * e) - (1 - t) * (k * a - h * c)
def u2 (a b h c e k s t : ℝ) : ℝ := (1 - s) * (k * b + h * e) - t * (k * a - h * c)
/-- The coordinates of `x2` on `B`, `C`. -/
def X2 (c e k s t : ℝ) : ℝ := (1 - t) * c + s * e - s * k + s
def Y2 (c e k s t : ℝ) : ℝ := t * (1 + c - k) - (s - 1) * e
/-- The coordinate of `m` on `B`; the one on `C` is `(a - h) Y2`. -/
def mB (a h c e k s t : ℝ) : ℝ := (1 - t) * a * (1 + c - k) + s * e * (a - h) - s * h * (1 + c - k)
def W (a h c e k s t : ℝ) : ℝ := (s - 1) * (Y2 c e k s t * (k * a - h * c - h) + h * (1 + c - k) * t)

/-- **Region W4**: `a (k - 1) < h c`, the cones of 12364 at `vW` and of 1435 at `m`, and the signs of the remaining coefficients. -/
structure RegionW4 (a b h c e k s t : ℝ) : Prop where
  hJ : a * (k - 1) < h * c
  hL : h < a
  hq : a * (1 - k) - c * (1 - h) < 0
  hs1 : 1 < s
  hu1 : 0 < u1 a b h c e k s t
  hu2 : u2 a b h c e k s t ≤ 0
  hX2 : X2 c e k s t < s
  hY2 : t ≤ Y2 c e k s t
  hy : 0 ≤ t * c - (s - 1) * e
  hZh : h < k * a - h * c
  hD1 : (a - h) * e < (1 - b) * (1 + c - k)
  hmB : 0 < mB a h c e k s t
  c1 : 0 < (s - 1) * u1 a b h c e k s t * ((a - h) * Y2 c e k s t) + t * u2 a b h c e k s t * mB a h c e k s t
  c2 : 0 ≤ s * (u1 a b h c e k s t * ((a - h) * Y2 c e k s t) - u2 a b h c e k s t * mB a h c e k s t) -
    (s + t - 1) * u1 a b h c e k s t * mB a h c e k s t
  g1 : 0 ≤ -u2 a b h c e k s t * (t * c - (s - 1) * e) * h * (1 + c - k) * s - (k - 1) * u1 a b h c e k s t * W a h c e k s t
  g2 : 0 < X2 c e k s t * u1 a b h c e k s t * W a h c e k s t + u2 a b h c e k s t * (t * c - (s - 1) * e) * s * mB a h c e k s t
  g3 : 0 ≤ -u2 a b h c e k s t * (t * c - (s - 1) * e) * (s * ((a - h) * Y2 c e k s t) - (s - 1) * mB a h c e k s t) -
    (X2 c e k s t * u2 a b h c e k s t + Y2 c e k s t * u1 a b h c e k s t) * W a h c e k s t +
    -u2 a b h c e k s t * (s - 1) * Y2 c e k s t * (h * c - a * (k - 1)) * (X2 c e k s t - s)

section geom
variable {x : Fin 7 → ℝ³}

/-- **`0 ≤ ⟪x1 - x5, m⟫`**, `m = F1 x F6`: the row 1, 5 of the rim 1435 at the line of 015 and 234. -/
theorem row15 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hJ : a * (k - 1) < h * c) (hL : h < a)
    (hZh : h < k * a - h * c) (hD1 : (a - h) * e < (1 - b) * (1 + c - k)) (hmB : 0 < mB a h c e k s t) :
    0 ≤ ⟪x 1 - x 5, Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))⟫ := by
  have hg0 : 0 < 1 + c - k := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith
    linarith [lt_of_mul_lt_mul_left this H.ha.le]
  have hLp := sub_pos.2 hL
  have g0 := mul_pos (add_pos (mul_pos hg0 H.hb) (mul_pos H.he hLp)) H.x0F4
  have g2 := mul_pos H.x4F2 (sub_pos.2 hJ)
  have g3 := mul_pos H.ha (sub_pos.2 hD1)
  have g4 := mul_pos H.he (sub_pos.2 hZh)
  have g5 := mul_pos H.hh hg0
  have g7 := mul_pos hLp H.x2F7
  unfold mB at hmB
  obtain ⟨y, hy⟩ : ∃ y, e < (1 + c - k) * y := ⟨(e + 1) / (1 + c - k), by rw [mul_div_cancel₀ _ hg0.ne']; linarith⟩
  have r := row_gen N hN ha2 hb0 L 2 (v := ![a * (1 + c - k), e * (a - h), -(h * (1 + c - k))]) (d := ![1, y, 0]) (fun i => ?_) 1
  · exact r
  · rw [sg_eq]
    fin_cases i
    · left; simp [sg1435, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [sg1435, ffp]; ring
      · simp [sg1435, ffp]; exact H.hh
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [sg1435, ffp]; ring
      · simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith
    · left; simp [sg1435, ffp]; linarith

theorem w4_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (R : RegionW4 a b h c e k s t) : False := by
  obtain ⟨hJ, hL, hq, hs1, hu1, hu2, hX2, hY2, hy, hZh, hD1, hmB, c1, c2, g1, g2, g3⟩ := R
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos H.hb H.hc)
  have hhk := hk_of H h1 hq
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hZ := H.x0F4
  have hr := row15 N hN ha2 hb0 L H hJ hL hZh hD1 hmB
  have hC := row12_C N hN ha2 hb0 L H ht1 h1 hg hq (by unfold u1 at hu1; exact hu1.le)
  have e8 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 8 = u1 a b h c e k s t := by
    unfold u1; simp [ffp]; ring
  have e7 : ffp a b h c e k s t (k * a - h * c) (-(k * b + h * e)) 0 7 = u2 a b h c e k s t := by
    unfold u2; simp [ffp]; ring
  have z1 := z64 N hOB L H (by rw [e8]; exact hu1) (by rw [e7]; exact hu2)
  have z2 := z12 N hOB L H hC (by unfold X2 at hX2; linarith) (by unfold Y2 at hY2; linarith) (by rw [e8]; exact hu1) (by rw [e7]; exact hu2)
  have hm := modesW N hN L (v := ![k * a - h * c, -(k * b + h * e), 0]) (d := ![0, 0, 1]) (fun i => by
    have p2 := mul_pos (sub_pos.2 hhk) hM
    have p3 := mul_pos hh H.x2F3
    have p3' := mul_pos (sub_pos.2 hhk) ha
    have p4 := mul_pos hk0 hH
    have p6 := mul_pos he hZ
    have p6' := mul_nonneg (by linarith : 0 ≤ 1 + c - k) hH.le
    have p1 := mul_pos hZ hh
    have q1 := hu1
    have q2 := hu2
    unfold u1 at q1
    unfold u2 at q2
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
  have hYv : (s + t - 1) • Y N (k * a - h * c) (-(k * b + h * e)) 0 =
      -(u1 a b h c e k s t • (x 4 - x 6) + u2 a b h c e k s t • (x 5 - x 6)) := by
    have hY := frame_Y N L (k * a - h * c) (-(k * b + h * e)) 0
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    exact hY
  have hYm : (s + t - 1) • Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) = ((s + t - 1) * (h * (1 + c - k))) • (x 3 - x 6) +
      mB a h c e k s t • (x 4 - x 6) + ((a - h) * Y2 c e k s t) • (x 5 - x 6) := by
    have hY := frame_Y N L (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))
    have f8 : ffp a b h c e k s t (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) 8 = -mB a h c e k s t := by
      unfold mB; simp [ffp]; ring
    have f7 : ffp a b h c e k s t (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) 7 = -((a - h) * Y2 c e k s t) := by
      unfold Y2; simp [ffp]; ring
    rw [f8, f7] at hY
    rw [hY]; module
  obtain ⟨Yv, hYvd⟩ : ∃ Yv, Yv = Y N (k * a - h * c) (-(k * b + h * e)) 0 := ⟨_, rfl⟩
  rw [← hYvd] at z1 z2 hm hYv
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v15 : (s + t - 1) • (x 1 - x 5) = s • (x 4 - x 6) + (-(s - 1)) • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 5 = -(x 5 - x 1) by abel]; module
  have v16 : (s + t - 1) • (x 1 - x 6) = s • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 6 = -(x 6 - x 1) by abel, h6]; module
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (X2 c e k s t - s) • (x 4 - x 6) + (Y2 c e k s t - t) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; unfold X2 Y2; module
  have v32 : (s + t - 1) • (x 3 - x 2) = (-((s + t - 1) * (k - 1))) • (x 3 - x 6) + (-X2 c e k s t) • (x 4 - x 6) + (-Y2 c e k s t) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, h2]; unfold X2 Y2; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hs2 := mul_pos hsg hsg
  -- the rows in the frame
  have r15 : 0 ≤ (s + t - 1) * (h * (1 + c - k)) * (s * ⟪x 3 - x 6, x 4 - x 6⟫ - (s - 1) * ⟪x 3 - x 6, x 5 - x 6⟫) +
      s * mB a h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ - (s - 1) * ((a - h) * Y2 c e k s t) * ⟪x 5 - x 6, x 5 - x 6⟫ +
      (s * ((a - h) * Y2 c e k s t) - (s - 1) * mB a h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    have p := mul_nonneg hs2.le hr
    have e : (s + t - 1) * (s + t - 1) * ⟪x 1 - x 5, Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))⟫ =
        ⟪(s + t - 1) • (x 1 - x 5), (s + t - 1) • Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k)))⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e, v15, hYm] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have ra : 0 ≤ (s + t - 1) * k * ⟪x 3 - x 6, x 5 - x 6⟫ + (X2 c e k s t - s) * ⟪x 4 - x 6, x 5 - x 6⟫ + (Y2 c e k s t - t) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    have c12 : 0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ := by rw [← neg_sub (x 1) (x 2), inner_neg_left]; linarith
    have p := mul_nonneg hsg.le c12
    rw [← real_inner_smul_left, v21, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at p
    exact p
  have gY : ∀ z : ℝ³, (s + t - 1) * ⟪z, Yv⟫ = -(u1 a b h c e k s t * ⟪z, x 4 - x 6⟫ + u2 a b h c e k s t * ⟪z, x 5 - x 6⟫) := by
    intro z
    rw [← real_inner_smul_right, hYv, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have g16 : (s + t - 1) * ((s + t - 1) * ⟪x 1 - x 6, Yv⟫) = -(s * u1 a b h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ +
      (s * u2 a b h c e k s t + t * u1 a b h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫ + t * u2 a b h c e k s t * ⟪x 5 - x 6, x 5 - x 6⟫) := by
    rw [← real_inner_smul_left, v16, gY]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)]; ring
  have g32 : (s + t - 1) * ((s + t - 1) * ⟪x 3 - x 2, Yv⟫) = (s + t - 1) * (k - 1) * (u1 a b h c e k s t * ⟪x 3 - x 6, x 4 - x 6⟫ +
      u2 a b h c e k s t * ⟪x 3 - x 6, x 5 - x 6⟫) + X2 c e k s t * u1 a b h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ +
      (X2 c e k s t * u2 a b h c e k s t + Y2 c e k s t * u1 a b h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫ +
      Y2 c e k s t * u2 a b h c e k s t * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    rw [← real_inner_smul_left, v32, gY]
    simp only [inner_add_left, real_inner_smul_left]
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)]; ring
  have hY20 : 0 < Y2 c e k s t := lt_of_lt_of_le ht hY2
  have hW : 0 < W a h c e k s t := by
    unfold W
    exact mul_pos (sub_pos.2 hs1) (add_pos_of_pos_of_nonneg (mul_pos hY20 (sub_pos.2 hZh)) (mul_nonneg (mul_nonneg hh.le (by linarith)) ht.le))
  -- `z2 ≤ z3` and `z6 ≤ z3` is impossible
  have G : ¬ ⟪x 3, Yv⟫ ≤ ⟪x 2, Yv⟫ := by
    intro n1
    have n1' : ⟪x 3 - x 2, Yv⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg hW.le (mul_nonneg hs2.le (neg_nonneg.2 n1'))
    have p2 := mul_nonneg (mul_nonneg (neg_nonneg.2 hu2) hy) r15
    have p3 := mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.2 hu2) (sub_pos.2 hs1).le) (mul_pos hY20 (sub_pos.2 hJ)).le) ra
    have p4 := mul_nonneg (mul_nonneg hsg.le g1) (neg_nonneg.2 hUB)
    have p5 := mul_pos g2 hBB
    have p6 := mul_nonneg g3 (neg_nonneg.2 hBC)
    have key : W a h c e k s t * ((s + t - 1) * (s + t - 1) * -⟪x 3 - x 2, Yv⟫) +
        -u2 a b h c e k s t * (t * c - (s - 1) * e) * ((s + t - 1) * (h * (1 + c - k)) * (s * ⟪x 3 - x 6, x 4 - x 6⟫ - (s - 1) * ⟪x 3 - x 6, x 5 - x 6⟫) +
      s * mB a h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ - (s - 1) * ((a - h) * Y2 c e k s t) * ⟪x 5 - x 6, x 5 - x 6⟫ +
      (s * ((a - h) * Y2 c e k s t) - (s - 1) * mB a h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫) +
        -u2 a b h c e k s t * (s - 1) * (Y2 c e k s t * (h * c - a * (k - 1))) *
          ((s + t - 1) * k * ⟪x 3 - x 6, x 5 - x 6⟫ + (X2 c e k s t - s) * ⟪x 4 - x 6, x 5 - x 6⟫ + (Y2 c e k s t - t) * ⟪x 5 - x 6, x 5 - x 6⟫) +
        (s + t - 1) * (-u2 a b h c e k s t * (t * c - (s - 1) * e) * h * (1 + c - k) * s - (k - 1) * u1 a b h c e k s t * W a h c e k s t) * -⟪x 3 - x 6, x 4 - x 6⟫ +
        (X2 c e k s t * u1 a b h c e k s t * W a h c e k s t + u2 a b h c e k s t * (t * c - (s - 1) * e) * s * mB a h c e k s t) * ⟪x 4 - x 6, x 4 - x 6⟫ +
        (-u2 a b h c e k s t * (t * c - (s - 1) * e) * (s * ((a - h) * Y2 c e k s t) - (s - 1) * mB a h c e k s t) -
          (X2 c e k s t * u2 a b h c e k s t + Y2 c e k s t * u1 a b h c e k s t) * W a h c e k s t +
          -u2 a b h c e k s t * (s - 1) * Y2 c e k s t * (h * c - a * (k - 1)) * (X2 c e k s t - s)) * -⟪x 4 - x 6, x 5 - x 6⟫ = 0 := by
      have e0 : W a h c e k s t * ((s + t - 1) * (s + t - 1) * -⟪x 3 - x 2, Yv⟫) = -(W a h c e k s t * ((s + t - 1) * ((s + t - 1) * ⟪x 3 - x 2, Yv⟫))) := by ring
      rw [e0, g32]
      generalize ⟪x 3 - x 6, x 4 - x 6⟫ = UB
      generalize ⟪x 3 - x 6, x 5 - x 6⟫ = UC
      generalize ⟪x 4 - x 6, x 4 - x 6⟫ = BB
      generalize ⟪x 4 - x 6, x 5 - x 6⟫ = BC
      generalize ⟪x 5 - x 6, x 5 - x 6⟫ = CC
      generalize X2 c e k s t = X
      generalize u1 a b h c e k s t = v1
      generalize u2 a b h c e k s t = v2
      generalize mB a h c e k s t = m
      unfold W Y2
      ring
    linarith
  have hUCZ := mul_nonneg (mul_nonneg hsg.le (mul_nonneg (mul_nonneg hh.le (by linarith : 0 ≤ 1 + c - k)) (mul_pos hsg hZ).le)) (neg_nonneg.2 hUC)
  -- `z6 < z1`
  have G1 : ⟪x 1, Yv⟫ < ⟪x 6, Yv⟫ := by
    by_contra hcon
    push Not at hcon
    have n1 : 0 ≤ ⟪x 1 - x 6, Yv⟫ := by rw [inner_sub_left]; linarith
    have n3 : 0 ≤ ⟪x 3 - x 6, Yv⟫ := by rw [inner_sub_left]; push Not at G; linarith
    have q1 := mul_nonneg hmB.le (mul_nonneg hsg.le (mul_nonneg hsg.le n1))
    have q2 := mul_nonneg hu1.le r15
    have q3 := mul_nonneg (mul_nonneg hsg.le (mul_nonneg (mul_nonneg hh.le (by linarith : 0 ≤ 1 + c - k)) hs.le)) (mul_nonneg hsg.le n3)
    have q4 := mul_pos c1 hCC
    have q5 := mul_nonneg c2 (neg_nonneg.2 hBC)
    rw [g16] at q1
    rw [gY] at q3
    have key : mB a h c e k s t * -(s * u1 a b h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ +
      (s * u2 a b h c e k s t + t * u1 a b h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫ + t * u2 a b h c e k s t * ⟪x 5 - x 6, x 5 - x 6⟫) +
        u1 a b h c e k s t * ((s + t - 1) * (h * (1 + c - k)) * (s * ⟪x 3 - x 6, x 4 - x 6⟫ - (s - 1) * ⟪x 3 - x 6, x 5 - x 6⟫) +
      s * mB a h c e k s t * ⟪x 4 - x 6, x 4 - x 6⟫ - (s - 1) * ((a - h) * Y2 c e k s t) * ⟪x 5 - x 6, x 5 - x 6⟫ +
      (s * ((a - h) * Y2 c e k s t) - (s - 1) * mB a h c e k s t) * ⟪x 4 - x 6, x 5 - x 6⟫) +
        (s + t - 1) * (h * (1 + c - k) * s) * -(u1 a b h c e k s t * ⟪x 3 - x 6, x 4 - x 6⟫ + u2 a b h c e k s t * ⟪x 3 - x 6, x 5 - x 6⟫) +
        ((s - 1) * u1 a b h c e k s t * ((a - h) * Y2 c e k s t) + t * u2 a b h c e k s t * mB a h c e k s t) * ⟪x 5 - x 6, x 5 - x 6⟫ +
        (s * (u1 a b h c e k s t * ((a - h) * Y2 c e k s t) - u2 a b h c e k s t * mB a h c e k s t) -
          (s + t - 1) * u1 a b h c e k s t * mB a h c e k s t) * -⟪x 4 - x 6, x 5 - x 6⟫ +
        (s + t - 1) * (h * (1 + c - k) * ((s + t - 1) * (k * a - h * c))) * -⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by
      generalize ⟪x 3 - x 6, x 4 - x 6⟫ = UB
      generalize ⟪x 3 - x 6, x 5 - x 6⟫ = UC
      generalize ⟪x 4 - x 6, x 4 - x 6⟫ = BB
      generalize ⟪x 4 - x 6, x 5 - x 6⟫ = BC
      generalize ⟪x 5 - x 6, x 5 - x 6⟫ = CC
      generalize Y2 c e k s t = Y
      generalize mB a h c e k s t = m
      unfold u1 u2
      ring
    linarith
  rcases hm with hm | hm | hm | hm
  · linarith
  · linarith
  · linarith [hm.1]
  · exact G hm.1

/-- `RegionW4` in the letters of the normal form. -/
def RegionW4N (N : NF29 x) : Prop := RegionW4 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW4_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW4N N) : False :=
  w4_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) R

end geom

/-- The open statement `RimV.StageGOpen29Q6` with one more hypothesis, the negation of `RegionW4N`. -/
def StageGOpen29Q7 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RegionW1N N → ¬ RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RegionW4N N → False

theorem stageGOpen29Q6_of_Q7 (hQ : StageGOpen29Q7) : RimV.StageGOpen29Q6 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3
    (fun R => regionW4_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimX
