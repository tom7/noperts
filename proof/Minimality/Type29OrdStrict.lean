module

public import Minimality.Type29TieD1

/-!
# Type 29: strict order wall `(1 - t) K < s κ` (`HT478a`, `A181.txt`)

Proves the three pieces of `A181.txt` with zero exceptions (including `m1 = 0` and `s = 1`):
* `ordTie_off_m1_false`: at the tie `s * κ = (1 - t) * K` with `m1 ≠ 0`, `exchange2`'s case B
  collapses to weak case A via `K * (z5 - z6) = s * (k - h) * (z0 - z5) + s * h * (z0 - z2)`,
  and `PRows.caseA_neg` closes both branches.
* `m1_eq_zero_caseA_false`: when `m1 = 0` and `κ < K`, case A is impossible via the rim
  `0143` at `V + ε • D` (`V = x 0 - x 5 = Y N a (1 - b) (-h)`, `D = x 4 - x 5 = Y N (-1) 1 0`).
* `ordTie_false`: combines the two to refute `s * κ = (1 - t) * K` unconditionally (no `m1 ≠ 0`).
* `m1_eq_zero_ordLe_false`: refutes `m1 = 0 ∧ s * κ ≤ (1 - t) * K` (using `caseB_K` on the strict
  subcase via `g * ((s - 1) * κ + t * K) = (s - 1) * h * (g + e) + K * (t * g - (s - 1) * e) > 0`).
* `ordStrict_of`: turns weak `(1 - t) * K ≤ s * κ` into strict `(1 - t) * K < s * κ`.

No `sorry`, no `native_decide`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.OrdStrict
open Minimality.H29.Edge34 Minimality.H29.Exchange Minimality.H29.PRows

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Exact `A181.txt` (3) identity: `g * (K - κ) = (g + e) * (K - h) + k * m1`. -/
private lemma kappa_gap_id (a b h c e k : ℝ) :
    (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) =
      (1 + c - k + e) * ((k * a - h * c) - h) + k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
  ring

/-- At the order tie `s * κ = (1 - t) * K`, `s * (K - κ) = (s + t - 1) * K`. -/
private lemma tie_K_sub_kap {K kap s t : ℝ} (htie : s * kap = (1 - t) * K) :
    s * (K - kap) = (s + t - 1) * K := by
  linarith only [htie]

/-- **A181.txt (1)**: at the order tie `s * κ = (1 - t) * K`, `s • Y N K (-κ) 0 = K • (x 5 - x 6)`,
    and therefore `K * (z5 - z6) = s * (k - h) * (z0 - z5) + s * h * (z0 - z2)`. -/
private lemma tie_depth_id (N : NF29 x) (L : Lt N a b h c e k s t)
    (htie : s * (k * b + h * e - k + h) = (1 - t) * (k * a - h * c)) :
    (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ =
      s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + s * h * ⟪x 0 - x 2, x 3 - x 4⟫ := by
  set K : ℝ := k * a - h * c with hK_def
  set P : ℝ³ := x 3 - x 4
  set kap : ℝ := k * b + h * e - k + h with hkap_def
  have hW_vec : Y N K (-kap) 0 = (k - h) • (x 0 - x 5) + h • (x 0 - x 2) := by
    have hx0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
      rw [show -a = N.a0 by linarith [L.ha], L.hb, L.hh]; nf29_vec N
    have hx2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by
      rw [show -c = N.a2 by linarith [L.hc], show -e = N.b2 by linarith [L.he], L.hk]; nf29_vec N
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel,
        show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, hx0, hx2]
    simp only [Y, hK_def, hkap_def]; module
  have hsW : s • Y N K (-kap) 0 = K • (x 5 - x 6) := by
    have hx6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, hx6]
    simp only [Y, zero_smul, add_zero]
    have h1 : s * kap = (1 - t) * K := htie
    calc s • -(K • (x 4 - x 1) + (-kap) • (x 5 - x 1))
        = (-(s * K)) • (x 4 - x 1) + (s * kap) • (x 5 - x 1) := by module
      _ = (-(K * s)) • (x 4 - x 1) + (K * (1 - t)) • (x 5 - x 1) := by rw [h1]; ring_nf
      _ = K • ((x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))) := by module
  have hdot : ⟪s • Y N K (-kap) 0, P⟫ = ⟪K • (x 5 - x 6), P⟫ := congr_arg (⟪·, P⟫) hsW
  rw [hW_vec, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left] at hdot
  simp only [conj_trivial] at hdot
  linarith only [hdot]

/-- **HT478a (1) (`A181.txt` §1)**: at the order tie `s * κ = (1 - t) * K` with `m1 ≠ 0`,
    `exchange2`'s case B implies weak case A via `tie_depth_id`, so `PRows.caseA_neg` closes both. -/
theorem ordTie_off_m1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hs1 : 1 ≤ s) (hq : a * (1 - k) - c * (1 - h) < 0) (h1 : h ≤ 1)
    (hm1_ne : (1 - b) * (1 + c - k) ≠ (a - h) * e)
    (htie : s * (k * b + h * e - k + h) = (1 - t) * (k * a - h * c)) :
    False := by
  have hk_lt : h < k := hk_of H h1 hq
  have hK : 0 < k * a - h * c := H.x0F4
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hF4 : k * b + h * e - k + h < k * a - h * c := by
    have := tie_K_sub_kap htie
    have hpos : 0 < s * ((k * a - h * c) - (k * b + h * e - k + h)) := by rw [this]; exact mul_pos hS hK
    linarith only [pos_of_mul_pos_right hpos H.hs.le]
  have hg : 0 < 1 + c - k := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith only [hJ, p]
    linarith only [lt_of_mul_lt_mul_left this H.ha.le]
  have hZh : (1 - b) * (1 + c - k) < (a - h) * e → h < k * a - h * c := by
    intro hm1_lt
    have hid := kappa_gap_id a b h c e k
    have hlhs : 0 < (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) :=
      mul_pos hg (sub_pos.2 hF4)
    have hterm : k * ((1 - b) * (1 + c - k) - (a - h) * e) < 0 :=
      mul_neg_of_pos_of_neg H.hk (sub_neg.2 hm1_lt)
    have hge : 0 < (1 + c - k + e) * ((k * a - h * c) - h) := by linarith only [hid, hlhs, hterm]
    linarith only [pos_of_mul_pos_right hge (add_pos hg H.he).le]
  have hA : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
    have hc := exchange2 N hN hOB (by rw [show N.a0 = -a by linarith [L.ha], ← L.hh]; linarith [hL])
      (by rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, show N.a2 = -c by linarith [L.hc],
              show N.b2 = -e by linarith [L.he], ← L.hk]; linarith [hM])
    rcases hc with hA | ⟨hC, h20, h50⟩
    · exact hA
    · have hid := tie_depth_id N L htie
      have h05 : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
        rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left]; linarith only [h50]
      have h02 : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith only [h20]
      have h_lhs : (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le hC
      have h_t1 : 0 ≤ s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.2 hk_lt.le)) h05
      have h_t2 : 0 ≤ s * h * ⟪x 0 - x 2, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le H.hh.le) h02
      have zC : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
        (mul_eq_zero.mp (le_antisymm h_lhs (by linarith only [hid, h_t1, h_t2]))).resolve_left hK.ne'
      have z05 : ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by
        have : s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
        exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs (sub_pos.2 hk_lt)).ne'
      have z02 : ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by
        have : s * h * ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
        exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs H.hh).ne'
      exact ⟨zC.ge, z05.le, z02.le⟩
  exact caseA_neg N hN hOB ha2 hb0 L H hJ hL hk_lt.le hs1 hq h1 hm1_ne hZh hF4 hA.1 hA.2.1 hA.2.2

/-- **HT478a (2) (`A181.txt` §2)**: when `m1 = 0` and `κ < K`, case A of `exchange2` is impossible
    via the open 0143 cone around `V = x 0 - x 5 = Y N a (1 - b) (-h)` tilted by
    `D = x 4 - x 5 = Y N (-1) 1 0`. -/
theorem m1_eq_zero_caseA_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a)
    (hm1 : (1 - b) * (1 + c - k) = (a - h) * e)
    (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) :
    False := by
  set g : ℝ := 1 + c - k with hg_def
  set K : ℝ := k * a - h * c with hK_def
  set P : ℝ³ := x 3 - x 4 with hP_def
  set B : ℝ³ := x 4 - x 6 with hB_def
  set C : ℝ³ := x 5 - x 6 with hC_def
  set U : ℝ³ := x 3 - x 6 with hU_def
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hg : 0 < g := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith only [hJ, p]
    dsimp only [g]; linarith only [lt_of_mul_lt_mul_left this H.ha.le]
  have hK_gt_h : h < K := by
    have hid := kappa_gap_id a b h c e k
    have hlhs : 0 < g * (K - (k * b + h * e - k + h)) := mul_pos hg (sub_pos.2 hF4)
    have hge : 0 < (g + e) * (K - h) := by
      have hm0 : (1 - b) * (1 + c - k) - (a - h) * e = 0 := sub_eq_zero.2 hm1
      rw [hm0, mul_zero, add_zero] at hid
      dsimp only [g, K] at hlhs ⊢
      linarith only [hid, hlhs]
    linarith only [pos_of_mul_pos_right hge (add_pos hg H.he).le]
  -- P • D < 0 where D = x 4 - x 5 = B - C = Y N (-1) 1 0
  have hPD_neg : ⟪P, Y N (-1) 1 0⟫ < 0 := by
    have hBB : 0 < ⟪B, B⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have hPB : ⟪P, B⟫ < 0 := by
      have : ⟪P, B⟫ = ⟪U, B⟫ - ⟪B, B⟫ := by
        rw [hP_def, show x 3 - x 4 = U - B by dsimp only [U, B]; abel, inner_sub_left]
      linarith only [this, hOB.1, hBB]
    have hPC : 0 ≤ ⟪P, C⟫ := by rw [real_inner_comm]; exact hC
    have hD_eq : Y N (-1) 1 0 = B - C := by
      simp only [Y, hB_def, hC_def]; module
    rw [hD_eq, inner_sub_right]
    linarith only [hPB, hPC]
  -- P • V ≤ 0 where V = x 0 - x 5 = Y N a (1 - b) (-h)
  have hPV_le : ⟪P, Y N a (1 - b) (-h)⟫ ≤ 0 := by
    have d1 := diff_Y N L 0 5
    simp [rimCpt] at d1
    have hV : Y N a (1 - b) (-h) = -Y N (-a) (b - 1) h := by unfold Y; module
    rw [hV, inner_neg_right, real_inner_comm]
    have r1 : 0 ≤ ⟪P, Y N (-a) (b - 1) h⟫ := by
      rw [← neg_sub (x 0) (x 5)] at d1
      rw [d1, inner_neg_right, real_inner_comm]; linarith only [h05]
    rw [real_inner_comm]; linarith only [r1]
  -- Facet values at V = (a, 1 - b, -h) (using m1 : (1 - b) * g = (a - h) * e)
  have fV0 : ffp a b h c e k s t a (1 - b) (-h) 0 = K := by
    simp [ffp, K]; ring
  have fV1 : ffp a b h c e k s t a (1 - b) (-h) 1 = 0 := by
    simp [ffp]; ring
  have fV2 : ffp a b h c e k s t a (1 - b) (-h) 2 = a * e + b * c + (a * (1 - k) - c * (1 - h)) := by
    simp [ffp]; ring
  have fV3 : ffp a b h c e k s t a (1 - b) (-h) 3 = 0 := by
    simp [ffp]; ring
  have fV4 : g * ffp a b h c e k s t a (1 - b) (-h) 4 = e * (K - h) := by
    have h4 : ffp a b h c e k s t a (1 - b) (-h) 4 = (1 - b) * k - h * e := by simp [ffp]
    rw [h4]
    calc g * ((1 - b) * k - h * e) = k * ((1 - b) * g) - h * e * g := by ring
      _ = k * ((a - h) * e) - h * e * g := by rw [hm1]
      _ = e * (K - h) := by dsimp only [g, K]; ring
  have fV5 : ffp a b h c e k s t a (1 - b) (-h) 5 = -h := by simp [ffp]
  have fV6 : ffp a b h c e k s t a (1 - b) (-h) 6 = 0 := by
    simp [ffp]
    have : -((a + -h) * e) + (1 - b) * (1 + c - k) = (1 - b) * (1 + c - k) - (a - h) * e := by ring
    have h0 : (1 - b) * (1 + c - k) - (a - h) * e = 0 := sub_eq_zero.2 hm1
    linarith only [this, h0]
  have fV7 : g * ffp a b h c e k s t a (1 - b) (-h) 7 = -(a - h) * (t * g - (s - 1) * e) := by
    have h7 : ffp a b h c e k s t a (1 - b) (-h) 7 = (1 - b) * (s - 1) - (a - h) * t := by
      show (1 - b) * (s - 1) - (a + -h) * t = (1 - b) * (s - 1) - (a - h) * t; ring
    rw [h7]
    calc g * ((1 - b) * (s - 1) - (a - h) * t) = (s - 1) * ((1 - b) * g) - (a - h) * t * g := by ring
      _ = (s - 1) * ((a - h) * e) - (a - h) * t * g := by rw [hm1]
      _ = -(a - h) * (t * g - (s - 1) * e) := by ring
  have fV8 : ffp a b h c e k s t a (1 - b) (-h) 8 = -((1 - t) * a + s * (1 - b - h)) := by
    simp [ffp]; ring
  -- Strict positivity of the 6 nonzero facet margins at V
  have p0 : 0 < sg34 0 * ffp a b h c e k s t a (1 - b) (-h) 0 := by
    rw [fV0]; simp [sg34]; exact H.x0F4
  have p2 : 0 < sg34 2 * ffp a b h c e k s t a (1 - b) (-h) 2 := by
    rw [fV2]; simp [sg34]; exact H.x5F2
  have p4 : 0 < sg34 4 * ffp a b h c e k s t a (1 - b) (-h) 4 := by
    simp [sg34]; exact pos_of_mul_pos_right (by rw [fV4]; exact mul_pos H.he (sub_pos.2 hK_gt_h)) hg.le
  have p5 : 0 < sg34 5 * ffp a b h c e k s t a (1 - b) (-h) 5 := by
    rw [fV5]; simp [sg34]; exact H.hh
  have p7 : 0 < sg34 7 * ffp a b h c e k s t a (1 - b) (-h) 7 := by
    simp [sg34]
    have : 0 < g * (-ffp a b h c e k s t a (1 - b) (-h) 7) := by
      have : g * (-ffp a b h c e k s t a (1 - b) (-h) 7) = (a - h) * (t * g - (s - 1) * e) := by
        linarith only [fV7]
      rw [this]; exact mul_pos (sub_pos.2 hL) H.x2F7
    linarith only [pos_of_mul_pos_right this hg.le]
  have p8 : 0 < sg34 8 * ffp a b h c e k s t a (1 - b) (-h) 8 := by
    rw [fV8]; simp [sg34]; linarith only [H.x0F8]
  -- Strict signs of the tilt D = (-1, 1, 0) at the 3 zero facets {1, 3, 6}
  have d1 : 0 < sg34 1 * ffp a b h c e k s t (-1) 1 0 1 := by simp [sg34, ffp]; exact H.hh
  have d3 : 0 < sg34 3 * ffp a b h c e k s t (-1) 1 0 3 := by
    simp [sg34, ffp]
    have h0 : 0 < 1 + a - b - h := by
      have := N.t345_0
      rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh] at this
      linarith only [this]
    linarith only [h0]
  have d6 : 0 < sg34 6 * ffp a b h c e k s t (-1) 1 0 6 := by
    simp [sg34, ffp]; linarith only [hg, H.he]
  -- Pick ε > 0 small enough that V + ε • D is strictly in the open 0143 cone
  let M_d : ℝ := max (|ffp a b h c e k s t (-1) 1 0 0|)
    (max (|ffp a b h c e k s t (-1) 1 0 2|)
    (max (|ffp a b h c e k s t (-1) 1 0 4|)
    (max (|ffp a b h c e k s t (-1) 1 0 5|)
    (max (|ffp a b h c e k s t (-1) 1 0 7|)
         (|ffp a b h c e k s t (-1) 1 0 8|))))) + 1
  have hMd : 0 < M_d := by positivity
  let m_p : ℝ := min (sg34 0 * ffp a b h c e k s t a (1 - b) (-h) 0)
    (min (sg34 2 * ffp a b h c e k s t a (1 - b) (-h) 2)
    (min (sg34 4 * ffp a b h c e k s t a (1 - b) (-h) 4)
    (min (sg34 5 * ffp a b h c e k s t a (1 - b) (-h) 5)
    (min (sg34 7 * ffp a b h c e k s t a (1 - b) (-h) 7)
         (sg34 8 * ffp a b h c e k s t a (1 - b) (-h) 8)))))
  have hmp : 0 < m_p := by simp only [m_p, lt_min_iff]; exact ⟨p0, p2, p4, p5, p7, p8⟩
  set ε : ℝ := m_p / (2 * M_d) with hε_def
  have hε : 0 < ε := div_pos hmp (by positivity)
  have hlin : ∀ i : Fin 9, ffp a b h c e k s t (a - ε) (1 - b + ε) (-h) i =
      ffp a b h c e k s t a (1 - b) (-h) i + ε * ffp a b h c e k s t (-1) 1 0 i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  have h_row : 0 ≤ ⟪P, Y N (a - ε) (1 - b + ε) (-h)⟫ := by
    refine row34_gen N hN ha2 hb0 L (v := ![a - ε, 1 - b + ε, -h]) (d := ![0, 0, 0]) ?_
    intro i
    left
    have hεM : ε * M_d < m_p := by
      rw [hε_def, div_mul_eq_mul_div, mul_div_assoc]
      have : M_d / (2 * M_d) = 1 / 2 := by field_simp [hMd.ne']
      rw [this]; linarith only [hmp]
    have hstep : ∀ i : Fin 9, m_p ≤ sg34 i * ffp a b h c e k s t a (1 - b) (-h) i →
        |ffp a b h c e k s t (-1) 1 0 i| ≤ M_d →
        |sg34 i| = 1 →
        0 < sg34 i * ffp a b h c e k s t (a - ε) (1 - b + ε) (-h) i := by
      intro i hge habs hsgn
      rw [hlin i, mul_add]
      have hsub : |sg34 i * (ε * ffp a b h c e k s t (-1) 1 0 i)| ≤ ε * M_d := by
        rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left habs hε.le
      linarith only [hge, (abs_le.mp hsub).1, hεM]
    have h0' : ffp a b h c e k s t (![a - ε, 1 - b + ε, -h] 0) (![a - ε, 1 - b + ε, -h] 1) (![a - ε, 1 - b + ε, -h] 2) i =
        ffp a b h c e k s t a (1 - b) (-h) i + ε * ffp a b h c e k s t (-1) 1 0 i := by
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hlin i
    fin_cases i
    · exact hstep 0 (by simp only [m_p, min_le_iff]; left; exact le_rfl)
        (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
    · rw [h0']; change 0 < sg34 1 * (ffp a b h c e k s t a (1 - b) (-h) 1 + ε * ffp a b h c e k s t (-1) 1 0 1)
      rw [fV1, zero_add]; nlinarith only [hε, d1]
    · exact hstep 2 (by simp only [m_p, min_le_iff]; right; left; exact le_rfl)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
    · rw [h0']; change 0 < sg34 3 * (ffp a b h c e k s t a (1 - b) (-h) 3 + ε * ffp a b h c e k s t (-1) 1 0 3)
      rw [fV3, zero_add]; nlinarith only [hε, d3]
    · exact hstep 4 (by simp only [m_p, min_le_iff]; right; right; left; exact le_rfl)
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
    · exact hstep 5 (by simp only [m_p, min_le_iff]; right; right; right; left; exact le_rfl)
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
    · rw [h0']; change 0 < sg34 6 * (ffp a b h c e k s t a (1 - b) (-h) 6 + ε * ffp a b h c e k s t (-1) 1 0 6)
      rw [fV6, zero_add]; nlinarith only [hε, d6]
    · exact hstep 7 (by simp only [m_p, min_le_iff]; right; right; right; right; left; exact le_rfl)
        (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
    · exact hstep 8 (by simp only [m_p, min_le_iff]; right; right; right; right; right; exact le_rfl)
        (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) (le_add_of_nonneg_right zero_le_one)) (by simp [sg34])
  have hY_lin : Y N (a - ε) (1 - b + ε) (-h) = Y N a (1 - b) (-h) + ε • Y N (-1) 1 0 := by
    simp only [Y]; module
  rw [hY_lin, inner_add_right, real_inner_smul_right] at h_row
  have hεPD : ε * ⟪P, Y N (-1) 1 0⟫ < 0 := mul_neg_of_pos_of_neg hε hPD_neg
  linarith only [h_row, hPV_le, hεPD]

/-- **HT478a (2b) (`A181.txt` §2)**: when `m1 = 0`, the weak order inequality `s * κ ≤ (1 - t) * K`
    is impossible (both the tie and the strict inequality are ruled out). -/
theorem m1_eq_zero_ordLe_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hs1 : 1 ≤ s) (hq : a * (1 - k) - c * (1 - h) < 0) (h1 : h ≤ 1)
    (hm1 : (1 - b) * (1 + c - k) = (a - h) * e)
    (hord : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c)) :
    False := by
  have hk_lt : h < k := hk_of H h1 hq
  have hK : 0 < k * a - h * c := H.x0F4
  have hS : 0 < s + t - 1 := by linarith [H.hst]
  have hF4 : k * b + h * e - k + h < k * a - h * c := by
    have hpos : 0 < s * ((k * a - h * c) - (k * b + h * e - k + h)) := by
      have : (s + t - 1) * (k * a - h * c) ≤ s * ((k * a - h * c) - (k * b + h * e - k + h)) := by
        linarith only [hord]
      exact lt_of_lt_of_le (mul_pos hS hK) this
    linarith only [pos_of_mul_pos_right hpos H.hs.le]
  have hg : 0 < 1 + c - k := by
    have p := mul_pos H.hc (sub_pos.2 hL)
    have : a * (k - 1) < a * c := by linarith only [hJ, p]
    linarith only [lt_of_mul_lt_mul_left this H.ha.le]
  have hc := exchange2 N hN hOB (by rw [show N.a0 = -a by linarith [L.ha], ← L.hh]; linarith [hL])
    (by rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, show N.a2 = -c by linarith [L.hc],
            show N.b2 = -e by linarith [L.he], ← L.hk]; linarith [hM])
  rcases hc with ⟨hC, h05, _⟩ | ⟨hC, h20, h50⟩
  · exact m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hL hm1 hF4 hC h05
  · rcases hord.lt_or_eq with hlt | htie
    · have h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c) := by
        have hgkap : (1 + c - k) * (k * b + h * e - k + h) =
            h * (1 + c - k + e) - e * (k * a - h * c) := by
          have hid := kappa_gap_id a b h c e k
          have hm0 : (1 - b) * (1 + c - k) - (a - h) * e = 0 := sub_eq_zero.2 hm1
          rw [hm0, mul_zero, add_zero] at hid
          linarith only [hid]
        have hid : (1 + c - k) * ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) =
            (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) := by
          calc (1 + c - k) * ((s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c))
              = (s - 1) * ((1 + c - k) * (k * b + h * e - k + h)) + t * (1 + c - k) * (k * a - h * c) := by ring
            _ = (s - 1) * (h * (1 + c - k + e) - e * (k * a - h * c)) + t * (1 + c - k) * (k * a - h * c) := by rw [hgkap]
            _ = (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) := by ring
        have hpos : 0 < (s - 1) * h * (1 + c - k + e) + (k * a - h * c) * (t * (1 + c - k) - (s - 1) * e) :=
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (sub_nonneg.2 hs1) H.hh.le) (add_pos hg H.he).le)
            (mul_pos hK H.x2F7)
        exact (pos_of_mul_pos_right (by rw [hid]; exact hpos) hg.le).le
      exact caseB_K N hOB L H hk_lt.le hlt h7 hC h20 h50
    · have hid := tie_depth_id N L htie
      have h05 : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
        rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left]; linarith only [h50]
      have h02 : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith only [h20]
      have h_lhs : (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hK.le hC
      have h_t1 : 0 ≤ s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.2 hk_lt.le)) h05
      have h_t2 : 0 ≤ s * h * ⟪x 0 - x 2, x 3 - x 4⟫ :=
        mul_nonneg (mul_nonneg H.hs.le H.hh.le) h02
      have zC : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
        (mul_eq_zero.mp (le_antisymm h_lhs (by linarith only [hid, h_t1, h_t2]))).resolve_left hK.ne'
      have z05 : ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by
        have : s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
        exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs (sub_pos.2 hk_lt)).ne'
      exact m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hL hm1 hF4 zC.ge z05.le

/-- **HT478a (`A181.txt`)**: the order tie `s * κ = (1 - t) * K` is impossible on the main side,
    with NO exception for `m1 = 0` or `s = 1`. -/
theorem ordTie_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hs1 : 1 ≤ s) (hq : a * (1 - k) - c * (1 - h) < 0) (h1 : h ≤ 1)
    (htie : s * (k * b + h * e - k + h) = (1 - t) * (k * a - h * c)) :
    False := by
  by_cases hm1 : (1 - b) * (1 + c - k) = (a - h) * e
  · exact m1_eq_zero_ordLe_false N hN hOB ha2 hb0 L H hJ hL hM hs1 hq h1 hm1 htie.le
  · exact ordTie_off_m1_false N hN hOB ha2 hb0 L H hJ hL hM hs1 hq h1 hm1 htie

/-- **HT478a (`A181.txt`)**: strict order wall `(1 - t) * K < s * κ` from weak `≤`. -/
theorem ordStrict_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hJ : a * (k - 1) < h * c) (hL : h < a) (hM : b * k + h * e < a * e + b * c)
    (hs1 : 1 ≤ s) (hq : a * (1 - k) - c * (1 - h) < 0) (h1 : h ≤ 1)
    (hord_le : (1 - t) * (k * a - h * c) ≤ s * (k * b + h * e - k + h)) :
    (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) :=
  lt_of_le_of_ne hord_le (fun heq => ordTie_false N hN hOB ha2 hb0 L H hJ hL hM hs1 hq h1 heq.symm)

end geom

section wall
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarEC Minimality.H29.SlideReduce Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1
variable {x : Fin 7 → ℝ³}

/-- **Strict order wall** (Astra A181; Lean by Hydrogen, HT478a): `(1 - t) K < s κ` on the main side, with no exception at
`m = 1`; this closes the order tie. -/
def WallOrdSN (N : NF29 x) : Prop :=
  1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0))

theorem wallOrdS_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hO : WallOrdN N)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) : WallOrdSN N := by
  intro hs hq hJ
  have H := cvx_of N hD.ha2 hD.hb0
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hha := hA.ha (by linarith) hhk
  have hHM := hMH hs (by linarith) hhk
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hM' : N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by linarith [hHM, mul_comm N.b0 N.h2]
  by_contra hc
  push Not at hc
  by_cases hm : (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2
  · exact m1_eq_zero_ordLe_false N hN hD.hOB hD.ha2 hD.hb0 L H hJ hha hM' hs hq h1 hm (by linarith)
  · have o := hO hs hq hJ hm
    exact ordTie_false N hN hD.hOB hD.ha2 hD.hb0 L H hJ hha hM' hs hq h1 (by linarith)

/-- The open statement `TieD1.StageGOpen29Q50` with one more hypothesis, the wall `WallOrdSN`. -/
def StageGOpen29Q51 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → TieS1c.WallQ1N N → WallM.WallMN N → WallH4.WallH4N N → WallU.WallUN N → WallFar.WallFarN N → WallCK.WallCKN N → WallHKN x N → Coverage2.WallK2N N → PlanarEC.WallECN N → SlideReduce.WallSPN N → PlanarS.WallSZN N → WallE01.WallE01N N → TieD1.WallD1N N → WallOrdSN N → False

theorem stageGOpen29Q50_of_Q51 (hQ : StageGOpen29Q51) : TieD1.StageGOpen29Q50 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr hQ1 hWMm hWH4 hWU hWF hWC hWHK hWK2 hWEC hWSP hWSZ hWE01 hWD1
    (wallOrdS_of N hI hD hOr hWM hWA)

end wall

end Minimality.H29.OrdStrict
