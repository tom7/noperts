module

public import Minimality.PEFree
public import Minimality.A592
public import Minimality.A5Dom
public import Minimality.LC126Red

@[expose] public section

/-!
# pinchV: the `V < 0`, `c > r` side of the Cell-1 `#8` pinch via the parallel-edge certificate

Frame at `x 1` (`E0 = x 0 - x 1`, `E1 = x 2 - x 1`, `E2 = x 6 - x 1`), `x3 = (p,q,r)`, `x4 = (a,b,c)`,
`x5 = (d,e,f)`, `n = omega5`, `V = (1-d) c - (1-a) f`, `U = (p-a)/(c-r)`.  The parallel-edge view
`w(v) = -U E0 + v E1 + E2` is taken just below the `025` endpoint `v0 = n + U` of its interval:
at `v0` it is `(n+U) uB(U/(n+U))`, the A5 `025`-circle view, where every facet except `025` has the
`patB` sign strictly (`SF.facets_base`, `A5Dom.f235_pos`, `A5Dom.f346_pos`), and `025` turns back for
`v < v0` (`⟪N 2, w v⟫ = (n+U-v) f₂(x1)`).  `x 0` is hidden in the projected triangle `2,5,1` for
`e/f < v < v0` (metric-free determinant identities).  The depth rows are the one metric input
(`PEDepth025`, a named Prop at `v0`).  Exact test: w727/pinchV (10,003 strict-#8 HT orientations with
`V < 0`, `c > r`: `PEDepth025`, `hdet`, `h346` all hold).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace Minimality.PinchV

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF
  Minimality.H24K.SAT

/-! ### Pure pieces -/

/-- Eventual positivity just below `v0` of a continuous function positive at `v0`. -/
theorem evb_pos {g : ℝ → ℝ} (hg : Continuous g) {v0 : ℝ} (h : 0 < g v0) :
    ∀ᶠ v in 𝓝[<] v0, 0 < g v :=
  ((hg.tendsto v0).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds

/-- Hidden-triangle determinants (triangle `y2, y5, o` in either orientation), coordinates in a frame. -/
theorem tri_hid {o y0 y2 y5 E0 E1 E2 : ℝ³} {d e f U v : ℝ} (hΔ : Split.det3 E0 E1 E2 ≠ 0)
    (e0 : y0 = o + E0) (e2 : y2 = o + E1) (e5 : y5 = o + (d • E0 + e • E1 + f • E2))
    (h1 : 0 < d + f * U) (h2 : f * (v - U) < d + e - 1) (h3 : e < f * v) :
    (0 < Split.det3 (y5 - y2) (o - y2) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (y5 - y2) (y0 - y2) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (o - y5) (y0 - y5) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (y2 - o) (y0 - o) ((-U) • E0 + v • E1 + E2)) ∨
    (0 < Split.det3 (y2 - y5) (o - y5) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (y2 - y5) (y0 - y5) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (o - y2) (y0 - y2) ((-U) • E0 + v • E1 + E2) ∧
      0 < Split.det3 (y5 - o) (y0 - o) ((-U) • E0 + v • E1 + E2)) := by
  subst e0 e2 e5
  have k1 : Split.det3 (o + (d • E0 + e • E1 + f • E2) - (o + E1)) (o - (o + E1)) ((-U) • E0 + v • E1 + E2) =
      -(d + f * U) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k2 : Split.det3 (o + (d • E0 + e • E1 + f • E2) - (o + E1)) (o + E0 - (o + E1)) ((-U) • E0 + v • E1 + E2) =
      (f * (v - U) - (d + e - 1)) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k3 : Split.det3 (o - (o + (d • E0 + e • E1 + f • E2))) (o + E0 - (o + (d • E0 + e • E1 + f • E2)))
      ((-U) • E0 + v • E1 + E2) = (e - f * v) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have k4 : Split.det3 (o + E1 - o) (o + E0 - o) ((-U) • E0 + v • E1 + E2) = -Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have m1 : Split.det3 (o + E1 - (o + (d • E0 + e • E1 + f • E2))) (o - (o + (d • E0 + e • E1 + f • E2)))
      ((-U) • E0 + v • E1 + E2) = (d + f * U) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have m2 : Split.det3 (o + E1 - (o + (d • E0 + e • E1 + f • E2))) (o + E0 - (o + (d • E0 + e • E1 + f • E2)))
      ((-U) • E0 + v • E1 + E2) = ((d + e - 1) - f * (v - U)) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have m3 : Split.det3 (o - (o + E1)) (o + E0 - (o + E1)) ((-U) • E0 + v • E1 + E2) = Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have m4 : Split.det3 (o + (d • E0 + e • E1 + f • E2) - o) (o + E0 - o) ((-U) • E0 + v • E1 + E2) =
      (f * v - e) * Split.det3 E0 E1 E2 := by
    simp only [Split.det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [k1, k2, k3, k4, m1, m2, m3, m4]
  rcases hΔ.lt_or_gt with hn | hp
  · left
    exact ⟨mul_pos_of_neg_of_neg (by linarith [h1]) hn, mul_pos_of_neg_of_neg (by linarith [h2]) hn,
      mul_pos_of_neg_of_neg (by linarith [h3]) hn, by linarith⟩
  · right
    exact ⟨mul_pos (by linarith) hp, mul_pos (by linarith) hp, hp, mul_pos (by linarith) hp⟩

/-! ### Frame pieces -/

variable {x : Fin 7 → ℝ³}

theorem split_det3_e026_ne (F : S0xFac 9 s0x_S24 x) :
    Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
  have h := det3_e026_ne F
  rwa [det3_expand] at h

/-- `x 0` hidden in the projected triangle `2, 5, 1` at `w(v) = -U E0 + v E1 + E2`. -/
theorem hid_x (F : S0xFac 9 s0x_S24 x) {U v : ℝ}
    (h1 : 0 < oblX0 x 5 + oblX6 x 5 * U) (h2 : oblX6 x 5 * (v - U) < oblX0 x 5 + oblX2 x 5 - 1)
    (h3 : oblX2 x 5 < oblX6 x 5 * v) :
    ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (q - p) (x 0 - p) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (r - q) (x 0 - q) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) ∧
      0 < Split.det3 (p - r) (x 0 - r) ((-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)) := by
  have r5 := Minimality.T24.Cell.w2oc_rep F 5
  have m : ∀ i : Fin 7, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
  rcases tri_hid (o := x 1) (y0 := x 0) (y2 := x 2) (y5 := x 5) (split_det3_e026_ne F)
      (by abel) (by abel) (by rw [← r5]; abel) h1 h2 h3 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · exact ⟨x 2, m 2, x 5, m 5, x 1, m 1, a1, a2, a3, a4⟩
  · exact ⟨x 5, m 5, x 2, m 2, x 1, m 1, a1, a2, a3, a4⟩

/-- The parallel-edge view at the `025` endpoint is the A5 `025`-circle view, scaled. -/
theorem view_v0 {n U : ℝ} (hn : omega5 x = n) (hn0 : 0 < n) (hU : 0 < U) :
    (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1) = (n + U) • uB x (U / (n + U)) := by
  have hκ : n + U ≠ 0 := by positivity
  have k1 : (n + U) * -(U / (n + U)) = -U := by field_simp
  have k2 : (n + U) * ((1 - U / (n + U)) / n) = 1 := by field_simp; ring
  unfold uB capView
  rw [hn, smul_add, smul_add, smul_smul, smul_smul, smul_smul, k1, k2, mul_one, one_smul]

/-- `⟪N₀₂₅, w(v)⟫ = (n + U - v) f₂(x1)`. -/
theorem fac2_eq (F : S0xFac 9 s0x_S24 x) {n U v : ℝ} (hn : omega5 x = n) :
    ⟪F.N 2, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ = (n + U - v) * F.f 2 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hf := T.X6_pos (v := 5) (by decide)
  have e5 := Minimality.T24.M4.fac_eval F 2 5
  have q5 := Minimality.T24.M4.eq5 F
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  rw [hn] at q5
  have k : F.f 2 (x 6) - F.f 2 (x 1) = n * F.f 2 (x 1) := by
    have : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1) - n * F.f 2 (x 1)) = 0 := by
      linear_combination -e5 + F.f 2 (x 1) * q5
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hf.ne'
    · linarith
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 2 0 (by decide),
    F.zero 2 2 (by decide)]
  linear_combination k

/-- Depth rows at the `025` endpoint `v0 = n + U` (the metric input, named). -/
def PEDepth025 (x : Fin 7 → ℝ³) (U n : ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧
    ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ < T ∧
    ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ < T ∧
    T < ⟪x 2 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
    T < ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
    T < ⟪x 3 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫

/-! ### Main composition -/

/-- Facet signs (`patB`) strictly at `v0 = n + U`, all facets but `025`. -/
theorem facets_v0 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {n U : ℝ} (hn : omega5 x = n) (hn0 : 0 < n)
    (hU : 0 < U) (hI : InI5 x (U / (n + U))) (h6 : 0 < ⟪F.N 6, uB x (U / (n + U))⟫)
    (h8 : 0 < ⟪F.N 8, uB x (U / (n + U))⟫) (t : Fin 9) (ht2 : t ≠ 2) :
    (patB t = true → 0 < ⟪F.N t, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫) ∧
    (patB t = false → ⟪F.N t, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ < 0) := by
  have hκ : 0 < n + U := by linarith
  rw [view_v0 hn hn0 hU, real_inner_smul_right]
  have hbase := facets_base F hC hI t ht2
  fin_cases t
  · exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hκ (hbase.1 rfl)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hκ (hbase.2.1 rfl)⟩
  · exact absurd rfl ht2
  · exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hκ (hbase.2.2.1 rfl)⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => mul_neg_of_pos_of_neg hκ (hbase.2.2.2.1 rfl)⟩
  · exact ⟨fun _ => mul_pos hκ (hbase.2.2.2.2.1 rfl), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => mul_pos hκ h6, fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => mul_pos hκ (hbase.2.2.2.2.2 rfl), fun h => absurd h (by decide)⟩
  · exact ⟨fun _ => mul_pos hκ h8, fun h => absurd h (by decide)⟩

/-- All nine facet signs (`patB`) just below `v0 = n + U`. -/
theorem facets_ev (F : S0xFac 9 s0x_S24 x) {n U : ℝ} (hn : omega5 x = n)
    (s0 : ∀ t : Fin 9, t ≠ 2 →
      (patB t = true → 0 < ⟪F.N t, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫) ∧
      (patB t = false → ⟪F.N t, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ < 0)) :
    ∀ᶠ v in 𝓝[<] (n + U), ∀ t : Fin 9,
      (patB t = true → 0 < ⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫) ∧
      (patB t = false → ⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ < 0) := by
  have hlt : ∀ᶠ v in 𝓝[<] (n + U), v < n + U := self_mem_nhdsWithin
  rw [eventually_all]
  intro t
  by_cases ht2 : t = 2
  · subst ht2
    have f1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
    filter_upwards [hlt] with v hv
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [fac2_eq F hn]
    exact mul_neg_of_pos_of_neg (by linarith) f1
  · obtain ⟨s1, s2⟩ := s0 t ht2
    cases hpt : patB t
    · have := evb_pos (g := fun v => -⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
        (by fun_prop) (neg_pos.2 (s2 hpt))
      filter_upwards [this] with v hv
      exact ⟨fun h => absurd h (by decide), fun _ => neg_pos.1 hv⟩
    · have := evb_pos (g := fun v => ⟪F.N t, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
        (by fun_prop) (s1 hpt)
      filter_upwards [this] with v hv
      exact ⟨fun _ => hv, fun h => absurd h (by decide)⟩

set_option maxHeartbeats 1000000 in
/-- **Parallel-edge certificate at the `025` endpoint** (frame form, `V < 0`, `c > r`, `a < d`,
`(c - r) U = p - a`): with the two facet-`346` inputs `hdet`, `h346` of A5 and the depth rows
`PEDepth025` at `v0 = n + U`, `Gen.FreeAny x`. -/
theorem pe_endpoint_freeAny (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hdet : 0 < a * q - b * p)
    (h346 : 0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))))
    (hD : PEDepth025 x U n) : Gen.FreeAny x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hf0 : 0 < f := hf ▸ T.X6_pos (v := 5) (by decide)
  have hc0 : 0 < c := hc ▸ T.X6_pos (v := 4) (by decide)
  have hn0 : 0 < n := hn ▸ hC.2.2.1
  obtain ⟨c3a, c3b, c3c⟩ := Minimality.T24.OSpec.e26L_coords F hdec
  rw [hp, ha, hd] at c3a; rw [hq, hb, he] at c3b; rw [hr, hc, hf] at c3c
  have hfc := Minimality.A592.pe_f_lt_c ht hc0 hst c3c hrc
  have hpa := Minimality.A592.pe_p_gt_a c3a c3c hst hfc hrc hV hda
  have hcr : 0 < c - r := sub_pos.2 hrc
  have hUdef : U = (p - a) / (c - r) := by rw [eq_div_iff hcr.ne']; linear_combination hUe
  have hU : 0 < U := by rw [hUdef]; exact div_pos (by linarith) hcr
  have h45 : d - a < (c - f) * U := by
    have e := Minimality.A592.pe_H4_sub_H5 c3a c3c hrc
    have hs1 : 0 < s + t - 1 := by linarith
    have hVn : 0 < -((1 - d) * c - (1 - a) * f) := by linarith
    have h2 : 0 < -((s + t - 1) * ((1 - d) * c - (1 - a) * f)) / (c - r) :=
      div_pos (by nlinarith [mul_pos hs1 hVn]) hcr
    rw [← hUdef] at e
    linarith
  have hfu : 1 - d < f * U := Minimality.A592.pe_fU_gt hf0 hfc hV h45
  have hκ : 0 < n + U := by linarith
  have q5 := Minimality.T24.M4.eq5 F
  rw [hd, he, hf, hn] at q5
  have hI : InI5 x (U / (n + U)) := by
    refine ⟨div_pos hU hκ, (div_lt_one hκ).2 (by linarith), ?_⟩
    rw [hd, he]
    have hx0e : U / (n + U) * (n + U) = U := div_mul_cancel₀ U hκ.ne'
    have key : (n + U) * (e * (U / (n + U)) - (1 - d)) = n * (f * U - (1 - d)) := by
      linear_combination e * hx0e + U * q5
    have : 0 < (n + U) * (e * (U / (n + U)) - (1 - d)) := by
      rw [key]; exact mul_pos hn0 (by linarith)
    have := pos_of_mul_pos_right this hκ.le
    linarith
  have h6 : 0 < ⟪F.N 6, uB x (U / (n + U))⟫ := A5Dom.f235_pos F hn hn0 hU (by rw [hd, hf]; exact hfu)
  have h8 : 0 < ⟪F.N 8, uB x (U / (n + U))⟫ := by
    apply A5Dom.f346_pos F hn hn0 hU
    · rw [hp, hq, ha, hb]; linarith
    · rw [hp, hq, hr, ha, hb, hc]; linarith
  have evF := facets_ev F hn (facets_v0 F hC hn hn0 hU hI h6 h8)
  have hlt : ∀ᶠ v in 𝓝[<] (n + U), v < n + U := self_mem_nhdsWithin
  obtain ⟨T0, hT0, d4, d6, d2, d5, d3⟩ := hD
  have ev4 := evb_pos (g := fun v => T0 - ⟪x 4 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
    (by fun_prop) (sub_pos.2 d4)
  have ev6 := evb_pos (g := fun v => T0 - ⟪x 6 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫)
    (by fun_prop) (sub_pos.2 d6)
  have ev2 := evb_pos (g := fun v => ⟪x 2 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ - T0)
    (by fun_prop) (sub_pos.2 d2)
  have ev5 := evb_pos (g := fun v => ⟪x 5 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ - T0)
    (by fun_prop) (sub_pos.2 d5)
  have ev3 := evb_pos (g := fun v => ⟪x 3 - x 1, (-U) • (x 0 - x 1) + v • (x 2 - x 1) + (x 6 - x 1)⟫ - T0)
    (by fun_prop) (sub_pos.2 d3)
  have evH := evb_pos (g := fun v => f * v - e) (by fun_prop)
    (show 0 < f * (n + U) - e by nlinarith)
  obtain ⟨v, ⟨⟨⟨⟨⟨⟨⟨hF, hv⟩, z4⟩, z6⟩, z2⟩, z5⟩, z3⟩, zH⟩⟩ :=
    (((((((evF.and hlt).and ev4).and ev6).and ev2).and ev5).and ev3).and evH).exists
  refine PEFree.parallelEdge_freeAny24_frame F U v T0 hF (by rw [hc, hr]; exact hrc.ne')
    (by rw [hc, hr, hp, ha]; linarith) hT0 (sub_pos.1 z4) (sub_pos.1 z6) (sub_pos.1 z2) (sub_pos.1 z5)
    (sub_pos.1 z3) ?_
  have hfv := mul_lt_mul_of_pos_left hv hf0
  refine hid_x F (by rw [hd, hf]; nlinarith [mul_pos hf0 hU, T.X0_pos (v := 5) (by decide)]) ?_
    (by rw [he, hf]; exact sub_pos.1 zH)
  rw [hd, he, hf]
  nlinarith

/-! ### On `CoreRestDomain` (both orientations) -/

theorem freeAny_of_comp_pi24 (h : Gen.FreeAny (x ∘ Minimality.T24.Sym.pi24)) : Gen.FreeAny x := by
  obtain ⟨w, hw, hfa⟩ := h
  refine ⟨w, hw, ?_⟩
  have e : univ.image (x ∘ Minimality.T24.Sym.pi24) = univ.image x := by
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨Minimality.T24.Sym.pi24.symm i, by simp⟩
  rwa [e] at hfa

/-- **`V < 0` side of the pinch, orientation as given** (`x` frame): contradiction with `¬ FreeAny`. -/
theorem pinch_Vneg_freeAny {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hdet : 0 < a * q - b * p)
    (h346 : 0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))))
    (hD : PEDepth025 x U n) : False := by
  obtain ⟨_, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  exact hF (pe_endpoint_freeAny F hH.1.1 ht (by linarith) hx3 hp hq hr ha hb hc hd he hf hn hV hrc hda
    hUe hdet h346 hD)

/-- **Mirror orientation** (`x ∘ pi24` frame, the orientation of all 5,099 + 4,904 test points' `V < 0`
rows that come from the mirror): contradiction with `¬ FreeAny`. -/
theorem pinch_Vneg_freeAny_mir {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24)) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 (x ∘ Minimality.T24.Sym.pi24) 3 = p) (hq : oblX2 (x ∘ Minimality.T24.Sym.pi24) 3 = q)
    (hr : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 = r) (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 = a)
    (hb : oblX2 (x ∘ Minimality.T24.Sym.pi24) 4 = b) (hc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 = c)
    (hd : oblX0 (x ∘ Minimality.T24.Sym.pi24) 5 = d) (he : oblX2 (x ∘ Minimality.T24.Sym.pi24) 5 = e)
    (hf : oblX6 (x ∘ Minimality.T24.Sym.pi24) 5 = f) (hn : omega5 (x ∘ Minimality.T24.Sym.pi24) = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hdet : 0 < a * q - b * p)
    (h346 : 0 < (a * q - b * p) + n * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))))
    (hD : PEDepth025 (x ∘ Minimality.T24.Sym.pi24) U n) : False := by
  obtain ⟨_, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hC' : CbarIn (x ∘ Minimality.T24.Sym.pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hH.1.1
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  exact hF (freeAny_of_comp_pi24 (pe_endpoint_freeAny G hC' hs (by linarith) hx3' hp hq hr ha hb hc hd he hf
    hn hV hrc hda hUe hdet h346 hD))

end Minimality.PinchV
