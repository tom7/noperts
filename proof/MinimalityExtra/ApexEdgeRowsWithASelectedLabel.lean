module

public import MinimalityExtra.StoppedWall
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.TwoWalls
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.PentagonAlongAnApexEdge

/-!
# A bipyramid over a pentagon: the rows at the apex edge `15` when `b J + c ≥ 1`
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ApexEdgeRows

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 : ℝ}

/-- The determinant of three combinations of `p`, `e`, `g`. -/
private theorem d3 (p e g : ℝ³) (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) :
    det3 (a1 • p + a2 • e + a3 • g) (b1 • p + b2 • e + b3 • g) (c1 • p + c2 • e + c3 • g) =
      (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)) * det3 p e g := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The ten faces in one list. -/
abbrev F (U V : Fin 5 → ℝ³) : Fin 10 → ℝ³ := ![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4]

/-- **A view in the closure of a set of views, from the signs of the ten faces.** Each face is visible (`sg = 1`) or hidden (`sg = -1`) at `u`,
weakly, and strictly after a small step in the direction `v`. -/
private theorem mem_cl (sg : Fin 10 → ℝ) (u v : ℝ³) (hu : ∀ n, 0 < sg n * ⟪F U V n, u⟫ ∨ sg n * ⟪F U V n, u⟫ = 0 ∧ 0 < sg n * ⟪F U V n, v⟫)
    (Q : Set ℝ³) (oQ : IsOpen Q) (uQ : u ∈ Q) (S : Set ℝ³) (h : ∀ w ∈ Q, (∀ n, 0 < sg n * ⟪F U V n, w⟫) → w ∈ S) : u ∈ closure S := by
  refine mem_closure_iff.2 fun O oO uO => ?_
  obtain ⟨w, hw, pos⟩ := StoppedWall.exists_view (fun n => sg n • F U V n) u v
    (fun n => by simpa only [real_inner_smul_left] using hu n) (oO.inter oQ) ⟨uO, uQ⟩
  exact ⟨w, hw.1, h w hw.2 fun n => by simpa only [real_inner_smul_left] using pos n⟩

/-- An outline from the signs of the ten faces. -/
private theorem outline_sg (W : Ring x U V a b m i d f J c k) (sg : Fin 10 → ℝ) {w : ℝ³} (pos : ∀ n, 0 < sg n * ⟪F U V n, w⟫) {l : ℕ}
    (r : Fin (l + 1) → Fin 7) (vis hid : Fin (l + 1) → Fin 10) (hv : ∀ j, sg (vis j) = 1) (hh : ∀ j, sg (hid j) = -1)
    (comb : ∀ q, r q ∈ StoppedWall.ringFaces (vis q) ∧ r q ∈ StoppedWall.ringFaces (hid q) ∧ r (q + 1) ∈ StoppedWall.ringFaces (vis q) ∧
      r (q + 1) ∈ StoppedWall.ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ StoppedWall.ringFaces (vis q) ∨ j ∉ StoppedWall.ringFaces (hid q)) :
    HasOutline x w r := by
  have w0 : w ≠ 0 := by
    intro h
    have := pos 0
    rw [h, inner_zero_right, mul_zero] at this
    exact lt_irrefl _ this
  refine StoppedWall.outline_of W w0 r vis hid (fun j => ?_) (fun j => ?_) comb
  · have := pos (vis j)
    rwa [hv, one_mul] at this
  · have := pos (hid j)
    rw [hh, neg_one_mul, neg_pos] at this
    exact this

/-- **The rows of a quadrilateral view** next to `u`, in which the diagonal of the corners `0`, `2` is in front. -/
private theorem quad_rows (W : Ring x U V a b m i d f J c k) (hL : ¬ IsLocallyRupert (univ.image x)) (sg : Fin 10 → ℝ) (u v : ℝ³)
    (hu : ∀ n, 0 < sg n * ⟪F U V n, u⟫ ∨ sg n * ⟪F U V n, u⟫ = 0 ∧ 0 < sg n * ⟪F U V n, v⟫)
    (r : Fin 4 → Fin 7) (hr : Function.Injective r) (vis hid : Fin 4 → Fin 10) (hv : ∀ j, sg (vis j) = 1) (hh : ∀ j, sg (hid j) = -1)
    (comb : ∀ q, r q ∈ StoppedWall.ringFaces (vis q) ∧ r q ∈ StoppedWall.ringFaces (hid q) ∧ r (q + 1) ∈ StoppedWall.ringFaces (vis q) ∧
      r (q + 1) ∈ StoppedWall.ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ StoppedWall.ringFaces (vis q) ∨ j ∉ StoppedWall.ringFaces (hid q))
    (front : 0 < det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u * det3 (x (r 2) - x (r 0)) (x (r 1) - x (r 0)) (x (r 3) - x (r 0))) :
    ∀ i ∈ ({0, 2} : Finset (Fin 4)), ∀ j ∈ ({1, 3} : Finset (Fin 4)), ∀ p q, r i = p → r j = q → 0 ≤ ⟪u, x p - x q⟫ := by
  refine TwoWalls.rows hL hr (mem_cl sg u v hu
    {w | 0 < det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) w * det3 (x (r 2) - x (r 0)) (x (r 1) - x (r 0)) (x (r 3) - x (r 0))} ?_ front _
    fun w hw pos => ⟨outline_sg W sg pos r vis hid hv hh comb, le_of_lt hw⟩)
  unfold det3
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- **The faces in coordinates.** `t`, `G` belong to the face `015`, `E`, `K` to `125`, `N`, `v` to `126`, `q` are positive factors. -/
structure Coords (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a b m i d f J c k H s0 s1 G E K N v F' I : ℝ) : Prop where
  G0 : 0 < G
  G1 : G < 1
  A0 : J + c * (s1 * G) + k * G = 1
  B0 : i - d * (s1 * G) + f * G = 1
  C1 : a = 1 - b * E + m * K
  B1 : i - d * E + f * K = 1
  C6 : N = a + b * v - m
  B6 : i * N - d * v + f = 1
  hF : k * F' = 1 - J - c
  hI : J * I = 1 - c - k
  val : ∃ q : Fin 10 → ℝ, (∀ n, 0 < q n) ∧ ∀ α β γ : ℝ, ∀ n, ⟪F U V n, α • (x 5 - x 3) + β • (x 4 - x 3) + γ • (x 6 - x 3)⟫ =
    q n * (![α + β * (s1 * G) + γ * G, α + β * E + γ * K, -(m / b) * β - γ, -γ, α + β + γ * F', H * α + s0 * β + γ,
      N * α + v * β + γ, -α - β / b, -α, I * α + β + γ] : Fin 10 → ℝ) n

theorem coords (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) :
    ∃ G E K N v F' I : ℝ, Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I := by
  obtain ⟨e1, e2, es, s10, mb, v1, K0⟩ := Lb
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have ev := W.ev
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have lv : ∀ {s : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal x s n → ∀ j l : Fin 7, j ∈ s → l ∈ s → ⟪n, x j - x 3⟫ = ⟪n, x l - x 3⟫ :=
    fun h j l hj hl => by rw [← sub_eq_zero, ← inner_sub_right, sub_sub_sub_cancel_right]; exact on h j l hj hl
  -- `015`
  obtain ⟨p0, hp0⟩ : ∃ y, y = ⟪U 0, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P0 : 0 < p0 := hp0 ▸ off' W.a0 5 3
  obtain ⟨t, ht⟩ : ∃ t, ⟪U 0, x 4 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  obtain ⟨G, hG⟩ : ∃ t, ⟪U 0, x 6 - x 3⟫ = t * p0 := ⟨_, (div_mul_cancel₀ _ P0.ne').symm⟩
  have A0 : J + c * t + k * G = 1 := by
    have e := (ev (U 0)).2.1
    rw [lv W.a0 0 5 (by decide) (by decide), ← hp0, ht, hG] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have B0 : i - d * t + f * G = 1 := by
    have e := (ev (U 0)).2.2
    rw [lv W.a0 1 5 (by decide) (by decide), ← hp0, ht, hG] at e
    exact mul_right_cancel₀ P0.ne' (by linear_combination -e)
  have M0 : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have eg : G * (c * f + d * k) = c * (1 - i) + d * (1 - J) := by linear_combination d * A0 + c * B0
  have et : t * (c * f + d * k) = (1 - J) * f - (1 - i) * k := by linear_combination f * A0 - k * B0
  have G0 : 0 < G := pos_of_mul_pos_left (b := c * f + d * k)
    (eg ▸ add_pos (mul_pos c0 (sub_pos.2 i1)) (mul_pos d0 (sub_pos.2 J1))) M0.le
  have ts : t = s1 * G := by
    refine mul_right_cancel₀ M0.ne' ?_
    linear_combination et - es - s1 * eg
  have G1 : G < 1 := by
    have h : ⟪U 0, x 6 - x 5⟫ < 0 := off W.a0 6 5 (by decide) (by decide)
    have e : x 6 - x 5 = (x 6 - x 3) - (x 5 - x 3) := by abel
    rw [e, inner_sub_right, hG, ← hp0] at h
    exact lt_of_mul_lt_mul_right (a := p0) (by linarith) P0.le
  subst ts
  -- `016`
  obtain ⟨q0, hq0⟩ : ∃ t, t = ⟪V 0, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q0 : 0 < q0 := hq0 ▸ off' W.b0 6 3
  obtain ⟨H', hH⟩ : ∃ t, ⟪V 0, x 5 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  obtain ⟨s', hs'⟩ : ∃ t, ⟪V 0, x 4 - x 3⟫ = t * q0 := ⟨_, (div_mul_cancel₀ _ Q0.ne').symm⟩
  have A2 : J * H' + c * s' + k = 1 := by
    have e := (ev (V 0)).2.1
    rw [lv W.b0 0 6 (by decide) (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have B2 : i * H' - d * s' + f = 1 := by
    have e := (ev (V 0)).2.2
    rw [lv W.b0 1 6 (by decide) (by decide), ← hq0, hs', hH] at e
    exact mul_right_cancel₀ Q0.ne' (by linear_combination -e)
  have es0 : s' = s0 := by
    have h : (s' - s0) * (J * d + c * i) = 0 := by linear_combination i * A2 - i * e1 - J * B2 + J * e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (add_pos (mul_pos J0 d0) (mul_pos c0 i0)).ne')
  have eH : H' = H := by
    refine mul_left_cancel₀ J0.ne' ?_
    linear_combination A2 - e1 - c * es0
  rw [es0] at hs'
  rw [eH] at hH
  -- `125`
  obtain ⟨p1, hp1⟩ : ∃ y, y = ⟪U 1, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P1 : 0 < p1 := hp1 ▸ off' W.a1 5 3
  obtain ⟨E, hE⟩ : ∃ t, ⟪U 1, x 4 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  obtain ⟨K, hK⟩ : ∃ t, ⟪U 1, x 6 - x 3⟫ = t * p1 := ⟨_, (div_mul_cancel₀ _ P1.ne').symm⟩
  have C1 : a = 1 - b * E + m * K := by
    have e := (ev (U 1)).1
    rw [lv W.a1 2 5 (by decide) (by decide), ← hp1, hE, hK] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  have B1 : i - d * E + f * K = 1 := by
    have e := (ev (U 1)).2.2
    rw [lv W.a1 1 5 (by decide) (by decide), ← hp1, hE, hK] at e
    exact mul_right_cancel₀ P1.ne' (by linear_combination -e)
  -- `126`
  obtain ⟨q1, hq1⟩ : ∃ t, t = ⟪V 1, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q1 : 0 < q1 := hq1 ▸ off' W.b1 6 3
  obtain ⟨N, hN⟩ : ∃ t, ⟪V 1, x 5 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  obtain ⟨v, hv⟩ : ∃ t, ⟪V 1, x 4 - x 3⟫ = t * q1 := ⟨_, (div_mul_cancel₀ _ Q1.ne').symm⟩
  have C6 : N = a + b * v - m := by
    have e := (ev (V 1)).1
    rw [lv W.b1 2 6 (by decide) (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination e)
  have B6 : i * N - d * v + f = 1 := by
    have e := (ev (V 1)).2.2
    rw [lv W.b1 1 6 (by decide) (by decide), ← hq1, hv, hN] at e
    exact mul_right_cancel₀ Q1.ne' (by linear_combination -e)
  obtain ⟨F', hF⟩ : ∃ t, k * t = 1 - J - c := ⟨_, mul_div_cancel₀ _ k0.ne'⟩
  obtain ⟨I, hI⟩ : ∃ t, J * t = 1 - c - k := ⟨_, mul_div_cancel₀ _ J0.ne'⟩
  -- `235`, `345`, `045`
  have U2p : ⟪U 2, x 5 - x 3⟫ = 0 := on W.a2 5 3
  have U2C : ⟪U 2, x 2 - x 3⟫ = 0 := on W.a2 2 3
  have U2g : ⟪U 2, x 6 - x 3⟫ < 0 := off W.a2 6 3
  have U2e : ⟪U 2, x 4 - x 3⟫ = m / b * ⟪U 2, x 6 - x 3⟫ := by
    have e := (ev (U 2)).1
    rw [U2p, U2C] at e
    field_simp
    linear_combination -e
  have U3p : ⟪U 3, x 5 - x 3⟫ = 0 := on W.a3 5 3
  have U3e : ⟪U 3, x 4 - x 3⟫ = 0 := on W.a3 4 3
  have U3g : ⟪U 3, x 6 - x 3⟫ < 0 := off W.a3 6 3
  obtain ⟨p4, hp4⟩ : ∃ y, y = ⟪U 4, x 5 - x 3⟫ := ⟨_, rfl⟩
  have P4 : 0 < p4 := hp4 ▸ off' W.a4 5 3
  have U4e : ⟪U 4, x 4 - x 3⟫ = p4 := by rw [hp4]; exact lv W.a4 4 5 (by decide) (by decide)
  have U4g : ⟪U 4, x 6 - x 3⟫ = F' * p4 := by
    have e := (ev (U 4)).2.1
    rw [lv W.a4 0 5 (by decide) (by decide), ← hp4, U4e] at e
    exact mul_left_cancel₀ k0.ne' (by linear_combination -e - p4 * hF)
  -- `236`, `346`, `046`
  have V2g : ⟪V 2, x 6 - x 3⟫ = 0 := on W.b2 6 3
  have V2C : ⟪V 2, x 2 - x 3⟫ = 0 := on W.b2 2 3
  have V2e : ⟪V 2, x 4 - x 3⟫ < 0 := off W.b2 4 3
  have V2p : ⟪V 2, x 5 - x 3⟫ = b * ⟪V 2, x 4 - x 3⟫ := by
    have e := (ev (V 2)).1
    rw [V2C, V2g] at e
    linear_combination e
  have V3p : ⟪V 3, x 5 - x 3⟫ < 0 := off W.b3 5 3
  have V3e : ⟪V 3, x 4 - x 3⟫ = 0 := on W.b3 4 3
  have V3g : ⟪V 3, x 6 - x 3⟫ = 0 := on W.b3 6 3
  obtain ⟨q4, hq4⟩ : ∃ y, y = ⟪V 4, x 6 - x 3⟫ := ⟨_, rfl⟩
  have Q4 : 0 < q4 := hq4 ▸ off' W.b4 6 3
  have V4e : ⟪V 4, x 4 - x 3⟫ = q4 := by rw [hq4]; exact lv W.b4 4 6 (by decide) (by decide)
  have V4p : ⟪V 4, x 5 - x 3⟫ = I * q4 := by
    have e := (ev (V 4)).2.1
    rw [lv W.b4 0 6 (by decide) (by decide), ← hq4, V4e] at e
    exact mul_left_cancel₀ J0.ne' (by linear_combination -e - q4 * hI)
  refine ⟨G, E, K, N, v, F', I, G0, G1, A0, B0, C1, B1, C6, B6, hF, hI, ?_⟩
  refine ⟨![p0, p1, -⟪U 2, x 6 - x 3⟫, -⟪U 3, x 6 - x 3⟫, p4, q0, q1, -(b * ⟪V 2, x 4 - x 3⟫), -⟪V 3, x 5 - x 3⟫, q4], ?_, fun α β γ n => ?_⟩
  · intro n
    fin_cases n
    exacts [P0, P1, neg_pos.2 U2g, neg_pos.2 U3g, P4, Q0, Q1, neg_pos.2 (mul_neg_of_pos_of_neg b0 V2e), neg_pos.2 V3p, Q4]
  · simp only [inner_add_right, real_inner_smul_right]
    fin_cases n
    all_goals simp [F]
    · rw [← hp0, ht, hG]; ring
    · rw [← hp1, hE, hK]; ring
    · rw [U2p, U2e]; ring
    · rw [U3p, U3e]; ring
    · rw [← hp4, U4e, U4g]; ring
    · rw [← hq0, hs', hH]; ring
    · rw [← hq1, hv, hN]; ring
    · rw [V2g, V2p]; field_simp; ring
    · rw [V3e, V3g]; ring
    · rw [← hq4, V4e, V4p]; ring

/-- The sign of a face at a view given in coordinates. -/
private theorem sg_pos {q val : ℝ} {s : ℝ} (q0 : 0 < q) (h : 0 < s * val) : 0 < s * (q * val) := by
  rw [mul_left_comm]; exact mul_pos q0 h

private theorem sg_zero {q val : ℝ} {s : ℝ} (h : val = 0) : s * (q * val) = 0 := by rw [h, mul_zero, mul_zero]

/-- **The face `125`.** `E` is positive and less than `s1 G`, and the face `125` is less steep than `015`. -/
theorem tip {G E K N v F' I : ℝ} (W : Ring x U V a b m i d f J c k) (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I)
    (u : f * (a - 1) < m * (1 - i)) : 0 < E ∧ K < G ∧ E < s1 * G ∧ E * G < K * (s1 * G) := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have d0 := W.d0
  have j0 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have C1 := C.C1
  have B0 := C.B0
  have B1 := C.B1
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  obtain ⟨q, q0, val⟩ := C.val
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  rw [← hp, ← he, ← hg] at val
  have E0 : 0 < E := by
    have h : E * (b * f - d * m) = m * (1 - i) - f * (a - 1) := by linear_combination f * C1 + m * B1
    exact pos_of_mul_pos_left (b := b * f - d * m) (h ▸ sub_pos.2 u) L0.le
  have KG : K < G := by
    have h : d * (s1 * G - E) = f * (G - K) := by linear_combination B1 - B0
    have below : 1 - b * (s1 * G) + m * G < a := by
      have o : ⟪U 0, x 2 - x 5⟫ < 0 := off W.a0 2 5 (by decide) (by decide)
      have e2' : x 2 - x 5 = a⁻¹ • ((1 - a) • p + (-b) • e + m • g) := by
        rw [eq_inv_smul_iff₀ a0.ne']
        have h := W.hm
        rw [← hp, ← he, ← hg] at h
        have h2 : x 2 - x 5 = (x 2 - x 3) - p := by rw [hp]; abel
        rw [h2, smul_sub]
        have h3 : a • (x 2 - x 3) = p - b • e + m • g := by rw [h]; abel
        rw [h3]; module
      rw [e2', real_inner_smul_right] at o
      have o' : ⟪U 0, (1 - a) • p + -b • e + m • g⟫ < 0 := neg_of_mul_neg_right o (inv_pos.2 a0).le
      have vv : ⟪U 0, (1 - a) • p + -b • e + m • g⟫ = q 0 * ((1 - a) + -b * (s1 * G) + m * G) := val (1 - a) (-b) m 0
      rw [vv] at o'
      have := neg_of_mul_neg_right o' (q0 0).le
      linarith
    have h2 : m * (G - K) < b * (s1 * G - E) := by linear_combination below + C1
    have h3 := mul_lt_mul_of_pos_left h2 d0
    have h4 : 0 < (b * f - d * m) * (G - K) := by
      have e3 : d * (b * (s1 * G - E)) = b * f * (G - K) := by linear_combination b * h
      linarith
    exact sub_pos.1 (pos_of_mul_pos_right h4 L0.le)
  have Et : E < s1 * G := by
    have h : d * (s1 * G - E) = f * (G - K) := by linear_combination B1 - B0
    exact sub_pos.1 (pos_of_mul_pos_right (h ▸ mul_pos f0 (sub_pos.2 KG)) d0.le)
  have EK : E * G < K * (s1 * G) := by
    have h : d * (E * G - K * (s1 * G)) = (1 - i) * (K - G) := by linear_combination K * B0 - G * B1
    have h2 : d * (E * G - K * (s1 * G)) < 0 := h ▸ mul_neg_of_pos_of_neg j0 (sub_neg.2 KG)
    exact sub_neg.1 (neg_of_mul_neg_right h2 d0.le)
  exact ⟨E0, KG, Et, EK⟩

/-- **The rows at the apex edge.** Let `p`, `e`, `g` be the vectors from `3` to `5`, `4`, `6`, and `w = x 1 - x 5`. If the solid is not
locally Rupert and `b J + c`… then `⟪w, e⟫ ≤ H0 (⟪w, p⟫ + m ⟪w, g⟫)` and `w` rises from `3` to `2`.

Why: the views next to `-H0 p + e - m H0 g` (outline `1 5 3 6`), next to `e` (outline `5 4 6 2`, or `1 2 5 4 6` unimodal). -/
private theorem apex_rows {G E K N v F' I : ℝ} (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1)
    (C : Coords x U V a b m i d f J c k H s0 s1 G E K N v F' I) (a1 : 1 < a)
    (u : f * (a - 1) < m * (1 - i)) (fim : i * m ≤ f) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c)
    (s01 : s1 < s0) (s0' : s0 < 1) (H1 : H < 1) (hL : ¬ IsLocallyRupert (univ.image x)) :
    0 < ⟪x 1 - x 5, x 2 - x 3⟫ ∧ 0 < ⟪x 1 - x 5, x 6 - x 3⟫ ∧ 0 ≤ ⟪x 1 - x 5, x 4 - x 3⟫ ∧
      (⟪x 1 - x 5, x 4 - x 3⟫ = 0 → 0 ≤ ⟪x 1 - x 5, x 5 - x 3⟫) ∧
      (1 + m * G) * ⟪x 1 - x 5, x 4 - x 3⟫ ≤ s1 * G * (⟪x 1 - x 5, x 5 - x 3⟫ + m * ⟪x 1 - x 5, x 6 - x 3⟫) := by
  have L' := Lb
  obtain ⟨e1, e2, es, s10, mb, v1, K0⟩ := L'
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have G0 := C.G0
  have G1 := C.G1
  have A0 := C.A0
  have B0 := C.B0
  have C1 := C.C1
  have B1 := C.B1
  have C6 := C.C6
  have B6 := C.B6
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  obtain ⟨q, q0, val⟩ := C.val
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  rw [← hp, ← he, ← hg] at val Δ
  -- the numbers of the faces
  obtain ⟨E0, KG, Et, EK⟩ := tip W C u
  have s11 : s1 < 1 := s01.trans s0'
  have t0 : 0 < s1 * G := mul_pos s10 G0
  have F0 : F' ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith [C.hF]) k0
  have I1 : I < 1 := lt_of_mul_lt_mul_left (a := J) (by linarith [C.hI]) J0.le
  have mG : 0 < 1 + m * G := by linarith [mul_pos m0 G0]
  obtain ⟨H0, hH0⟩ : ∃ z, z = s1 * G / (1 + m * G) := ⟨_, rfl⟩
  have H00 : 0 < H0 := hH0 ▸ div_pos t0 mG
  have eH0 : H0 * (1 + m * G) = s1 * G := by rw [hH0, div_mul_cancel₀ _ mG.ne']
  have H0t : H0 ≤ s1 * G := by linarith [mul_nonneg H00.le (mul_pos m0 G0).le]
  have H0s : H0 < s1 := lt_of_le_of_lt H0t (by linarith [mul_lt_mul_of_pos_left G1 s10])
  have H01 : H0 < 1 := H0s.trans s11
  have bt : b * (s1 * G) < 1 + m * G := by
    have := mul_lt_mul_of_pos_right mb G0
    linarith
  have bH : b * H0 < 1 := by
    refine lt_of_mul_lt_mul_right ?_ mG.le
    have : b * H0 * (1 + m * G) = b * (s1 * G) := by rw [← eH0]; ring
    linarith
  obtain ⟨wx, hwx⟩ : ∃ z, z = ⟪x 1 - x 5, p⟫ := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ z, z = ⟪x 1 - x 5, e⟫ := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ z, z = ⟪x 1 - x 5, g⟫ := ⟨_, rfl⟩
  have wev : ∀ α β γ : ℝ, ⟪α • p + β • e + γ • g, x 1 - x 5⟫ = α * wx + β * wy + γ * wt := fun α β γ => by
    rw [real_inner_comm]; simp only [inner_add_right, real_inner_smul_right]; rw [hwx, hwy, hwt]
  have v3 : x 3 = x 3 := rfl
  have e15 : x 1 - x 5 = (i - 1) • p + (-d) • e + f • g := by
    have h := W.hB
    rw [← hp, ← he, ← hg] at h
    have h2 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp]; abel
    rw [h2, h]; module
  have e35 : x 3 - x 5 = (-1 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by rw [hp]; module
  have e65 : x 6 - x 5 = (-1 : ℝ) • p + (0 : ℝ) • e + (1 : ℝ) • g := by rw [hp, hg]; module
  have D2 : 0 < det3 p e g * det3 p e g := mul_self_pos.2 Δ
  -- the view next to `-H0 p + e - m H0 g`
  have row7 : wy ≤ H0 * (wx + m * wt) := by
    have R := quad_rows W hL ![1, -1, -1, 1, 1, 1, -1, -1, 1, 1] ((-H0) • p + (1 : ℝ) • e + (-(m * H0)) • g) p
      (by
        intro n
        rw [val]
        have o1 : ⟪F U V n, p⟫ = q n * (![1, 1, 0, 0, 1, H, N, -1, -1, I] : Fin 10 → ℝ) n := by
          have h := val 1 0 0 n
          rw [one_smul, zero_smul, zero_smul, add_zero, add_zero] at h
          rw [h]; congr 1; fin_cases n <;> simp
        have z0 : -H0 + 1 * (s1 * G) + -(m * H0) * G = 0 := by linear_combination -eH0
        have h1 : -H0 + 1 * E + -(m * H0) * K < 0 := by
          have h2 : (E - H0 * (1 + m * K)) * (1 + m * G) < 0 := by
            have e3 : (E - H0 * (1 + m * K)) * (1 + m * G) = (E - s1 * G) + m * (E * G - K * (s1 * G)) := by
              linear_combination -(1 + m * K) * eH0
            rw [e3]; linarith [mul_neg_of_pos_of_neg m0 (sub_neg.2 EK)]
          have := neg_of_mul_neg_left h2 mG.le
          linarith
        have h2 : -(m / b) * 1 + -(-(m * H0)) < 0 := by
          have e3 : -(m / b) * 1 + -(-(m * H0)) = -(m / b * (1 - b * H0)) := by field_simp; ring
          rw [e3]; exact neg_neg_of_pos (mul_pos (div_pos m0 b0) (sub_pos.2 bH))
        have h3 : 0 < -(-(m * H0)) := by rw [neg_neg]; exact mul_pos m0 H00
        have h4 : 0 < -H0 + 1 + -(m * H0) * F' := by
          have := mul_nonpos_of_nonneg_of_nonpos (mul_pos m0 H00).le F0
          linarith
        have h5 : 0 < H * -H0 + s0 * 1 + -(m * H0) := by
          have h6 : H0 * (H + m) < s0 := by
            refine lt_trans ?_ s01
            refine lt_of_mul_lt_mul_right ?_ mG.le
            have e3 : H0 * (H + m) * (1 + m * G) = s1 * (G * (H + m)) := by linear_combination (H + m) * eH0
            rw [e3]
            have : G * (H + m) < 1 + m * G := by linarith [mul_lt_mul_of_pos_left H1 G0]
            exact mul_lt_mul_of_pos_left this s10
          linarith
        have h6 : N * -H0 + v * 1 + -(m * H0) < 0 := by
          have key : v * (1 + m * G) < s1 * G * (N + m) := by
            have h7 : v * (1 + m * G) < s1 * G * (a + b * v) := by
              rcases le_or_gt v 0 with hv | hv
              · have h8 := mul_nonpos_of_nonpos_of_nonneg hv (show 0 ≤ 1 + m * G - b * (s1 * G) by linarith)
                have h9 := mul_pos t0 (one_pos.trans a1)
                linarith
              · have R1 : (f * G - d * (s1 * G)) = 1 - i := by linear_combination B0
                have hz : 0 ≤ f - i * m := sub_nonneg.2 fim
                have hv1 : v * (i * b - d) = 1 - f - i * (a - m) := by
                  linear_combination B6 - i * C6
                have hvs : v < s1 := by
                  refine lt_of_mul_lt_mul_right (a := i * b - d) ?_ (sub_pos.2 di).le
                  linarith
                have h8 : v * (f - d * s1 - i * (m - b * s1)) ≤ s1 * (1 - a * i) := by
                  have e4 : v * (f - d * s1 - i * (m - b * s1)) = s1 * (1 - a * i) - (f - i * m) * (s1 - v) := by
                    linear_combination s1 * hv1
                  rw [e4]; linarith [mul_nonneg hz (sub_pos.2 hvs).le]
                have eR : (f - d * s1) * G = 1 - i := by linear_combination R1
                have n0 : 0 < m - b * s1 := sub_pos.2 mb
                have h9 : (1 - a * i) * (1 + m * G - b * s1 * G) < a * ((1 - i) - i * (m - b * s1) * G) := by
                  have e4 : a * ((1 - i) - i * (m - b * s1) * G) - (1 - a * i) * (1 + m * G - b * s1 * G) = (a - 1) - (m - b * s1) * G := by
                    ring
                  have h10 := mul_lt_mul_of_pos_left G1 n0
                  linarith
                have h11 : 0 < (1 - i) - i * (m - b * s1) * G := by
                  have e4 : (1 - i) - i * (m - b * s1) * G = (f - d * s1 - i * (m - b * s1)) * G := by linear_combination -eR
                  rw [e4]
                  refine mul_pos ?_ G0
                  have e5 : f - d * s1 - i * (m - b * s1) = (f - i * m) + (i * b - d) * s1 := by ring
                  rw [e5]; linarith [mul_pos (sub_pos.2 di) s10]
                have h12 : v * ((1 - i) - i * (m - b * s1) * G) ≤ s1 * G * (1 - a * i) := by
                  have e4 : v * ((1 - i) - i * (m - b * s1) * G) = v * (f - d * s1 - i * (m - b * s1)) * G := by
                    linear_combination -v * eR
                  rw [e4]
                  have := mul_le_mul_of_nonneg_right h8 G0.le
                  linarith
                have h13 : 0 < 1 + m * G - b * s1 * G := by linarith [mul_pos n0 G0]
                have h14 : v * (1 + m * G - b * s1 * G) < s1 * G * a := by
                  refine lt_of_mul_lt_mul_right ?_ h11.le
                  have h15 := mul_le_mul_of_nonneg_right h12 h13.le
                  have h16 := mul_lt_mul_of_pos_left h9 t0
                  linarith
                linarith
            linear_combination h7 - s1 * G * C6
          have h8 : (v - H0 * (N + m)) * (1 + m * G) < 0 := by
            have e3 : (v - H0 * (N + m)) * (1 + m * G) = v * (1 + m * G) - s1 * G * (N + m) := by
              linear_combination -(N + m) * eH0
            rw [e3]; linarith
          have := neg_of_mul_neg_left h8 mG.le
          linarith
        have h7 : -(-H0) - 1 / b < 0 := by
          rw [neg_neg]
          exact sub_neg.2 ((lt_div_iff₀ b0).2 (by linarith))
        have h8 : 0 < -(-H0) := by rw [neg_neg]; exact H00
        have h9 : 0 < I * -H0 + 1 + -(m * H0) := by
          have h10 : H0 * (I + m) < 1 := by
            refine lt_trans ?_ s11
            refine lt_of_mul_lt_mul_right ?_ mG.le
            have e3 : H0 * (I + m) * (1 + m * G) = s1 * (G * (I + m)) := by linear_combination (I + m) * eH0
            rw [e3]
            have : G * (I + m) < 1 + m * G := by linarith [mul_lt_mul_of_pos_left I1 G0]
            exact mul_lt_mul_of_pos_left this s10
          linarith
        fin_cases n
        · refine .inr ⟨sg_zero (by simpa using z0), ?_⟩
          rw [o1]; exact sg_pos (q0 _) (by simp)
        all_goals refine .inl (sg_pos (q0 _) ?_); simp only [Fin.reduceFinMk, Matrix.cons_val, neg_one_mul, one_mul, neg_pos]
        exacts [by linarith only [h1], by linarith only [h2], by linarith only [h3], by linarith only [h4], by linarith only [h5],
          by linarith only [h6], by linarith only [h7], by linarith only [h8], by linarith only [h9]])
      ![5, 3, 6, 1] (by decide) ![3, 8, 5, 0] ![2, 7, 6, 1] (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl)
      (by unfold StoppedWall.ringFaces; decide)
      (by
        change 0 < det3 (x 3 - x 5) (x 6 - x 5) _ * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)
        rw [e35, e65, e15, d3, d3]
        have : 0 < d * (det3 p e g * det3 p e g) := mul_pos d0 D2
        linear_combination this)
    have r := R 0 (by decide) 3 (by decide) 5 1 rfl rfl
    have e : x 5 - x 1 = -(x 1 - x 5) := by abel
    rw [e, inner_neg_right, wev] at r
    linarith
  have row7' : (1 + m * G) * wy ≤ s1 * G * (wx + m * wt) := by
    have h := mul_le_mul_of_nonneg_left row7 mG.le
    have e : (1 + m * G) * (H0 * (wx + m * wt)) = s1 * G * (wx + m * wt) := by rw [← eH0]; ring
    exact h.trans_eq e
  rw [← he, ← hp, ← hg, ← hwx, ← hwy, ← hwt]
  suffices main : 0 < ⟪x 1 - x 5, x 2 - x 3⟫ ∧ 0 < wt ∧ 0 ≤ wy ∧ (wy = 0 → 0 ≤ wx) from
    ⟨main.1, main.2.1, main.2.2.1, main.2.2.2, row7'⟩
  -- `w` rises from `3` to `2`
  · obtain ⟨wc, hwc⟩ : ∃ z, z = ⟪x 1 - x 5, x 2 - x 3⟫ := ⟨_, rfl⟩
    rw [← hwc]
    have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
      rw [eq_inv_smul_iff₀ a0.ne']
      have h := W.hm
      rw [← hp, ← he, ← hg] at h
      rw [h]; module
    have ac : a * wc = wx - b * wy + m * wt := by
      rw [hwc, eC, real_inner_smul_right, mul_inv_cancel_left₀ a0.ne']
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
      rw [hwx, hwy, hwt]
    have G00 : 0 < ⟪g, g⟫ := by
      refine real_inner_self_pos.2 fun h => Δ ?_
      rw [h]; simp [det3]
    obtain ⟨X, hX⟩ : ∃ X, ⟪p, g⟫ = X * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G00.ne').symm⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, g⟫ = Z * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G00.ne').symm⟩
    obtain ⟨S, hS⟩ : ∃ S, ⟪e, g⟫ = S * ⟪g, g⟫ := ⟨_, (div_mul_cancel₀ _ G00.ne').symm⟩
    obtain ⟨X0, XS, -, -, sS, Ss, ang⟩ := ApexEdgeHeights.heights (X := X) (Z := Z) (S := S) W Lb hL
      (by rw [← hp, ← hg]; exact hX) (by rw [← hg]; exact hZ) (by rw [← he, ← hg]; exact hS)
    rw [← hp, ← he, ← hg] at ang
    have X1 : X < 1 := by
      refine lt_of_mul_lt_mul_left (a := a - 1) ?_ (sub_pos.2 a1).le
      have := mul_le_mul_of_nonneg_left sS b0.le
      linarith
    have S0 : 0 < S := s10.trans_le sS
    have e15' : ∀ z : ℝ³, ⟪x 1 - x 5, z⟫ = (i - 1) * ⟪p, z⟫ - d * ⟪e, z⟫ + f * ⟪g, z⟫ := fun z => by
      rw [e15]; simp only [inner_add_left, real_inner_smul_left]; ring
    have wt0 : 0 < wt := by
      have h : wt = (f - (1 - i) * X - d * S) * ⟪g, g⟫ := by rw [hwt, e15', hX, hS]; ring
      rw [h]
      refine mul_pos ?_ G00
      have h1 := mul_le_mul_of_nonneg_left X1.le j0.le
      have h2 := mul_le_mul_of_nonneg_left (Ss.trans s0'.le) d0.le
      linarith
    -- if `4` is not farther than `5` along `e`, then `w` rises along `e`
    have behind : ⟪e, e⟫ ≤ ⟪e, p⟫ → 0 < wy := fun h => by
      have h1 : wy = (i - 1) * ⟪e, p⟫ - d * ⟪e, e⟫ + f * (S * ⟪g, g⟫) := by
        rw [hwy, e15', real_inner_comm e p, real_inner_comm e g, hS]
      have h2 : ⟪e, p⟫ ≤ S * X * ⟪g, g⟫ := by rw [mul_assoc, ← hX]; exact ang
      have h3 : 0 < f - ((1 - i) + d) * X := by
        have := mul_le_mul_of_nonneg_left X1.le (add_pos j0 d0).le
        linarith
      have h4 := mul_pos (mul_pos S0 G00) h3
      have h5 := mul_le_mul_of_nonneg_left h2 (add_pos j0 d0).le
      have h6 := mul_le_mul_of_nonneg_left h d0.le
      rw [h1]; linarith
    have key : 0 ≤ wy → (wy = 0 → 0 < v → False) → (wy = 0 → v < 0 → 0 ≤ wx + m / 2 * wt) → (wy = 0 → v = 0 → False) → 0 < wc := by
      intro y0 h1 h2 h3
      have s0 : 0 ≤ wx + m * wt := nonneg_of_mul_nonneg_right (le_trans y0 row7) H00
      have low : (wx + m * wt) * (1 - b * H0) ≤ a * wc := by
        have := mul_le_mul_of_nonneg_left row7 b0.le
        linarith
      have c0' : 0 ≤ wc := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg s0 (sub_pos.2 bH).le) low) a0
      refine c0'.lt_of_ne fun hc => ?_
      rw [← hc, mul_zero] at low
      have s1' : wx + m * wt = 0 := le_antisymm (nonpos_of_mul_nonpos_left low (sub_pos.2 bH)) s0
      have y1 : wy = 0 := by
        refine le_antisymm ?_ y0
        rw [s1', mul_zero] at row7
        exact row7
      rcases lt_trichotomy v 0 with hv | hv | hv
      · have h4 := h2 y1 hv
        have := mul_pos m0 wt0
        linarith
      · exact h3 y1 hv
      · exact h1 y1 hv
    rcases le_or_gt 0 v with hv | hv
    · -- the view along `e`, with the outline `5 4 6 2`
      have y0 : 0 < wy := by
        refine behind ?_
        obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + |N| := ⟨_, rfl⟩
        have M0 : 0 < M := hM ▸ by positivity
        have NM : 0 < N + M := by rw [hM]; linarith [neg_abs_le N]
        have R := quad_rows W hL ![1, 1, -1, -1, 1, 1, 1, -1, -1, 1] ((0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g)
          ((1 : ℝ) • p + (0 : ℝ) • e + M • g)
          (by
            intro n
            rw [val, val]
            fin_cases n
            all_goals simp only [Fin.reduceFinMk, Matrix.cons_val]
            · exact .inl (sg_pos (q0 _) (by linarith))
            · exact .inl (sg_pos (q0 _) (by linarith))
            · refine .inl (sg_pos (q0 _) ?_); have := div_pos m0 b0; linarith
            · exact .inr ⟨sg_zero (by ring), sg_pos (q0 _) (by linarith)⟩
            · exact .inl (sg_pos (q0 _) (by linarith))
            · exact .inl (sg_pos (q0 _) (by linarith [s10.trans s01]))
            · rcases hv.lt_or_eq with h | h
              · exact .inl (sg_pos (q0 _) (by linarith))
              · exact .inr ⟨sg_zero (by rw [← h]; ring), sg_pos (q0 _) (by linarith)⟩
            · refine .inl (sg_pos (q0 _) ?_); have := one_div_pos.2 b0; linarith
            · exact .inr ⟨sg_zero (by ring), sg_pos (q0 _) (by linarith)⟩
            · exact .inl (sg_pos (q0 _) (by linarith)))
          ![5, 4, 6, 2] (by decide) ![4, 9, 6, 1] ![3, 8, 7, 2] (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl)
          (by unfold StoppedWall.ringFaces; decide)
          (by
            change 0 < det3 (x 4 - x 5) (x 6 - x 5) _ * det3 (x 6 - x 5) (x 4 - x 5) (x 2 - x 5)
            have e45 : x 4 - x 5 = (-1 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g := by rw [hp, he]; module
            have e25 : x 2 - x 5 = ((1 - a) / a) • p + (-b / a) • e + (m / a) • g := by
              have h : x 2 - x 5 = (x 2 - x 3) - p := by rw [hp]; abel
              rw [h, eC]
              match_scalars <;> field_simp
            rw [e45, e65, e25, d3, d3]
            have m1 : 0 < a + b - 1 - m := by
              have := mul_le_mul_of_nonneg_left s11.le b0.le
              linarith
            have h := mul_pos (div_pos m1 a0) D2
            have e1 : (a + b - 1 - m) / a = -((1 - a) / a + -b / a + m / a) := by field_simp; ring
            rw [e1] at h
            linear_combination h)
        have r := R 0 (by decide) 1 (by decide) 5 4 rfl rfl
        have e54 : x 5 - x 4 = p - e := by rw [hp, he]; abel
        have eu : (0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g = e := by module
        rw [e54, eu, inner_sub_right] at r
        linarith
      exact ⟨key y0.le (fun h _ => y0.ne' h) (fun h _ => absurd h y0.ne') (fun h _ => y0.ne' h), wt0, y0.le,
        fun h => absurd h y0.ne'⟩
    · -- the pentagon `1 2 5 4 6` next to the view along `e`
      have peak : ∀ M : ℝ, 0 < M → ¬ (wy < 0 ∨ wy = 0 ∧ wx + M * wt < 0) := by
        intro M M0 bad
        have far : ⟪e, p⟫ < ⟪e, e⟫ := by
          refine not_le.1 fun h => ?_
          have := behind h
          rcases bad with h | ⟨h, -⟩
          · exact lt_asymm h this
          · exact this.ne' h
        have gp : ⟪e, p⟫ < ⟪e, g⟫ := by
          refine lt_of_le_of_lt ang ?_
          rw [hX, hS, ← mul_assoc]
          exact mul_lt_mul_of_pos_right (by simpa using mul_lt_mul_of_pos_left X1 S0) G00
        obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun ε => ε • p + (1 : ℝ) • e + (ε * M) • g := ⟨_, rfl⟩
        have w0 : w 0 = e := by simp [hw]
        have cw : Continuous w := by rw [hw]; fun_prop
        have ev0 : ∀ φ : ℝ → ℝ, Continuous φ → 0 < φ 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < φ ε := fun φ cφ h =>
          (cφ.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
        have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n, 0 < (![1, 1, -1, -1, 1, 1, -1, -1, -1, 1] : Fin 10 → ℝ) n * ⟪F U V n, w ε⟫ := by
          refine eventually_all.2 fun n => ?_
          have go : ∀ φ : ℝ → ℝ, Continuous φ → 0 < φ 0 →
              (∀ ε, (![1, 1, -1, -1, 1, 1, -1, -1, -1, 1] : Fin 10 → ℝ) n * ⟪F U V n, w ε⟫ = q n * φ ε) →
              ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (![1, 1, -1, -1, 1, 1, -1, -1, -1, 1] : Fin 10 → ℝ) n * ⟪F U V n, w ε⟫ :=
            fun φ cφ h eq => (ev0 φ cφ h).mono fun ε h' => by rw [eq]; exact mul_pos (q0 n) h'
          have lin : ∀ ε : ℝ, ∀ c : ℝ, 0 < ε → 0 < c → 0 < ε * c := fun _ _ h1 h2 => mul_pos h1 h2
          fin_cases n
          · refine go (fun ε => ε + s1 * G + ε * M * G) (by fun_prop) (by simpa using t0) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine go (fun ε => ε + E + ε * M * K) (by fun_prop) (by simpa using E0) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine go (fun ε => m / b + ε * M) (by fun_prop) (by simpa using div_pos m0 b0) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun ε (h : 0 < ε) => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]
            exact sg_pos (q0 _) (by linarith [mul_pos h M0])
          · refine go (fun ε => ε + 1 + ε * M * F') (by fun_prop) (by simp) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine go (fun ε => H * ε + s0 + ε * M) (by fun_prop) (by simpa using s10.trans s01) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine go (fun ε => -(N * ε + v + ε * M)) (by fun_prop) (by simpa using hv) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine go (fun ε => ε + 1 / b) (by fun_prop) (by simpa using b0) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
          · refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun ε (h : 0 < ε) => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]
            exact sg_pos (q0 _) (by linarith)
          · refine go (fun ε => I * ε + 1 + ε * M) (by fun_prop) (by simp) fun ε => ?_
            simp only [hw, Fin.reduceFinMk]; rw [val]; simp only [Matrix.cons_val]; ring
        have low : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪x 1 - x 5, w ε⟫ < 0 := by
          have h : ∀ ε, ⟪x 1 - x 5, w ε⟫ = wy + ε * (wx + M * wt) := fun ε => by
            simp only [hw, inner_add_right, real_inner_smul_right]; rw [← hwx, ← hwy, ← hwt]; ring
          rcases bad with h1 | ⟨h1, h2⟩
          · refine (ev0 (fun ε => -(wy + ε * (wx + M * wt))) (by fun_prop) (by simpa using h1)).mono fun ε h' => ?_
            rw [h]; linarith
          · refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun ε (h' : 0 < ε) => ?_
            rw [h, h1]; linarith [mul_neg_of_pos_of_neg h' h2]
        have up : ∀ z : ℝ³, ⟪e, p⟫ < ⟪e, z⟫ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪p, w ε⟫ < ⟪z, w ε⟫ := fun z h => by
          have c : Continuous fun ε => ⟪z, w ε⟫ - ⟪p, w ε⟫ := by fun_prop
          refine (ev0 _ c ?_).mono fun ε h' => sub_pos.1 h'
          rw [w0, real_inner_comm e z, real_inner_comm e p]; exact sub_pos.2 h
        -- the crossing
        have T0 : 0 < a - 1 + b - m := by
          have := mul_le_mul_of_nonneg_left s11.le b0.le
          linarith
        have e21 : x 2 - x 1 = (1 / a - i) • p + (d - b / a) • e + (m / a - f) • g := by
          have h : x 2 - x 1 = (x 2 - x 3) - ((x 1 - x 5) + p) := by rw [hp]; abel
          rw [h, eC, e15]
          match_scalars <;> field_simp <;> ring
        have e51 : x 5 - x 1 = (1 - i) • p + d • e + (-f) • g := by
          have h : x 5 - x 1 = -(x 1 - x 5) := by abel
          rw [h, e15]; module
        have e41 : x 4 - x 1 = (-i) • p + (1 + d) • e + (-f) • g := by
          have h : x 4 - x 1 = e - ((x 1 - x 5) + p) := by rw [hp, he]; abel
          rw [h, e15]; module
        have e61 : x 6 - x 1 = (-i) • p + d • e + (1 - f) • g := by
          have h : x 6 - x 1 = g - ((x 1 - x 5) + p) := by rw [hp, hg]; abel
          rw [h, e15]; module
        have d1 : det3 (x 2 - x 1) (x 5 - x 1) e = (m * (1 - i) - f * (a - 1)) / a * det3 p e g := by
          have eu : e = (0 : ℝ) • p + (1 : ℝ) • e + (0 : ℝ) • g := by module
          conv_lhs => arg 3; rw [eu]
          rw [e21, e51, d3]; congr 1; field_simp; ring
        have d2 : PentagonOutline.vol (x 1) (x 2) (x 4) (x 6) = -(((i + f - d - 1) + i * (a - 1 + b - m)) / a) * det3 p e g := by
          unfold PentagonOutline.vol
          rw [e21, e41, e61, d3]; congr 1; field_simp; ring
        have front : 0 < -(det3 (x 2 - x 1) (x 5 - x 1) (w 0) * PentagonOutline.vol (x 1) (x 2) (x 4) (x 6)) := by
          rw [w0, d1, d2]
          have h1 : 0 < (m * (1 - i) - f * (a - 1)) / a := div_pos (sub_pos.2 u) a0
          have h2 : 0 < ((i + f - d - 1) + i * (a - 1 + b - m)) / a := div_pos (add_pos (by linarith) (mul_pos i0 T0)) a0
          have := mul_pos (mul_pos h1 h2) D2
          linear_combination this
        have crossing : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < -(det3 (x 2 - x 1) (x 5 - x 1) (w ε) * PentagonOutline.vol (x 1) (x 2) (x 4) (x 6)) := by
          refine ev0 _ ?_ front
          have c : Continuous fun z : ℝ³ => det3 (x 2 - x 1) (x 5 - x 1) z := by unfold det3; fun_prop
          exact ((c.comp cw).mul continuous_const).neg
        obtain ⟨ε, ⟨⟨⟨pε, lε⟩, uE⟩, uQ⟩, cε⟩ := ((((pos.and low).and (up e far)).and (up g gp)).and crossing).exists
        have ho : HasOutline x (w ε) ![1, 2, 5, 4, 6] :=
          outline_sg W _ pε ![1, 2, 5, 4, 6] ![1, 1, 4, 9, 5] ![6, 2, 3, 8, 6] (by intro j; fin_cases j <;> rfl)
            (by intro j; fin_cases j <;> rfl) (by unfold StoppedWall.ringFaces; decide)
        have hr : Function.Injective (![1, 2, 5, 4, 6] : Fin 5 → Fin 7) := by decide
        -- the pentagonal inequalities
        obtain ⟨l, hl⟩ : ∃ l, l = (i + f - d - 1) / (a - 1 + b - m) := ⟨_, rfl⟩
        have l0 : 0 < l := hl ▸ div_pos (by linarith) T0
        have lT : l * (a - 1 + b - m) = i + f - d - 1 := by rw [hl, div_mul_cancel₀ _ T0.ne']
        obtain ⟨de, hde⟩ : ∃ z, z = d + b * l := ⟨_, rfl⟩
        have de0 : 0 < de := hde ▸ add_pos d0 (mul_pos b0 l0)
        have rel : ((i + l) / de) • x (![1, 2, 5, 4, 6] 2) + ((f + m * l) / de) • x (![1, 2, 5, 4, 6] 4) =
            (1 / de) • x (![1, 2, 5, 4, 6] 0) + (a * l / de) • x (![1, 2, 5, 4, 6] 1) + x (![1, 2, 5, 4, 6] 3) := by
          change ((i + l) / de) • x 5 + ((f + m * l) / de) • x 6 = (1 / de) • x 1 + (a * l / de) • x 2 + x 4
          have f1 : x 1 = x 3 + (((i - 1) • p + (-d) • e + f • g) + p) := by rw [← e15, hp]; abel
          have f2 : x 2 = x 3 + a⁻¹ • (p - b • e + m • g) := by rw [← eC]; abel
          have f4 : x 4 = x 3 + e := by rw [he]; abel
          have f5 : x 5 = x 3 + p := by rw [hp]; abel
          have f6 : x 6 = x 3 + g := by rw [hg]; abel
          rw [f1, f2, f4, f5, f6]
          have l1 := de0.ne'
          have a1' := a0.ne'
          match_scalars <;> field_simp <;> (try rw [hde]) <;> (first | linear_combination -lT | linear_combination lT | ring1)
        have P := pentagonalOutlineInequalities 7 x ![1, 2, 5, 4, 6] (1 / de) (a * l / de) ((i + l) / de) ((f + m * l) / de)
          hr (div_nonneg zero_le_one de0.le) (div_nonneg (mul_pos a0 l0).le de0.le)
          (by
            have h : i + l + (f + m * l) = de + 1 + a * l := by rw [hde]; linear_combination -lT
            field_simp; linear_combination h) rel hL
        have inO : 0 < ⟪w ε, x 1 - x 2⟫ := by
          refine (P _ (.inl rfl)).1 (w ε) ⟨ho, ?_⟩
          obtain ⟨s, hs⟩ := PentagonOutline.turns_of_outline (by decide) hr ho
          have A := PentagonOutline.areas hr hs
          refine PentagonOutline.crossing (s := s) (A 0 1 3 (by decide) (by decide)) (A 0 3 4 (by decide) (by decide))
            (A 0 1 4 (by decide) (by decide)) (A 1 3 4 (by decide) (by decide)) ?_
          have h1 : 0 < s * det3 (x 2 - x 1) (x 5 - x 1) (w ε) := A 0 1 2 (by decide) (by decide)
          change s * PentagonOutline.vol (x 1) (x 2) (x 4) (x 6) < 0
          refine neg_of_mul_neg_right (a := det3 (x 2 - x 1) (x 5 - x 1) (w ε) ^ 2) ?_ (sq_nonneg _)
          have h2 := mul_neg_of_pos_of_neg h1 (neg_pos.1 cε)
          linarith
        have BP : ⟪x 1, w ε⟫ < ⟪x 5, w ε⟫ := by rwa [inner_sub_left, sub_neg] at lε
        have CB : ⟪x 2, w ε⟫ < ⟪x 1, w ε⟫ := by
          rwa [real_inner_comm, inner_sub_left, sub_pos] at inO
        have shift : ∀ {j : Fin 7} {z : ℝ³}, x j = x 3 + z → ⟪x j, w ε⟫ = ⟪x 3, w ε⟫ + ⟪z, w ε⟫ := fun h => by
          rw [h, inner_add_left]
        have f4 : x 4 = x 3 + e := by rw [he]; abel
        have f5 : x 5 = x 3 + p := by rw [hp]; abel
        have f6 : x 6 = x 3 + g := by rw [hg]; abel
        have PE : ⟪x 5, w ε⟫ < ⟪x 4, w ε⟫ := by rw [shift f4, shift f5]; linarith
        have PQ : ⟪x 5, w ε⟫ < ⟪x 6, w ε⟫ := by rw [shift f6, shift f5]; linarith
        refine hL (LeverPentagon.locallyRupert_of_outline (by decide) hr ho 3 fun j j1 j2 => ?_)
        fin_cases j
        · exact .inl (show ⟪x 1, w ε⟫ < ⟪x 6, w ε⟫ from BP.trans PQ)
        · exact .inr (show ⟪x 2, w ε⟫ < ⟪x 5, w ε⟫ from CB.trans BP)
        · exact .inr (show ⟪x 5, w ε⟫ < ⟪x 4, w ε⟫ from PE)
        · exact absurd rfl j1
        · exact absurd rfl j2
      have y0 : 0 ≤ wy := by
        refine not_lt.1 fun h => peak 1 one_pos (.inl h)
      refine ⟨key y0 (fun _ h => lt_asymm h hv) (fun h _ => ?_) (fun _ h => hv.ne h), wt0, y0, fun h => ?_⟩
      · exact not_lt.1 fun h' => peak (m / 2) (half_pos m0) (.inr ⟨h, h'⟩)
      · refine not_lt.1 fun h' => peak (-wx / 2 / wt) (div_pos (half_pos (neg_pos.2 h')) wt0) (.inr ⟨h, ?_⟩)
        rw [div_mul_cancel₀ _ wt0.ne']
        linarith

/-- **The case `k > J m`.** A bipyramid over a pentagon in nine numbers with `b J + c ≥ 1` and `k > J m` is locally Rupert.

Why: by `apex_rows` the vector `x 1 - x 5` rises from `3` to `2`, and by `StoppedWall.ring_rows` it rises from `2` to `3`. -/
private theorem isLocallyRupert_of_km (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (u : f * (a - 1) < m * (1 - i)) (fim : i * m ≤ f) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c)
    (s01 : s1 < s0) (s0' : s0 < 1) (H1 : H < 1) (bJ : 1 ≤ b * J + c) (km : J * m < k) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨G, E, K, N, v, F', I, C⟩ := coords W Lb
  obtain ⟨h0, -⟩ := apex_rows W Lb C a1 u fim wide bal Jc s01 s0' H1 hL
  obtain ⟨-, -, -, k0, i0, -, -, -⟩ := W.pos
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : 0 < 1 - i := sub_pos.2 (W.iJ.trans W.J1)
  have La : 0 < (1 - J) * f - (1 - i) * k := by
    rw [← Lb.es]
    exact mul_pos Lb.s10 (add_pos (mul_pos W.c0 i1) (mul_pos W.d0 (sub_pos.2 W.J1)))
  have fd : (1 - i) * (1 - c - k) < J * (f - d) := by
    have h1 := mul_lt_mul_of_pos_left (show 1 - c - k < J by linarith) i1
    have h2 := mul_lt_mul_of_pos_left (show 1 - i < f - d by linarith) J0
    linarith
  have hU : ∀ n, ⟪U n, x 1 - x 5⟫ ≤ 0 := by
    intro n
    fin_cases n
    exacts [(on W.a0 1 5 (by decide) (by decide)).le, (on W.a1 1 5 (by decide) (by decide)).le, (off W.a2 1 5 (by decide) (by decide)).le,
      (off W.a3 1 5 (by decide) (by decide)).le, (off W.a4 1 5 (by decide) (by decide)).le]
  have h := (StoppedWall.ring_rows W La km Jc bJ fd hL hU fun n => (StoppedWall.apices_v W fd n).le).1
  have e : x 3 - x 2 = -(x 2 - x 3) := by abel
  rw [e, inner_neg_right] at h
  linarith

/-- `isLocallyRupert_of_km` for every metric. -/
theorem of_km (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (u : f * (a - 1) < m * (1 - i)) (fim : i * m ≤ f) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c)
    (s01 : s1 < s0) (s0' : s0 < 1) (H1 : H < 1) (bJ : 1 ≤ b * J + c) (km : J * m < k) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun j => A (x j)) :=
  isLocallyRupert_of_km (W.map A) Lb a1 u fim wide bal Jc s01 s0' H1 bJ km

/-- The vertices of a ring solid are different. -/
private theorem injective (W : Ring x U V a b m i d f J c k) : Function.Injective x := by
  have ne : ∀ n : Fin 10, ∀ j l : Fin 7, j ∉ StoppedWall.ringFaces n → l ∈ StoppedWall.ringFaces n → x j ≠ x l := by
    intro n j l hj hl h
    have hn : IsOuterNormal x (StoppedWall.ringFaces n) (F U V n) := by
      fin_cases n
      exacts [W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4]
    have := off hn j l hj hl
    rw [h, sub_self, inner_zero_right] at this
    exact lt_irrefl _ this
  have sep : ∀ j l : Fin 7, j ≠ l → ∃ n : Fin 10, j ∉ StoppedWall.ringFaces n ∧ l ∈ StoppedWall.ringFaces n := by
    unfold StoppedWall.ringFaces; decide
  intro j l h
  by_contra hjl
  obtain ⟨n, hj, hl⟩ := sep j l hjl
  exact ne n j l hj hl h

/-- The disjunction `TwoPeaksAtAnEdge` does not change if a number is added to all heights. -/
private theorem peaks_shift (p q b c d e t : ℝ) : TwoPeaksAtAnEdge (p + t) (q + t) (b + t) (c + t) (d + t) (e + t) ↔ TwoPeaksAtAnEdge p q b c d e := by
  unfold TwoPeaksAtAnEdge
  simp only [add_le_add_iff_right]

/-- **The case `k ≤ J m`.** A bipyramid over a pentagon in nine numbers with `b J + c > 1`, `k ≤ J m` and
`m - a f ≤ (1 - a i) k / J` is locally Rupert.

Why: the theorems about a pentagon along the apex edge give two peaks at the edge `15`. Two of the four cases contradict `apex_rows`,
one is a computation with numbers, and in the last one the view next to `-p + e / H - (k / J) g`, where `H = E / (1 + K k / J)`, gives
a row against it. -/
private theorem isLocallyRupert_of_mk (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (u : f * (a - 1) < m * (1 - i)) (fim : i * m ≤ f) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c)
    (s01 : s1 < s0) (s0' : s0 < 1) (H1 : H < 1) (bJ : 1 < b * J + c) (km : k ≤ J * m) (ten : m - a * f ≤ (1 - a * i) * (k / J)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hL
  obtain ⟨G, E, K, N, v, F', I, C⟩ := coords W Lb
  obtain ⟨h0, t0, y0, yx, row7⟩ := apex_rows W Lb C a1 u fim wide bal Jc s01 s0' H1 hL
  obtain ⟨E0, KG, Et, EK⟩ := tip W C u
  have L' := Lb
  obtain ⟨e1, e2, es, s10, mb, v1, K0⟩ := L'
  obtain ⟨a0, b0, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J1 := W.J1
  have iJ := W.iJ
  have J0 : 0 < J := i0.trans iJ
  have i1 : i < 1 := iJ.trans J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have G0 := C.G0
  have G1 := C.G1
  have C1 := C.C1
  have B1 := C.B1
  have C6 := C.C6
  have B6 := C.B6
  have f0 : 0 < f := pos_of_mul_pos_right (lt_trans (mul_pos d0 m0) (sub_pos.1 L0)) b0.le
  have s11 : s1 < 1 := s01.trans s0'
  have F0 : F' ≤ 0 := nonpos_of_mul_nonpos_right (a := k) (by linarith [C.hF]) k0
  have I1 : I < 1 := lt_of_mul_lt_mul_left (a := J) (by linarith [C.hI]) J0.le
  obtain ⟨q, q0, val⟩ := C.val
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = x 6 - x 3 := ⟨_, rfl⟩
  rw [← hp, ← he, ← hg] at val Δ
  rw [← hg] at t0
  rw [← he] at y0 yx row7
  rw [← hp] at yx row7
  rw [← hg] at row7
  have D2 : 0 < det3 p e g * det3 p e g := mul_self_pos.2 Δ
  have eC : x 2 - x 3 = a⁻¹ • (p - b • e + m • g) := by
    rw [eq_inv_smul_iff₀ a0.ne']
    have h := W.hm
    rw [← hp, ← he, ← hg] at h
    rw [h]; module
  have e15 : x 1 - x 5 = (i - 1) • p + (-d) • e + f • g := by
    have h := W.hB
    rw [← hp, ← he, ← hg] at h
    have h2 : x 1 - x 5 = (x 1 - x 3) - p := by rw [hp]; abel
    rw [h2, h]; module
  -- the three conditions of `PentagonAlongAnApexEdge.Faces`
  have six : ⟪U 4, x 2 - x 3⟫ < 0 := by
    have h : ⟪U 4, x 2 - x 3⟫ = a⁻¹ * (q 4 * (1 + -b + m * F')) := by
      have h' : ⟪U 4, (1 : ℝ) • p + (-b) • e + m • g⟫ = q 4 * (1 + -b + m * F') := val 1 (-b) m 4
      rw [eC, real_inner_smul_right, ← h']
      congr 2; module
    rw [h]
    refine mul_neg_of_pos_of_neg (inv_pos.2 a0) (mul_neg_of_pos_of_neg (q0 4) ?_)
    refine neg_of_mul_neg_right (a := k) ?_ k0.le
    have e : k * (1 + -b + m * F') = k * (1 - b) + m * (1 - J - c) := by linear_combination m * C.hF
    rw [e]
    rcases le_or_gt 1 b with hb | hb
    · have h1 := mul_nonpos_of_nonneg_of_nonpos k0.le (sub_nonpos.2 hb)
      rcases hb.lt_or_eq with h2 | h2
      · have := mul_neg_of_pos_of_neg k0 (sub_neg.2 h2)
        have := mul_nonpos_of_nonneg_of_nonpos m0.le (show 1 - J - c ≤ 0 by linarith)
        linarith
      · rw [← h2, one_mul] at bJ
        have := mul_neg_of_pos_of_neg m0 (show 1 - J - c < 0 by linarith)
        rw [← h2]; linarith
    · have h1 := mul_le_mul_of_nonneg_right km (sub_pos.2 hb).le
      have h2 := mul_neg_of_pos_of_neg m0 (show 1 - b * J - c < 0 by linarith)
      linarith
  have v4 : 0 < ⟪V 4, x 1 - x 5⟫ := by
    have h : ⟪V 4, (i - 1) • p + (-d) • e + f • g⟫ = q 9 * (I * (i - 1) + -d + f) := val (i - 1) (-d) f 9
    rw [e15, h]
    refine mul_pos (q0 9) ?_
    have := mul_lt_mul_of_pos_left I1 j0
    linarith
  have Fc : PentagonAlongAnApexEdge.Faces x U V a b m i d f J c k :=
    { a0 := W.a0, a1 := W.a1, a2 := W.a2, a3 := W.a3, a4 := W.a4, b0 := W.b0, b1 := W.b1, b2 := W.b2, b3 := W.b3, b4 := W.b4
      hm := W.hm, hA := W.hA, hB := W.hB, c0 := W.c0, d0 := W.d0, iJ := W.iJ.le, J1 := W.J1, km := km, six := six, v4 := v4 }
  obtain ⟨two, cl⟩ := Fc.edge hL (injective W)
  obtain ⟨r1, r2, r3⟩ := Fc.rows hL cl
  obtain ⟨wx, hwx⟩ : ∃ z, z = ⟪x 1 - x 5, p⟫ := ⟨_, rfl⟩
  obtain ⟨wy, hwy⟩ : ∃ z, z = ⟪x 1 - x 5, e⟫ := ⟨_, rfl⟩
  obtain ⟨wt, hwt⟩ : ∃ z, z = ⟪x 1 - x 5, g⟫ := ⟨_, rfl⟩
  obtain ⟨wc, hwc⟩ : ∃ z, z = ⟪x 1 - x 5, x 2 - x 3⟫ := ⟨_, rfl⟩
  rw [← hwc] at h0
  rw [← hwt] at t0 row7
  rw [← hwy] at y0 yx row7
  rw [← hwx] at yx row7
  have ac : a * wc = wx - b * wy + m * wt := by
    rw [hwc, eC, real_inner_smul_right, mul_inv_cancel_left₀ a0.ne']
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
    rw [hwx, hwy, hwt]
  have wev : ∀ α β γ : ℝ, ⟪x 1 - x 5, α • p + β • e + γ • g⟫ = α * wx + β * wy + γ * wt := fun α β γ => by
    simp only [inner_add_right, real_inner_smul_right]; rw [hwx, hwy, hwt]
  have eA : x 0 - x 3 = J • p + c • e + k • g := by rw [hp, he, hg]; exact W.hA
  have eB : x 1 - x 3 = i • p + (-d) • e + f • g := by
    have h : x 1 - x 3 = (x 1 - x 5) + p := by rw [hp]; abel
    rw [h, e15]; module
  obtain ⟨wA, hwA⟩ : ∃ z, z = ⟪x 1 - x 5, x 0 - x 3⟫ := ⟨_, rfl⟩
  obtain ⟨wB, hwB⟩ : ∃ z, z = ⟪x 1 - x 5, x 1 - x 3⟫ := ⟨_, rfl⟩
  have vA : wA = J * wx + c * wy + k * wt := by rw [hwA, eA, wev]
  have vB : wB = i * wx + -d * wy + f * wt := by rw [hwB, eB, wev]
  -- the three rows of `PentagonAlongAnApexEdge`
  have neg : ∀ s t : ℝ³, ⟪x 5 - x 1, s - t⟫ = ⟪x 1 - x 5, t - s⟫ := fun s t => by
    rw [← neg_sub (x 1), ← neg_sub t, inner_neg_neg]
  have xh : wx ≤ wc := by
    have h : x 5 - x 2 = p - (x 2 - x 3) := by rw [hp]; abel
    have e : ⟪x 5 - x 1, x 5 - x 2⟫ = wc - wx := by
      rw [neg, show x 2 - x 5 = (x 2 - x 3) - p by rw [hp]; abel, inner_sub_right, hwc, hwx]
    linarith
  have xA : wx ≤ wA := by
    have e : ⟪x 5 - x 1, x 5 - x 0⟫ = wA - wx := by
      rw [neg, show x 0 - x 5 = (x 0 - x 3) - p by rw [hp]; abel, inner_sub_right, hwA, hwx]
    linarith
  have xB : wx < wB := by
    have h : x 1 - x 5 ≠ 0 := sub_ne_zero.2 ((injective W).ne (by decide))
    have e : wB - wx = ⟪x 1 - x 5, x 1 - x 5⟫ := by
      rw [hwB, hwx, ← inner_sub_right, show x 1 - x 3 - p = x 1 - x 5 by rw [hp]; abel]
    linarith [real_inner_self_pos.2 h]
  have two' : TwoPeaksAtAnEdge wx wB wc 0 wy wA := by
    refine (peaks_shift _ _ _ _ _ _ ⟪x 1 - x 5, x 3⟫).1 ?_
    have sh : ∀ j, ⟪x 1 - x 5, x j - x 3⟫ + ⟪x 1 - x 5, x 3⟫ = ⟪x 1 - x 5, x j⟫ := fun j => by
      rw [inner_sub_right, sub_add_cancel]
    have s5 : wx + ⟪x 1 - x 5, x 3⟫ = ⟪x 1 - x 5, x 5⟫ := by rw [hwx, hp]; exact sh 5
    have s4 : wy + ⟪x 1 - x 5, x 3⟫ = ⟪x 1 - x 5, x 4⟫ := by rw [hwy, he]; exact sh 4
    rw [s5, s4, hwB, hwc, hwA, sh, sh, sh, zero_add]
    exact two
  rcases two' with ⟨-, -, h⟩ | ⟨Bh, BA, -⟩ | ⟨-, y0', Ay, -⟩ | ⟨-, -, h, -⟩
  · -- `3` is at least as high as `2`
    rcases h with ⟨h, -⟩ | ⟨-, -, h⟩ <;> exact absurd h (not_le.2 h0)
  · -- `1` is not higher than `2` and `0`
    have ys : s1 * wt < wy := by
      have D0 : 0 < c * (1 - i) + d * (1 - J) := add_pos (mul_pos c0 j0) (mul_pos d0 (sub_pos.2 J1))
      refine sub_pos.1 (pos_of_mul_pos_right (a := c * (1 - i) + d * (1 - J)) ?_ D0.le)
      have h1 : (1 - i) * wx < f * wt - d * wy := by linarith
      have h2 : (f - k) * wt - (c + d) * wy ≤ (J - i) * wx := by linarith
      have h3 := mul_lt_mul_of_pos_left h1 (sub_pos.2 iJ)
      have h4 := mul_le_mul_of_nonneg_left h2 j0.le
      have e : (c * (1 - i) + d * (1 - J)) * (wy - s1 * wt) =
          (c * (1 - i) + d * (1 - J)) * wy - ((1 - J) * f - (1 - i) * k) * wt := by linear_combination -wt * es
      rw [e]; linarith
    have n0 : 0 < m - b * s1 := sub_pos.2 mb
    have h1 : (a - 1) * wc + b * wy ≤ m * wt := by linarith
    have h2 : s1 * ((a - 1) * wc) < (m - b * s1) * wy := by
      have h3 := mul_lt_mul_of_pos_left ys m0
      have h4 := mul_le_mul_of_nonneg_left h1 s10.le
      linarith
    have h3 : (1 + m * G - b * (s1 * G)) * wy ≤ s1 * G * (a * wc) := by
      have e : wx + m * wt = a * wc + b * wy := by linarith
      rw [e] at row7; linarith
    have h4 : 0 < 1 + m * G - b * (s1 * G) := by linarith [mul_pos n0 G0]
    have h5 : (a - 1) * (1 + (m - b * s1) * G) < (m - b * s1) * (G * a) := by
      refine lt_of_mul_lt_mul_right (a := s1 * wc) ?_ (mul_pos s10 h0).le
      have h6 := mul_lt_mul_of_pos_right h2 h4
      have h7 := mul_le_mul_of_nonneg_left h3 n0.le
      linarith
    have h6 := mul_lt_mul_of_pos_left G1 n0
    linarith
  · -- `4` is at least as high as `0`
    have lam0 : 0 < k / J := div_pos k0 J0
    obtain ⟨lam, hlam⟩ : ∃ l, l = k / J := ⟨_, rfl⟩
    rw [← hlam] at ten lam0
    have Jl : J * lam = k := by rw [hlam, mul_div_cancel₀ _ J0.ne']
    have K00 : 0 < K := by
      have h : (b * f - d * m) * K = b * (1 - i) - d * (a - 1) := by linear_combination d * C1 + b * B1
      exact pos_of_mul_pos_right (h ▸ K0) L0.le
    have Kl : 0 < 1 + K * lam := by linarith [mul_pos K00 lam0]
    obtain ⟨h, hh⟩ : ∃ z, z = E / (1 + K * lam) := ⟨_, rfl⟩
    have h00 : 0 < h := hh ▸ div_pos E0 Kl
    have eh : h * (1 + K * lam) = E := by rw [hh, div_mul_cancel₀ _ Kl.ne']
    have EKs : E < K * s1 := lt_of_mul_lt_mul_right (by linarith) G0.le
    have EK1 : E < K := EKs.trans (by simpa using mul_lt_mul_of_pos_left s11 K00)
    have E1 : E < 1 := Et.trans (lt_of_lt_of_le (mul_lt_mul_of_pos_right s11 G0) (by linarith))
    have h01 : h < 1 := by
      have := mul_nonneg h00.le (mul_pos K00 lam0).le
      linarith
    have below : ∀ z : ℝ, E * z < s1 * (1 + K * lam) → h * z < s1 := fun z hz => by
      refine lt_of_mul_lt_mul_right ?_ Kl.le
      have e : h * z * (1 + K * lam) = E * z := by rw [← eh]; ring
      linarith
    have ai : a * i < 1 := by
      have h1 := mul_le_mul_of_nonneg_left fim (sub_pos.2 a1).le
      have h2 : (a - 1) * i < 1 - i := lt_of_mul_lt_mul_right (a := m) (by linarith) m0.le
      linarith
    have N1 : N < 1 := by
      have h1 : (i * b - d) * (N - 1) = b * (1 - i - f) + d * (1 + m - a) := by
        linear_combination b * B6 - d * C6
      have h2 : b * (1 - i - f) + d * (1 + m - a) < 0 := by
        have h3 := mul_lt_mul_of_pos_left (show 1 + m - a < b * s1 by linarith) d0
        have h4 := mul_le_mul_of_nonneg_left s11.le (mul_pos d0 b0).le
        have h5 := mul_lt_mul_of_pos_left (show d < i + f - 1 by linarith) b0
        linarith
      exact sub_neg.1 (neg_of_mul_neg_right (h1 ▸ h2) (sub_pos.2 di).le)
    have vN : v * (1 + K * lam) ≤ E * (N + lam) := by
      have hE : E * (b * f - d * m) = m * (1 - i) - f * (a - 1) := by linear_combination f * C1 + m * B1
      have hK : K * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination d * C1 + b * B1
      have h1 : (b * f - d * m) * (v - N * E) = (a * f - m) * (N - 1) := by
        linear_combination -f * C6 + m * B6 - N * hE
      have h2 : (b * f - d * m) * (K * v - E) = (1 - a * i) * (N - 1) := by
        linear_combination v * hK - hE - (1 - i) * C6 + (a - 1) * B6
      have h3 : (b * f - d * m) * (v * (1 + K * lam) - E * (N + lam)) = (N - 1) * (a * f - m + lam * (1 - a * i)) := by
        linear_combination h1 + lam * h2
      have h4 : (N - 1) * (a * f - m + lam * (1 - a * i)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 N1).le (by linarith)
      exact sub_nonpos.1 (nonpos_of_mul_nonpos_right (h3 ▸ h4) L0)
    have bE : b * E < 1 + K * lam := by
      have h1 : K * (f - i * m) < 1 - a * i := by
        have hK : K * (b * f - d * m) = b * (1 - i) - d * (a - 1) := by linear_combination d * C1 + b * B1
        have h2 : (b * f - d * m) * (1 - a * i - K * (f - i * m)) = (i * b - d) * (m * (1 - i) - f * (a - 1)) := by
          linear_combination -(f - i * m) * hK
        have h3 := mul_pos (sub_pos.2 di) (sub_pos.2 u)
        exact sub_pos.1 (pos_of_mul_pos_right (h2 ▸ h3) L0.le)
      have h2 : K * (m - lam) < a := by
        refine lt_of_mul_lt_mul_right (a := 1 - a * i) ?_ (sub_pos.2 ai).le
        have h3 := mul_le_mul_of_nonneg_left (show (m - lam) * (1 - a * i) ≤ a * (f - i * m) by linarith) K00.le
        have h4 := mul_lt_mul_of_pos_left h1 a0
        linarith
      linarith
    have row : wy ≤ h * (wx + lam * wt) := by
      have e35 : x 3 - x 5 = (-1 : ℝ) • p + (0 : ℝ) • e + (0 : ℝ) • g := by rw [hp]; module
      have e65 : x 6 - x 5 = (-1 : ℝ) • p + (0 : ℝ) • e + (1 : ℝ) • g := by rw [hp, hg]; module
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + |N| := ⟨_, rfl⟩
      have M0 : 0 < M := hM ▸ by positivity
      have NM : 0 < N + M := by rw [hM]; linarith [neg_abs_le N]
      have R := quad_rows W hL ![1, -1, -1, 1, 1, 1, -1, -1, 1, 1] ((-h) • p + (1 : ℝ) • e + (-(lam * h)) • g)
        ((-1 : ℝ) • p + (0 : ℝ) • e + (-M) • g)
        (by
          intro n
          rw [val, val]
          have l0 : 0 < lam * h := mul_pos lam0 h00
          have z1 : -h + 1 * E + -(lam * h) * K = 0 := by linear_combination -eh
          have h1 : 0 < -h + 1 * (s1 * G) + -(lam * h) * G := by
            have h2 : h * (1 + lam * G) < s1 * G := by
              refine lt_of_mul_lt_mul_right ?_ Kl.le
              have e : h * (1 + lam * G) * (1 + K * lam) = E + lam * (E * G) := by rw [← eh]; ring
              have := mul_lt_mul_of_pos_left EK lam0
              linarith
            linarith
          have h2 : -(m / b) * 1 + -(-(lam * h)) < 0 := by
            have h3 : h * lam < s1 := by
              refine below lam ?_
              have := mul_lt_mul_of_pos_right EKs lam0
              linarith
            have h4 : s1 < m / b := (lt_div_iff₀ b0).2 (by linarith)
            linarith
          have h3 : 0 < -(-(lam * h)) := by rw [neg_neg]; exact l0
          have h4 : 0 < -h + 1 + -(lam * h) * F' := by
            have := mul_nonpos_of_nonneg_of_nonpos l0.le F0
            linarith
          have h5 : 0 < H * -h + s0 * 1 + -(lam * h) := by
            have h6 : h * (H + lam) < s1 := by
              refine below _ ?_
              have h7 := mul_lt_mul_of_pos_left H1 E0
              have h8 := mul_lt_mul_of_pos_right EKs lam0
              have h9 : E < s1 := Et.trans (by simpa using mul_lt_mul_of_pos_left G1 s10)
              linarith
            linarith
          have h6 : N * -h + v * 1 + -(lam * h) ≤ 0 := by
            have h7 : (v - h * (N + lam)) * (1 + K * lam) ≤ 0 := by
              have e : (v - h * (N + lam)) * (1 + K * lam) = v * (1 + K * lam) - E * (N + lam) := by rw [← eh]; ring
              rw [e]; linarith
            have := nonpos_of_mul_nonpos_left h7 Kl
            linarith
          have h7 : -(-h) - 1 / b < 0 := by
            rw [neg_neg]
            refine sub_neg.2 ((lt_div_iff₀ b0).2 ?_)
            refine lt_of_mul_lt_mul_right ?_ Kl.le
            have e : h * b * (1 + K * lam) = b * E := by rw [← eh]; ring
            linarith
          have h8 : 0 < -(-h) := by rw [neg_neg]; exact h00
          have h9 : 0 < I * -h + 1 + -(lam * h) := by
            have h10 : h * (1 + lam) < 1 := by
              refine lt_of_mul_lt_mul_right ?_ Kl.le
              have e : h * (1 + lam) * (1 + K * lam) = E + lam * E := by rw [← eh]; ring
              have := mul_lt_mul_of_pos_left EK1 lam0
              linarith
            have h11 := mul_lt_mul_of_pos_left I1 h00
            linarith
          fin_cases n
          all_goals simp only [Fin.reduceFinMk, Matrix.cons_val]
          · exact .inl (sg_pos (q0 _) (by linarith only [h1]))
          · exact .inr ⟨sg_zero z1, sg_pos (q0 _) (by linarith only [mul_pos M0 K00])⟩
          · exact .inl (sg_pos (q0 _) (by linarith only [h2]))
          · exact .inl (sg_pos (q0 _) (by linarith only [h3]))
          · exact .inl (sg_pos (q0 _) (by linarith only [h4]))
          · exact .inl (sg_pos (q0 _) (by linarith only [h5]))
          · rcases h6.lt_or_eq with h | h
            · exact .inl (sg_pos (q0 _) (by linarith only [h]))
            · exact .inr ⟨sg_zero h, sg_pos (q0 _) (by linarith only [NM])⟩
          · exact .inl (sg_pos (q0 _) (by linarith only [h7]))
          · exact .inl (sg_pos (q0 _) (by linarith only [h8]))
          · exact .inl (sg_pos (q0 _) (by linarith only [h9])))
        ![5, 3, 6, 1] (by decide) ![3, 8, 5, 0] ![2, 7, 6, 1] (by intro j; fin_cases j <;> rfl) (by intro j; fin_cases j <;> rfl)
        (by unfold StoppedWall.ringFaces; decide)
        (by
          change 0 < det3 (x 3 - x 5) (x 6 - x 5) _ * det3 (x 6 - x 5) (x 3 - x 5) (x 1 - x 5)
          rw [e35, e65, e15, d3, d3]
          have : 0 < d * (det3 p e g * det3 p e g) := mul_pos d0 D2
          linear_combination this)
      have r := R 0 (by decide) 3 (by decide) 5 1 rfl rfl
      have e : x 5 - x 1 = -(x 1 - x 5) := by abel
      rw [e, inner_neg_right, real_inner_comm, wev] at r
      linarith
    rcases y0.lt_or_eq with hy | hy
    · have h1 : J * wy ≤ J * (h * (wx + lam * wt)) := mul_le_mul_of_nonneg_left row J0.le
      have h2 : h * wA ≤ h * wy := mul_le_mul_of_nonneg_left Ay h00.le
      have e : h * wA = J * (h * (wx + lam * wt)) + h * c * wy := by rw [vA, ← Jl]; ring
      have h3 : 0 < (J + h * (c - 1)) := by
        have h4 := mul_nonneg h00.le (show 0 ≤ J + c - 1 by linarith)
        have h5 := mul_pos J0 (sub_pos.2 h01)
        linarith
      have h4 := mul_pos h3 hy
      linarith
    · have h1 := mul_nonneg J0.le (yx hy.symm)
      have h2 := mul_pos k0 t0
      rw [← hy] at vA Ay
      linarith
  · exact absurd h (not_le.2 h0)

/-- `isLocallyRupert_of_mk` for every metric. -/
theorem of_mk (W : Ring x U V a b m i d f J c k) (Lb : ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1) (a1 : 1 < a)
    (u : f * (a - 1) < m * (1 - i)) (fim : i * m ≤ f) (wide : m - b * s1 < a - 1) (bal : d + 1 < i + f) (Jc : 1 ≤ J + c)
    (s01 : s1 < s0) (s0' : s0 < 1) (H1 : H < 1) (bJ : 1 < b * J + c) (km : k ≤ J * m) (ten : m - a * f ≤ (1 - a * i) * (k / J))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (x j)) :=
  isLocallyRupert_of_mk (W.map A) Lb a1 u fim wide bal Jc s01 s0' H1 bJ km ten

/-- The inequalities of `isLocallyRupert_of_mk` can hold together. For these numbers the ten faces are those of a solid: with
`p`, `e`, `g` the unit vectors and `x 3 = 0` the points are `(1/2, 7/4, 1/2)`, `(1/4, -1/4, 5/4)`, `(4/9, -26/9, 1)`, `0`, `e`, `p`, `g`. -/
example : ∃ a b m i d f J c k H s0 s1 : ℝ, ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 ∧ 1 < a ∧ f * (a - 1) < m * (1 - i) ∧
    i * m ≤ f ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ 1 ≤ J + c ∧ s1 < s0 ∧ s0 < 1 ∧ H < 1 ∧ 1 < b * J + c ∧ k ≤ J * m ∧
    m - a * f ≤ (1 - a * i) * (k / J) := by
  refine ⟨9/4, 13/2, 9/4, 1/4, 1/4, 5/4, 1/2, 7/4, 1/2, -5/9, 4/9, 4/23, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> norm_num

/-- The inequalities of `isLocallyRupert_of_km` can hold together. -/
example : ∃ a b m i d f J c k H s0 s1 : ℝ, ApexEdgeHeights.Numbers a b m i d f J c k H s0 s1 ∧ 1 < a ∧ f * (a - 1) < m * (1 - i) ∧
    i * m ≤ f ∧ m - b * s1 < a - 1 ∧ d + 1 < i + f ∧ 1 ≤ J + c ∧ s1 < s0 ∧ s0 < 1 ∧ H < 1 ∧ 1 ≤ b * J + c ∧ J * m < k := by
  refine ⟨3 / 2, 35 / 8, 7 / 4, 1 / 8, 15 / 8, 3, 1 / 2, 11 / 8, 1, -176 / 71, 64 / 71, 40 / 137, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num


/-- info: 'MinimalityExtra.ApexEdgeRows.of_km' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_km

/-- info: 'MinimalityExtra.ApexEdgeRows.of_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms of_mk

end MinimalityExtra.ApexEdgeRows
