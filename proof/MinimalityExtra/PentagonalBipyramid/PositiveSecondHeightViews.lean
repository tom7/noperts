module

public import MinimalityExtra
public import MinimalityExtra.TiltedViews
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne

@[expose] public section

/-!
# The letter of the face `126` positive: coordinates of the views

`vw x v` is the view `v 0 p + v 1 e + v 2 g`, `face` has the values of the ten faces on it, and `T` the turns of an outline. `row` turns an outline with
positive turns into a height test.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

noncomputable section

namespace MinimalityExtra.PositiveSecondHeight

open StoppedWall SweepThroughAFace PentagonalBipyramid MinimalityExtra.PairOfOutlines
open MinimalityExtra.PentagonOutline (turns_of_outline)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N : ℝ}

/-- The values of the ten faces on the view `v 0 p + v 1 e + v 2 g`, up to positive factors. -/
def face (R s1 G a b m J c k H s0 N : ℝ) (n : Fin 10) (v : Fin 3 → ℝ) : ℝ :=
  ![R * v 0 + s1 * v 1 + v 2, v 0 + (m * G + 1 - a) / b * v 1 + G * v 2, -(m / b) * v 1 - v 2, -v 2, v 0 + v 1 + (1 - J - c) / k * v 2,
    H * v 0 + s0 * v 1 + v 2, N * v 0 + (N + m - a) / b * v 1 + v 2, -v 0 - v 1 / b, -v 0, (1 - c - k) / J * v 0 + v 1 + v 2] n

def co (a b m i d f J c k : ℝ) (n : Fin 7) : Fin 3 → ℝ :=
  ![![J, c, k], ![i, -d, f], ![1 / a, -b / a, m / a], ![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] n

def d3 (p q s : Fin 3 → ℝ) : ℝ :=
  p 0 * (q 1 * s 2 - q 2 * s 1) - p 1 * (q 0 * s 2 - q 2 * s 0) + p 2 * (q 0 * s 1 - q 1 * s 0)

/-- The turn of the outline `r` at its corner `j`, seen along `v`, divided by the determinant of `p`, `e`, `g`. -/
def T (a b m i d f J c k : ℝ) {n : ℕ} (r : Fin (n + 3) → Fin 7) (j : Fin (n + 3)) (v : Fin 3 → ℝ) : ℝ :=
  d3 (fun l => co a b m i d f J c k (r (j + 1)) l - co a b m i d f J c k (r j) l)
    (fun l => co a b m i d f J c k (r (j + 2)) l - co a b m i d f J c k (r (j + 1)) l) v

def vw (x : Fin 7 → ℝ³) (v : Fin 3 → ℝ) : ℝ³ := view x (v 0) (v 1) (v 2)

private theorem coords (W : Ring x U V a b m i d f J c k) (n : Fin 7) :
    x n - x 3 = co a b m i d f J c k n 0 • (x 5 - x 3) + co a b m i d f J c k n 1 • (x 4 - x 3) + co a b m i d f J c k n 2 • (x 6 - x 3) := by
  have a0 := W.pos.1.ne'
  have h2 : x 2 - x 3 = (1 / a) • (x 5 - x 3) + (-b / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
    have e : (x 5 - x 3) + (-b) • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by
      conv_lhs => arg 1; arg 1; rw [W.hm]
      module
    have := congrArg (fun z => (1 / a) • z) e
    simp only [smul_add, smul_smul] at this
    rw [one_div_mul_cancel a0, one_smul] at this
    rw [← this]; congr 1; congr 1; congr 1; ring; congr 1; ring
  fin_cases n <;> simp [co]
  exacts [W.hA, by rw [W.hB]; module, by simpa only [one_div] using h2]

private theorem turn_eq (W : Ring x U V a b m i d f J c k) {n : ℕ} (r : Fin (n + 3) → Fin 7) (j : Fin (n + 3)) (v : Fin 3 → ℝ) :
    PairOfOutlines.turn x r j (vw x v) = T a b m i d f J c k r j v * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
  have s : ∀ q q' : Fin 7, x q - x q' = (x q - x 3) - (x q' - x 3) := fun q q' => (sub_sub_sub_cancel_right _ _ _).symm
  unfold turn T vw view
  rw [s (r (j + 1)), s (r (j + 2)) (r (j + 1)), coords W (r j), coords W (r (j + 1)), coords W (r (j + 2))]
  generalize x 5 - x 3 = p
  generalize x 4 - x 3 = e
  generalize x 6 - x 3 = g
  simp only [det3, d3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private theorem faces (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (n : Fin 10) :
    ∃ t : ℝ, 0 < t ∧ ∀ v, ⟪![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4] n, vw x v⟫ = t * face R s1 G a b m J c k H s0 N n v := by
  have h : ∀ (y : ℝ³) (F : ℝ → ℝ → ℝ → ℝ), (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪y, view x vp ve vg⟫ = t * F vp ve vg) →
      ∃ t : ℝ, 0 < t ∧ ∀ v : Fin 3 → ℝ, ⟪y, vw x v⟫ = t * F (v 0) (v 1) (v 2) := fun y F ⟨t, t0, e⟩ => ⟨t, t0, fun v => e _ _ _⟩
  fin_cases n
  exacts [h _ _ Vs.u0, h _ _ Vs.u1, h _ _ Vs.u2, h _ _ Vs.u3, h _ _ Vs.u4, h _ _ Vs.v0, h _ _ Vs.v1, h _ _ Vs.v2, h _ _ Vs.v3, h _ _ Vs.v4]

/-- **One row.** `w` is a view in the closed cell of the outline `r`, and the turns of `r` seen along `z` have the right signs. -/
theorem row (W : Ring x U V a b m i d f J c k) (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N)
    (hL : ¬ IsLocallyRupert (univ.image x)) {n : ℕ} (r : Fin (n + 3) → Fin 7) (inj : Function.Injective r) (vis hid : Fin (n + 3) → Fin 10)
    (comb : ∀ q, r q ∈ ringFaces (vis q) ∧ r q ∈ ringFaces (hid q) ∧ r (q + 1) ∈ ringFaces (vis q) ∧ r (q + 1) ∈ ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ ringFaces (vis q) ∨ j ∉ ringFaces (hid q))
    (w w1 z : Fin 3 → ℝ) (σ : ℝ) (j0 : Fin (n + 3))
    (hv : ∀ j, 0 < face R s1 G a b m J c k H s0 N (vis j) w ∨ face R s1 G a b m J c k H s0 N (vis j) w = 0 ∧ 0 < face R s1 G a b m J c k H s0 N (vis j) w1)
    (hh : ∀ j, face R s1 G a b m J c k H s0 N (hid j) w < 0 ∨ face R s1 G a b m J c k H s0 N (hid j) w = 0 ∧ face R s1 G a b m J c k H s0 N (hid j) w1 < 0)
    (t0 : 0 < σ * T a b m i d f J c k r j0 w) (tz : ∀ j, 0 ≤ σ * T a b m i d f J c k r j z) : 0 ≤ ⟪vw x w, vw x z⟫ := by
  have Δ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := W.pos.2.2.2.2.2.2.2
  obtain ⟨D, hD⟩ : ∃ D, det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) = D := ⟨_, rfl⟩
  rw [hD] at Δ
  have D2 : 0 < D * D := mul_self_pos.2 Δ
  refine (consecutiveCornersOfAnOutline 7 n x r inj hL (vw x z)).2 (vw x w) (mem_closure_iff.2 fun O oO uO => ?_)
  have O1 : IsOpen {u : ℝ³ | 0 < σ * D * PairOfOutlines.turn x r j0 u} := by
    refine isOpen_lt continuous_const ?_
    unfold turn det3
    fun_prop
  have u1 : 0 < σ * D * PairOfOutlines.turn x r j0 (vw x w) := by
    rw [turn_eq W, hD]
    have := mul_pos t0 D2
    linear_combination this
  choose t tp te using faces Vs
  let F : Fin 10 → ℝ³ := ![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4]
  let y : Fin ((n + 3) + (n + 3)) → ℝ³ := fun q => Sum.elim (fun j => F (vis j)) (fun j => -F (hid j)) (finSumFinEquiv.symm q)
  have hy : ∀ q, 0 < ⟪y q, vw x w⟫ ∨ ⟪y q, vw x w⟫ = 0 ∧ 0 < ⟪y q, vw x w1⟫ := by
    intro q
    simp only [y]
    rcases finSumFinEquiv.symm q with j | j
    · simp only [Sum.elim_inl, F, te]
      rcases hv j with h | ⟨h, h'⟩
      · exact .inl (mul_pos (tp _) h)
      · exact .inr ⟨by rw [h, mul_zero], mul_pos (tp _) h'⟩
    · simp only [Sum.elim_inr, F, inner_neg_left, te]
      rcases hh j with h | ⟨h, h'⟩
      · exact .inl (neg_pos.2 (mul_neg_of_pos_of_neg (tp _) h))
      · exact .inr ⟨by rw [h, mul_zero, neg_zero], neg_pos.2 (mul_neg_of_pos_of_neg (tp _) h')⟩
  obtain ⟨u, ⟨uO', ut⟩, up⟩ := exists_view y (vw x w) (vw x w1) hy (oO.inter O1) ⟨uO, u1⟩
  have pv : ∀ j, 0 < ⟪F (vis j), u⟫ := fun j => by
    have := up (finSumFinEquiv (.inl j)); simp only [y, Equiv.symm_apply_apply, Sum.elim_inl] at this; exact this
  have ph : ∀ j, ⟪F (hid j), u⟫ < 0 := fun j => by
    have := up (finSumFinEquiv (.inr j)); simp only [y, Equiv.symm_apply_apply, Sum.elim_inr, inner_neg_left] at this; exact neg_pos.1 this
  have u0 : u ≠ 0 := by
    intro h
    have := pv 0
    rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have uo : HasOutline x u r := outline_of (l := n + 2) W u0 r vis hid pv ph comb
  refine ⟨u, uO', uo, fun j => ?_⟩
  change 0 ≤ PairOfOutlines.turn x r j u * PairOfOutlines.turn x r j (vw x z)
  obtain ⟨s, hs⟩ := turns_of_outline (k := n + 2) (by omega) inj uo
  have p0 := turn_pos (k := n) inj hs j0
  have pj := turn_pos (k := n) inj hs j
  have pos : 0 < s * (σ * D) := by
    have h := mul_pos p0 (show 0 < σ * D * PairOfOutlines.turn x r j0 u from ut)
    have e : s * PairOfOutlines.turn x r j0 u * (σ * D * PairOfOutlines.turn x r j0 u) = s * (σ * D) * (PairOfOutlines.turn x r j0 u * PairOfOutlines.turn x r j0 u) := by ring
    exact pos_of_mul_pos_left (e ▸ h) (mul_self_nonneg _)
  have key : 0 ≤ s * (σ * D) * (PairOfOutlines.turn x r j u * PairOfOutlines.turn x r j (vw x z)) := by
    rw [turn_eq W r j z, hD]
    have h := mul_nonneg (mul_nonneg pj.le (tz j)) D2.le
    linear_combination h
  exact nonneg_of_mul_nonneg_right key pos

theorem vw_ne (Vs : ValuesAnyG x U V a b m i d f J c k s1 R H s0 G N) (v : Fin 3 → ℝ) (h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) (b0 : 0 < b) (m0 : 0 < m) : vw x v ≠ 0 := by
  intro e
  have z : ∀ n, face R s1 G a b m J c k H s0 N n v = 0 := fun n => by
    obtain ⟨t, t0, te⟩ := faces Vs n
    have := te v
    rw [e, inner_zero_right] at this
    exact (mul_eq_zero.1 this.symm).resolve_left t0.ne'
  have h2 := z 2
  have h3 := z 3
  have h8 := z 8
  simp only [face] at h2 h3 h8
  simp at h2 h3 h8
  rw [h3] at h2
  have h1 : v 1 = 0 := by
    have : m / b * v 1 = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (div_pos m0 b0).ne'
  rcases h with h | h | h
  exacts [h h8, h h1, h h3]

end MinimalityExtra.PositiveSecondHeight
