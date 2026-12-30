module

public import MinimalityExtra.PentagonalBipyramid.FaceForms

/-!
# A bipyramid over a pentagon: two views with given outlines

- `turns_sign`: at a view with a given outline, one turn gives the sign of all turns.
- `pair`: two outlines with turns of opposite signs.
- `two`: the same, where each outline is given by the signs of the faces next to a view.
- `forms`, `bounds`: all ten faces at once.
- `T123`, ...: the turns that occur.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.OutlinePairsOfABipyramid

open SweepThroughAFace RingAndQuadrilateral
open _root_.MinimalityExtra.LeverPentagon (S Ccw)
open _root_.MinimalityExtra.PentagonOutline (turns_of_outline S_smul)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k : ℝ}

/-- The turns of the outline `r`. -/
noncomputable def turns (a b m i d f J c k : ℝ) {n : ℕ} (r : Fin (n + 1) → Fin 7) (j : Fin (n + 1)) : ℝ → ℝ → ℝ → ℝ :=
  turnOf a b m i d f J c k (r j) (r (j + 1)) (r (j + 2))

/-- At a view with the outline `r`, one turn gives the sign of all turns. -/
theorem turns_sign (W : StoppedWall.Ring x U V a b m i d f J c k) {n : ℕ} {r : Fin (n + 3) → Fin 7} (inj : Function.Injective r) {vp ve vg : ℝ}
    (ho : HasOutline x (view x vp ve vg) r) (j0 : Fin (n + 3)) {s : ℝ} (h0 : 0 < s * turns a b m i d f J c k r j0 vp ve vg) (j : Fin (n + 3)) :
    0 < s * turns a b m i d f J c k r j vp ve vg := by
  obtain ⟨σ, -, hc⟩ := turns_of_outline (by omega : 2 ≤ n + 2) inj ho
  set D := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hD
  have all : ∀ j, 0 < σ * D * turns a b m i d f J c k r j vp ve vg := by
    intro j
    have ne : ∀ p q : Fin (n + 3), p ≠ q → r (j + p) ≠ r (j + q) := fun p q h e => h (add_left_cancel (inj e))
    have h20 : (2 : Fin (n + 3)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_two] at this
      exact two_ne_zero this
    have h21 : (2 : Fin (n + 3)) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_two] at this
      exact absurd this (by simp)
    have := hc j (r (j + 2)) (by simpa using ne 2 0 h20) (ne 2 1 h21)
    rw [S_smul] at this
    have e : S x (view x vp ve vg) (r j) (r (j + 1)) (r (j + 2)) = D * turns a b m i d f J c k r j vp ve vg := by
      rw [turns, hD, ← det_turn W]
      simp only [S, det3, PiLp.sub_apply]; ring
    rw [e, ← mul_assoc] at this
    exact this
  have h1 : 0 < σ * D * s := by
    have := mul_pos (all j0) h0
    have e : σ * D * turns a b m i d f J c k r j0 vp ve vg * (s * turns a b m i d f J c k r j0 vp ve vg) =
        σ * D * s * turns a b m i d f J c k r j0 vp ve vg ^ 2 := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have h2 := mul_pos (all j) h1
  have e : σ * D * turns a b m i d f J c k r j vp ve vg * (σ * D * s) = (σ * D) ^ 2 * (s * turns a b m i d f J c k r j vp ve vg) := by ring
  rw [e] at h2
  exact pos_of_mul_pos_right h2 (sq_nonneg _)

/-- **Two outlines.** `v` shows the outline `r`, `w` is a limit of views `y τ` with the outline `r'`. The turns of `r` have the same sign at `v` and at `w`,
those of `r'` have opposite signs at `v` and at `y τ`. -/
theorem pair (W : StoppedWall.Ring x U V a b m i d f J c k) {n l : ℕ} {r : Fin (n + 3) → Fin 7} {r' : Fin (l + 3) → Fin 7} (inj : Function.Injective r) (inj' : Function.Injective r')
    {vp ve vg wp we wg yp ye yg : ℝ}
    (O : HasOutline x (view x vp ve vg) r) (w0 : view x wp we wg ≠ 0)
    (s : ∀ j, 0 ≤ turns a b m i d f J c k r j vp ve vg * turns a b m i d f J c k r j wp we wg)
    (lim : ∀ᶠ τ in 𝓝[>] (0 : ℝ), HasOutline x (view x (wp + τ * yp) (we + τ * ye) (wg + τ * yg)) r' ∧
      ∀ j, turns a b m i d f J c k r' j vp ve vg * turns a b m i d f J c k r' j (wp + τ * yp) (we + τ * ye) (wg + τ * yg) ≤ 0)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  set D := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hD
  have prod : ∀ (s t l : Fin 7), ∀ p q z p' q' z' : ℝ,
      det3 (x t - x s) (x l - x t) (view x p q z) * det3 (x t - x s) (x l - x t) (view x p' q' z') =
      D ^ 2 * (turnOf a b m i d f J c k s t l p q z * turnOf a b m i d f J c k s t l p' q' z') := by
    intro s t l p q z p' q' z'
    rw [det_turn W s t l, det_turn W s t l, ← hD]; ring
  have mem : view x wp we wg ∈ closure {w' | HasOutline x w' r' ∧ ∀ j : Fin (l + 3),
      det3 (x (r' (j + 1)) - x (r' j)) (x (r' (j + 2)) - x (r' (j + 1))) (view x vp ve vg) *
      det3 (x (r' (j + 1)) - x (r' j)) (x (r' (j + 2)) - x (r' (j + 1))) w' ≤ 0} := by
    have t : Tendsto (fun τ : ℝ => view x (wp + τ * yp) (we + τ * ye) (wg + τ * yg)) (𝓝[>] (0 : ℝ)) (𝓝 (view x wp we wg)) := by
      have := (show Continuous fun τ : ℝ => view x (wp + τ * yp) (we + τ * ye) (wg + τ * yg) by unfold view; fun_prop).tendsto 0
      simp only [zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto t (lim.mono fun τ h => ⟨h.1, fun j => ?_⟩)
    rw [prod]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.2 j)
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 n l x r r' _ _ inj inj' O (fun j => ?_) w0 mem A
  change 0 ≤ det3 (x (r (j + 1)) - x (r j)) (x (r (j + 2)) - x (r (j + 1))) (view x vp ve vg) *
    det3 (x (r (j + 1)) - x (r j)) (x (r (j + 2)) - x (r (j + 1))) (view x wp we wg)
  rw [prod]
  exact mul_nonneg (sq_nonneg _) (s j)

theorem view_ne {n : ℝ³} {Q : ℝ → ℝ → ℝ → ℝ} (h : Form x n Q) {vp ve vg : ℝ} (s : Q vp ve vg ≠ 0) : view x vp ve vg ≠ 0 := by
  obtain ⟨t, t0, h⟩ := h
  intro e
  have := h vp ve vg
  rw [e, inner_zero_right] at this
  exact mul_ne_zero t0.ne' s this.symm

/-- The outline does not change if the view is reversed. -/
theorem outline_neg {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n} {u : ℝ³} (h : HasOutline x u r) : HasOutline x (-u) r := by
  refine ⟨neg_ne_zero.2 h.1, fun l => ?_⟩
  obtain ⟨M, p, q⟩ := h.2 l
  exact ⟨M, by rw [inner_neg_right, p, neg_zero], q⟩

theorem view_opp {x : Fin 7 → ℝ³} (p q z : ℝ) : view x (-p) (-q) (-z) = -view x p q z := by unfold view; module

theorem turns_neg {a b m i d f J c k : ℝ} {n : ℕ} {r : Fin (n + 1) → Fin 7} {j : Fin (n + 1)} (p q z : ℝ) :
    turns a b m i d f J c k r j (-p) (-q) (-z) = -turns a b m i d f J c k r j p q z := by
  unfold turns turnOf; ring

/-- A continuous function that is positive at `0` is positive next to `0`. -/
theorem near {g : ℝ → ℝ} (hg : Continuous g) (h : 0 < g 0) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < g τ :=
  ((hg.tendsto 0).eventually_const_lt h).filter_mono nhdsWithin_le_nhds

theorem nearNeg {g : ℝ → ℝ} (hg : Continuous g) (h : g 0 < 0) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), g τ < 0 :=
  ((hg.tendsto 0).eventually_lt_const h).filter_mono nhdsWithin_le_nhds

theorem turns_cont {n : ℕ} {r : Fin (n + 1) → Fin 7} {j : Fin (n + 1)} {p q z : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hz : Continuous z) :
    Continuous fun τ => turns a b m i d f J c k r j (p τ) (q τ) (z τ) := by
  unfold turns turnOf; fun_prop

end MinimalityExtra.OutlinePairsOfABipyramid

namespace MinimalityExtra.PairsOfRows

open RingAndQuadrilateral SweepThroughAFace PairOfOutlines OutlinePairsOfABipyramid
open _root_.MinimalityExtra.PentagonOutline (turns_of_outline)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k R H s0 s1 G N u v F I : ℝ}

/-- The ten faces as linear forms: `015 125 235 345 045 016 126 236 346 046`. -/
noncomputable def fv (b m R s1 u G F H s0 N v I : ℝ) (w : Fin 3 → ℝ) : Fin 10 → ℝ :=
  ![R * w 0 + s1 * w 1 + w 2, w 0 + u * w 1 + G * w 2, -(m / b) * w 1 - w 2, -w 2, w 0 + w 1 + F * w 2,
    H * w 0 + s0 * w 1 + w 2, N * w 0 + v * w 1 + w 2, -w 0 - w 1 / b, -w 0, I * w 0 + w 1 + w 2]

def nrm (U V : Fin 5 → ℝ³) : Fin 10 → ℝ³ := ![U 0, U 1, U 2, U 3, U 4, V 0, V 1, V 2, V 3, V 4]

noncomputable def vw (x : Fin 7 → ℝ³) (w : Fin 3 → ℝ) : ℝ³ := view x (w 0) (w 1) (w 2)

/-- A turn of the outline `r`, in coefficients. -/
noncomputable def Tn (a b m i d f J c k : ℝ) {l : ℕ} (r : Fin (l + 3) → Fin 7) (j : Fin (l + 3)) (w : Fin 3 → ℝ) : ℝ :=
  turnOf a b m i d f J c k (r j) (r (j + 1)) (r (j + 2)) (w 0) (w 1) (w 2)

theorem forms (W : StoppedWall.Ring x U V a b m i d f J c k)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : R * (1 - J) = c * s1 + k)
    (hG : G * (b * f - d * m) = b * (1 - i) - d * (a - 1)) (hu : u * b = m * G + 1 - a) (hF : F * k = 1 - J - c)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (hN : N * (i * b - d) = b * (1 - f) + d * (m - a)) (hv : v * b = N + m - a)
    (hI : I * J = 1 - c - k) (t : Fin 10) : Form x (nrm U V t) fun p e g => fv b m R s1 u G F H s0 N v I ![p, e, g] t := by
  have conv : ∀ {n : ℝ³} {q q' : ℝ → ℝ → ℝ → ℝ}, Form x n q → (∀ p e g, q p e g = q' p e g) → Form x n q' := by
    intro n q q' h e
    obtain ⟨τ, τ0, h⟩ := h
    exact ⟨τ, τ0, fun p e' g => by rw [h, e]⟩
  fin_cases t
  · exact conv (f0 W es hR) fun p e g => by simp [fv]
  · exact conv (f1 W hG hu) fun p e g => by simp [fv]
  · exact conv (f2 W) fun p e g => by simp [fv]; ring
  · exact conv (f3 W) fun p e g => by simp [fv]
  · exact conv (f4 W hF) fun p e g => by simp [fv]
  · exact conv (g0 W e1 e2) fun p e g => by simp [fv]
  · exact conv (g1 W hN hv) fun p e g => by simp [fv]
  · exact conv (g2 W) fun p e g => by simp [fv]; ring
  · exact conv (g3 W) fun p e g => by simp [fv]
  · exact conv (g4 W hI) fun p e g => by simp [fv]

theorem fv_line (b m R s1 u G F H s0 N v I ε : ℝ) (w z : Fin 3 → ℝ) (t : Fin 10) :
    fv b m R s1 u G F H s0 N v I (w + ε • z) t = fv b m R s1 u G F H s0 N v I w t + ε * fv b m R s1 u G F H s0 N v I z t := by
  fin_cases t <;> simp [fv] <;> ring

theorem Tn_line {l : ℕ} (r : Fin (l + 3) → Fin 7) (j : Fin (l + 3)) (w z : Fin 3 → ℝ) (ε : ℝ) :
    Tn a b m i d f J c k r j (w + ε • z) = Tn a b m i d f J c k r j w + ε * Tn a b m i d f J c k r j z := by
  simp only [Tn, turnOf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Positive next to `0` on the right. -/
theorem ev_pos {α β : ℝ} (h : 0 < α ∨ 0 ≤ α ∧ 0 < β) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α + ε * β := by
  rcases h with h | ⟨h, h'⟩
  · exact (small α β h).mono fun ε e => by rwa [mul_comm]
  · exact eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => add_pos_of_nonneg_of_pos h (mul_pos e h')

theorem ev_nonneg {α β : ℝ} (h : 0 < α ∨ 0 ≤ α ∧ 0 ≤ β) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ α + ε * β := by
  rcases h with h | ⟨h, h'⟩
  · exact (small α β h).mono fun ε e => by rw [mul_comm]; exact e.le
  · exact eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => add_nonneg h (mul_nonneg e.le h')

theorem same_sign {ι : Type*} {s D σ : ℝ} {T : ι → ℝ} (h : ∀ j, 0 < s * (D * T j)) (j0 : ι) (h0 : 0 < σ * T j0) (j : ι) : 0 < σ * T j := by
  have p := mul_pos (h j) (h j0)
  have p' : 0 < (s * D) ^ 2 * (T j * T j0) := lt_of_lt_of_eq p (by ring)
  have q := pos_of_mul_pos_right p' (sq_nonneg _)
  have σ0 : σ ≠ 0 := fun e => by rw [e, zero_mul] at h0; exact lt_irrefl _ h0
  have : 0 < (σ * T j) * (σ * T j0) := lt_of_lt_of_eq (mul_pos (sq_pos_of_ne_zero σ0) q) (by ring)
  exact pos_of_mul_pos_left this h0.le

open Minimality.TricappedViews (off) in
/-- What the faces say about the letters. -/
theorem bounds (W : StoppedWall.Ring x U V a b m i d f J c k) (a0 : 0 < a) {R s1 u G F H s0 N v I : ℝ}
    (hf : ∀ t, Form x (nrm U V t) fun p e g => fv b m R s1 u G F H s0 N v I ![p, e, g] t) :
    1 < R ∧ H < 1 ∧ F < 1 ∧ G < 1 ∧ s0 < 1 ∧ H + m - b * s0 < a ∧ N * J + v * c + k < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := below W (hf 0) (off W.a0 6 5 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith
  · have := below W (hf 5) (off W.b0 5 6 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith
  · have := below W (hf 4) (off W.a4 6 5 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith
  · have := below W (hf 1) (off W.a1 6 5 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith
  · have := below W (hf 5) (off W.b0 4 6 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith
  · have := below W (hf 5) (off W.b0 2 6 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this
    have e : H * a⁻¹ + s0 * (-b / a) + (m / a - 1) = (H + m - b * s0 - a) / a := by
      have an := a0.ne'
      field_simp; ring
    have l : (H + m - b * s0 - a) / a < 0 := by rw [← e]; linarith
    rw [div_lt_iff₀ a0] at l; linarith
  · have := below W (hf 6) (off W.b1 0 6 (by decide) (by decide))
    simp [fv, cp, ce, cg] at this; linarith

/-- Two outlines. The outline `r` is next to `v` in the direction `dv`, the outline `r'` next to `w` in the direction `dw`. -/
theorem two {k' l : ℕ} (W : StoppedWall.Ring x U V a b m i d f J c k) {R s1 u G F H s0 N v I : ℝ}
    (hf : ∀ t, Form x (nrm U V t) fun p e g => fv b m R s1 u G F H s0 N v I ![p, e, g] t)
    (r : Fin (k' + 3) → Fin 7) (r' : Fin (l + 3) → Fin 7) (inj : Function.Injective r) (inj' : Function.Injective r')
    (vis hid : Fin (k' + 3) → Fin 10) (vis' hid' : Fin (l + 3) → Fin 10)
    (comb : ∀ q, r q ∈ StoppedWall.ringFaces (vis q) ∧ r q ∈ StoppedWall.ringFaces (hid q) ∧ r (q + 1) ∈ StoppedWall.ringFaces (vis q) ∧
      r (q + 1) ∈ StoppedWall.ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ StoppedWall.ringFaces (vis q) ∨ j ∉ StoppedWall.ringFaces (hid q))
    (comb' : ∀ q, r' q ∈ StoppedWall.ringFaces (vis' q) ∧ r' q ∈ StoppedWall.ringFaces (hid' q) ∧ r' (q + 1) ∈ StoppedWall.ringFaces (vis' q) ∧
      r' (q + 1) ∈ StoppedWall.ringFaces (hid' q) ∧ ∀ j, j ≠ r' q → j ≠ r' (q + 1) → j ∉ StoppedWall.ringFaces (vis' q) ∨ j ∉ StoppedWall.ringFaces (hid' q))
    (v0 dv w0 dw : Fin 3 → ℝ)
    (pv : ∀ j, 0 < fv b m R s1 u G F H s0 N v I v0 (vis j) ∨ 0 ≤ fv b m R s1 u G F H s0 N v I v0 (vis j) ∧ 0 < fv b m R s1 u G F H s0 N v I dv (vis j))
    (nv : ∀ j, fv b m R s1 u G F H s0 N v I v0 (hid j) < 0 ∨ fv b m R s1 u G F H s0 N v I v0 (hid j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dv (hid j) < 0)
    (pw : ∀ j, 0 < fv b m R s1 u G F H s0 N v I w0 (vis' j) ∨ 0 ≤ fv b m R s1 u G F H s0 N v I w0 (vis' j) ∧ 0 < fv b m R s1 u G F H s0 N v I dw (vis' j))
    (nw : ∀ j, fv b m R s1 u G F H s0 N v I w0 (hid' j) < 0 ∨ fv b m R s1 u G F H s0 N v I w0 (hid' j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dw (hid' j) < 0)
    (σ σ' : ℝ) (j0 : Fin (k' + 3)) (h0 : 0 < σ * Tn a b m i d f J c k r j0 v0) (hw : ∀ j, 0 ≤ σ * Tn a b m i d f J c k r j w0)
    (hv : ∀ j, 0 < σ' * Tn a b m i d f J c k r' j v0 ∨ 0 ≤ σ' * Tn a b m i d f J c k r' j v0 ∧ 0 ≤ σ' * Tn a b m i d f J c k r' j dv)
    (j1 : Fin (l + 3)) (h1 : σ' * Tn a b m i d f J c k r' j1 w0 < 0) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (x j)) := by
  intro A
  obtain ⟨-, -, -, -, -, -, -, D0⟩ := W.pos
  have diffc := diff W
  set D := det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) with hD
  have det : ∀ (s t l : Fin 7) (z : Fin 3 → ℝ), det3 (x t - x s) (x l - x t) (vw x z) = D * turnOf a b m i d f J c k s t l (z 0) (z 1) (z 2) := by
    intro s t l z
    rw [diffc t s, diffc l t, vw, det_view]; rfl
  have near : ∀ {n : ℕ} (r : Fin (n + 1) → Fin 7) (vis hid : Fin (n + 1) → Fin 10), (∀ q, r q ∈ StoppedWall.ringFaces (vis q) ∧ r q ∈ StoppedWall.ringFaces (hid q) ∧
      r (q + 1) ∈ StoppedWall.ringFaces (vis q) ∧ r (q + 1) ∈ StoppedWall.ringFaces (hid q) ∧ ∀ j, j ≠ r q → j ≠ r (q + 1) → j ∉ StoppedWall.ringFaces (vis q) ∨ j ∉ StoppedWall.ringFaces (hid q)) →
      ∀ z dz : Fin 3 → ℝ, (∀ j, 0 < fv b m R s1 u G F H s0 N v I z (vis j) ∨ 0 ≤ fv b m R s1 u G F H s0 N v I z (vis j) ∧ 0 < fv b m R s1 u G F H s0 N v I dz (vis j)) →
      (∀ j, fv b m R s1 u G F H s0 N v I z (hid j) < 0 ∨ fv b m R s1 u G F H s0 N v I z (hid j) ≤ 0 ∧ fv b m R s1 u G F H s0 N v I dz (hid j) < 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (vw x (z + ε • dz)) r := by
    intro n r vis hid comb z dz hp hn
    have hn' : ∀ j, 0 < -fv b m R s1 u G F H s0 N v I z (hid j) ∨ 0 ≤ -fv b m R s1 u G F H s0 N v I z (hid j) ∧ 0 < -fv b m R s1 u G F H s0 N v I dz (hid j) :=
      fun j => (hn j).imp neg_pos.2 fun h => ⟨neg_nonneg.2 h.1, neg_pos.2 h.2⟩
    filter_upwards [eventually_all.2 fun j => ev_pos (hp j), eventually_all.2 fun j => ev_pos (hn' j)] with ε h1 h2
    have val : ∀ t, ∃ τ : ℝ, 0 < τ ∧ ⟪nrm U V t, vw x (z + ε • dz)⟫ = τ * (fv b m R s1 u G F H s0 N v I z t + ε * fv b m R s1 u G F H s0 N v I dz t) := by
      intro t
      obtain ⟨τ, τ0, h⟩ := hf t
      refine ⟨τ, τ0, ?_⟩
      rw [vw, h, ← fv_line]
      congr 2
    have pos : ∀ j, 0 < ⟪nrm U V (vis j), vw x (z + ε • dz)⟫ := fun j => by
      obtain ⟨τ, τ0, h⟩ := val (vis j)
      rw [h]; exact mul_pos τ0 (h1 j)
    have neg : ∀ j, ⟪nrm U V (hid j), vw x (z + ε • dz)⟫ < 0 := fun j => by
      obtain ⟨τ, τ0, h⟩ := val (hid j)
      rw [h]; exact mul_neg_of_pos_of_neg τ0 (by linarith [h2 j])
    refine StoppedWall.outline_of W (fun h => ?_) r vis hid pos neg comb
    have := pos 0
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have Ov := near r vis hid comb v0 dv pv nv
  have Ow := near r' vis' hid' comb' w0 dw pw nw
  have T1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, 0 ≤ σ' * Tn a b m i d f J c k r' j (v0 + ε • dv) := by
    refine eventually_all.2 fun j => (ev_nonneg (hv j)).mono fun ε h => ?_
    rw [Tn_line]; linarith
  have T0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < σ * Tn a b m i d f J c k r j0 (v0 + ε • dv) := by
    refine (ev_pos (β := σ * Tn a b m i d f J c k r j0 dv) (.inl h0)).mono fun ε h => ?_
    rw [Tn_line]; linarith
  obtain ⟨ε, O, q1, q0⟩ := (Ov.and (T1.and T0)).exists
  set z := v0 + ε • dv with hz
  have tv : ∀ j, 0 < σ * Tn a b m i d f J c k r j z := turns_sign W inj O j0 q0
  have Ow' : ∀ᶠ e in 𝓝[>] (0 : ℝ), HasOutline x (vw x (w0 + e • dw)) r' ∧ ∀ j, 0 < -σ' * Tn a b m i d f J c k r' j (w0 + e • dw) := by
    have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < -σ' * Tn a b m i d f J c k r' j1 (w0 + e • dw) := by
      refine (ev_pos (α := -σ' * Tn a b m i d f J c k r' j1 w0) (β := -σ' * Tn a b m i d f J c k r' j1 dw) (.inl (by linarith))).mono fun e h => ?_
      rw [Tn_line]; linarith
    filter_upwards [Ow, h] with e O h
    exact ⟨O, fun j => turns_sign W inj' O j1 h j⟩
  have eq3 : ∀ {n : ℕ} (r : Fin (n + 3) → Fin 7) (j : Fin (n + 3)) (y : Fin 3 → ℝ),
      det3 (x (r (j + 1)) - x (r j)) (x (r (j + 2)) - x (r (j + 1))) (vw x y) = D * Tn a b m i d f J c k r j y := fun r j y => det _ _ _ _
  have w00 : vw x w0 ≠ 0 := by
    intro h
    have e := eq3 r' j1 w0
    have zz : ∀ α β : ℝ³, det3 α β 0 = 0 := fun α β => by simp [det3]
    rw [h, zz] at e
    have : Tn a b m i d f J c k r' j1 w0 = 0 := (mul_eq_zero.1 e.symm).resolve_left D0
    rw [this, mul_zero] at h1
    exact lt_irrefl _ h1
  refine pair W inj inj' (vp := z 0) (ve := z 1) (vg := z 2) (wp := w0 0) (we := w0 1) (wg := w0 2) (yp := dw 0) (ye := dw 1) (yg := dw 2)
    O w00 (fun j => ?_) (Ow'.mono fun e h => ⟨h.1, fun j => ?_⟩) A
  · have s0 : σ ≠ 0 := fun e' => by rw [e', zero_mul] at h0; exact lt_irrefl _ h0
    have p := mul_nonneg (tv j).le (hw j)
    exact nonneg_of_mul_nonneg_right (a := σ ^ 2) (le_of_le_of_eq p (by change _ = σ ^ 2 * (Tn a b m i d f J c k r j z * Tn a b m i d f J c k r j w0); ring))
      (sq_pos_of_ne_zero s0)
  · have p := mul_nonpos_of_nonneg_of_nonpos (q1 j) (show σ' * Tn a b m i d f J c k r' j (w0 + e • dw) ≤ 0 by linarith [h.2 j])
    have s0 : σ' ≠ 0 := fun e' => by rw [e', zero_mul] at h1; exact lt_irrefl _ h1
    exact nonpos_of_mul_nonpos_right (a := σ' ^ 2)
      (le_of_eq_of_le (by change σ' ^ 2 * (Tn a b m i d f J c k r' j z * Tn a b m i d f J c k r' j (w0 + e • dw)) = _; ring) p) (sq_pos_of_ne_zero s0)

/-! ### The turns that occur -/

theorem T123 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 1 2 3 x y z = ((b*f-d*m)*x + (f-i*m)*y - (i*b-d)*z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T234 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 2 3 4 x y z = (m*x - z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T346 (x y z : ℝ) : turnOf a b m i d f J c k 3 4 6 x y z = x := by
  simp [turnOf, cp, ce, cg]

theorem T461 (x y z : ℝ) : turnOf a b m i d f J c k 4 6 1 x y z = (1+d-f)*x + i*(y+z) := by
  simp [turnOf, cp, ce, cg]; ring

theorem T612 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 6 1 2 x y z = ((a*d+b*f-d*m-b)*x + (f-i*m-1+i*a)*y - (i*b-d)*z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T462 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 4 6 2 x y z = ((a+b-m)*x+y+z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T623 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 6 2 3 x y z = (b*x+y)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T053 (x y z : ℝ) : turnOf a b m i d f J c k 0 5 3 x y z = k*y - c*z := by
  simp [turnOf, cp, ce, cg]; ring

theorem T536 (x y z : ℝ) : turnOf a b m i d f J c k 5 3 6 x y z = y := by
  simp [turnOf, cp, ce, cg]

theorem T360 (x y z : ℝ) : turnOf a b m i d f J c k 3 6 0 x y z = J*y - c*x := by
  simp [turnOf, cp, ce, cg]

theorem T605 (x y z : ℝ) : turnOf a b m i d f J c k 6 0 5 x y z = (J+k-1)*y - c*(x+z) := by
  simp [turnOf, cp, ce, cg]; ring

theorem T043 (x y z : ℝ) : turnOf a b m i d f J c k 0 4 3 x y z = J*z - k*x := by
  simp [turnOf, cp, ce, cg]; ring

theorem T432 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 4 3 2 x y z = (z - m*x)/a := by
  simp [turnOf, cp, ce, cg]; field_simp

theorem T326 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 3 2 6 x y z = -(b*x+y)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T260 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 2 6 0 x y z = ((b*k+c*m-b-a*c)*x + (k-1+a*J-J*m)*y - (c+J*b)*z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T604 (x y z : ℝ) : turnOf a b m i d f J c k 6 0 4 x y z = (1-c-k)*x + J*(y+z) := by
  simp [turnOf, cp, ce, cg]; ring

theorem T153 (x y z : ℝ) : turnOf a b m i d f J c k 1 5 3 x y z = f*y+d*z := by
  simp [turnOf, cp, ce, cg]; ring

theorem T361 (x y z : ℝ) : turnOf a b m i d f J c k 3 6 1 x y z = d*x+i*y := by
  simp [turnOf, cp, ce, cg]; ring

theorem T615 (x y z : ℝ) : turnOf a b m i d f J c k 6 1 5 x y z = d*(x+z)+(f+i-1)*y := by
  simp [turnOf, cp, ce, cg]; ring

theorem T052 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 0 5 2 x y z = (-(c*m+b*k)*x + (-m+J*m-k+a*k)*y + (-b+J*b+c-a*c)*z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

theorem T526 (a0 : a ≠ 0) (x y z : ℝ) : turnOf a b m i d f J c k 5 2 6 x y z = (-b*x + (a-1-m)*y - b*z)/a := by
  simp [turnOf, cp, ce, cg]; field_simp; ring

end MinimalityExtra.PairsOfRows
