module

public import MinimalityExtra
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.TwoParallelFacesNear
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.EarlyWall

/-!
# A bipyramid with two parallel faces that share no vertex

`x 0 … x 6` are `A B C D E P Q`. With the origin `D` and `p = P - D`, `e = E - D`, `g = Q - D` the faces `AEP` and `CDQ` are parallel.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace ParallelFacesTied

open Minimality.TricappedViews (on off off')
open StoppedWall (Ring outline_of ringFaces)
open SweepThroughAFace (view inner_view ValuesAnyG view_pos view_neg ne_zero_of_pos small)
open BipyramidOutlineRows (form row_lim back faces)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a m i d f J c k H s0 s1 R G N : ℝ}

/-! ## General facts -/

theorem gram (u0 u1 u2 v0 v1 v2 : ℝ) : ⟪view x u0 u1 u2, view x v0 v1 v2⟫ =
    u0 * v0 * ⟪x 5 - x 3, x 5 - x 3⟫ + (u0 * v1 + u1 * v0) * ⟪x 4 - x 3, x 5 - x 3⟫ + (u0 * v2 + u2 * v0) * ⟪x 5 - x 3, x 6 - x 3⟫
      + u1 * v1 * ⟪x 4 - x 3, x 4 - x 3⟫ + (u1 * v2 + u2 * v1) * ⟪x 4 - x 3, x 6 - x 3⟫ + u2 * v2 * ⟪x 6 - x 3, x 6 - x 3⟫ := by
  simp only [view, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (x 5 - x 3) (x 4 - x 3),
    real_inner_comm (x 6 - x 3) (x 4 - x 3), real_inner_comm (x 6 - x 3) (x 5 - x 3)]
  ring

/-- A pentagonal outline in which every corner outside two neighbors has a higher neighbor, in the views near a view. -/
theorem noPeak (hL : ¬ IsLocallyRupert (univ.image x)) (r : Fin 5 → Fin 7) (hr : Function.Injective r) (w : ℝ → ℝ³)
    (ho : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (w ε) r) (p : Fin 5) (nb : Fin 5 → Fin 5) (hnb : ∀ j, nb j = j - 1 ∨ nb j = j + 1)
    (h : ∀ j, j ≠ p → j ≠ p + 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪w ε, x (r j)⟫ < ⟪w ε, x (r (nb j))⟫) : False := by
  have h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, j ≠ p → j ≠ p + 1 → ⟪w ε, x (r j)⟫ < ⟪w ε, x (r (nb j))⟫ := by
    refine eventually_all.2 fun j => ?_
    by_cases h1 : j = p
    · exact .of_forall fun _ c => absurd h1 c
    by_cases h2 : j = p + 1
    · exact .of_forall fun _ _ c => absurd h2 c
    exact (h j h1 h2).mono fun _ q _ _ => q
  obtain ⟨ε, h1, h2⟩ := (ho.and h').exists
  obtain ⟨j, j1, j2, l, g⟩ := TwoParallelFaces.pk (n := 4) (by omega) hr h1 hL p
  have q := h2 j j1 j2
  rcases hnb j with e | e <;> rw [e] at q
  · exact absurd q (not_lt.2 l)
  · exact absurd q (not_lt.2 g)

theorem lower {w : ℝ³} {j l : Fin 7} {v0 v1 v2 : ℝ} (e : x l - x j = view x v0 v1 v2) (h : 0 < ⟪w, view x v0 v1 v2⟫) : ⟪w, x j⟫ < ⟪w, x l⟫ := by
  rw [← e, inner_sub_right] at h; linarith

theorem lowerEv {w : ℝ → ℝ³} (cw : Continuous w) {j l : Fin 7} {v0 v1 v2 : ℝ} (e : x l - x j = view x v0 v1 v2) (h : 0 < ⟪w 0, view x v0 v1 v2⟫) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪w ε, x j⟫ < ⟪w ε, x l⟫ :=
  (small (q := fun ε => ⟪w ε, view x v0 v1 v2⟫) (cw.inner continuous_const) h).mono fun _ q => lower e q

theorem contView {u0 u1 u2 : ℝ → ℝ} (c0 : Continuous u0) (c1 : Continuous u1) (c2 : Continuous u2) : Continuous fun ε => view x (u0 ε) (u1 ε) (u2 ε) := by
  unfold view; fun_prop

theorem between {α β : ℝ} (hi : ∀ y, 1 < y → 0 ≤ α + y * β) (lo : ∀ y, y < 1 → α + y * β ≤ 0) : α + β = 0 := by
  have c : Continuous fun y : ℝ => α + y * β := by fun_prop
  have h1 : 0 ≤ α + 1 * β := ge_of_tendsto ((c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1)))
    (eventually_nhdsWithin_of_forall hi)
  have h2 : α + 1 * β ≤ 0 := le_of_tendsto ((c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
    (eventually_nhdsWithin_of_forall lo)
  linarith

/-! ## The branch with a tied view: `0 < b = 1`, `J + c = 1`, `n ≤ q`, `s0 < H` -/

/-- The vertices and the face letters in the basis `p`, `e`, `g`. -/
structure Frame (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (a m i d f J c k s1 R H s0 G N : ℝ) : Prop where
  W : Ring x U V a 1 m i d f J c k
  Vs : ValuesAnyG x U V a 1 m i d f J c k s1 R H s0 G N
  cJ : J + c = 1
  A : x 0 - x 3 = view x J c k
  B : x 1 - x 3 = view x i (-d) f
  C : x 2 - x 3 = view x (1 / a) (-1 / a) (m / a)
  D : x 3 - x 3 = view x 0 0 0
  E : x 4 - x 3 = view x 0 1 0
  P : x 5 - x 3 = view x 1 0 0
  Q : x 6 - x 3 = view x 0 0 1
  G0 : 0 < G

theorem diff {j l : Fin 7} {u0 u1 u2 v0 v1 v2 : ℝ} (hj : x j - x 3 = view x u0 u1 u2) (hl : x l - x 3 = view x v0 v1 v2) :
    x l - x j = view x (v0 - u0) (v1 - u1) (v2 - u2) := by
  have e : x l - x j = (x l - x 3) - (x j - x 3) := by abel
  rw [e, hj, hl]; unfold view; module

theorem Frame.u4 (F : Frame x U V a m i d f J c k s1 R H s0 G N) : ∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪U 4, view x vp ve vg⟫ = t * (vp + ve) := by
  obtain ⟨t, t0, h⟩ := F.Vs.u4
  refine ⟨t, t0, fun vp ve vg => ?_⟩
  rw [h, show 1 - J - c = 0 by linarith [F.cJ], zero_div]; ring

/-- The outline `C P E Q`. -/
theorem Frame.cpeq (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h1 : 0 < vp) (h2 : 0 < vg) (h3 : 0 < vp + ve)
    (h4 : 0 < m * ve + vg) (h5 : 0 < vp + (m * G + 1 - a) * ve + G * vg) (h6 : 0 < (1 - c - k) / J * vp + ve + vg)
    (h7 : 0 < N * vp + (N + m - a) * ve + vg) : HasOutline x (view x vp ve vg) ![2, 5, 4, 6] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by rw [U4]; exact mul_pos t40 h3
  refine outline_of F.W (ne_zero_of_pos P4) _ ![1, 4, 9, 6] ![2, 3, 8, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [view_pos F.Vs.u1 (by rw [div_one]; exact h5), P4, view_pos F.Vs.v4 h6, view_pos F.Vs.v1 (by rw [div_one]; exact h7)]
  · fin_cases j
    exacts [view_neg F.Vs.u2 (by rw [div_one]; linarith), view_neg F.Vs.u3 (by linarith), view_neg F.Vs.v3 (by linarith),
      view_neg F.Vs.v2 (by rw [div_one]; linarith)]

/-- The outline `C P E D Q`. -/
theorem Frame.cpedq (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h1 : vp < 0) (h2 : 0 < vg) (h3 : 0 < vp + ve)
    (h4 : 0 < m * ve + vg) (h5 : 0 < vp + (m * G + 1 - a) * ve + G * vg) 
    (h7 : 0 < N * vp + (N + m - a) * ve + vg) : HasOutline x (view x vp ve vg) ![2, 5, 4, 3, 6] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by rw [U4]; exact mul_pos t40 h3
  have P8 : 0 < ⟪V 3, view x vp ve vg⟫ := view_pos F.Vs.v3 (by linarith)
  refine outline_of F.W (ne_zero_of_pos P4) _ ![1, 4, 8, 8, 6] ![2, 3, 3, 7, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [view_pos F.Vs.u1 (by rw [div_one]; exact h5), P4, P8, P8, view_pos F.Vs.v1 (by rw [div_one]; exact h7)]
  · have N3 : ⟪U 3, view x vp ve vg⟫ < 0 := view_neg F.Vs.u3 (by linarith)
    have N7 : ⟪V 2, view x vp ve vg⟫ < 0 := view_neg F.Vs.v2 (by rw [div_one]; linarith)
    fin_cases j
    exacts [view_neg F.Vs.u2 (by rw [div_one]; linarith), N3, N3, N7, N7]

/-- The outline `C D E A P`. -/
theorem Frame.cdeap (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h1 : vp < 0) (h2 : 0 < vg) (h3 : vp + ve < 0)
    (h4 : 0 < m * ve + vg) (h5 : 0 < vp + (m * G + 1 - a) * ve + G * vg) (h6 : 0 < (1 - c - k) / J * vp + ve + vg)
    (h7 : 0 < R * vp + s1 * ve + vg) : HasOutline x (view x vp ve vg) ![2, 3, 4, 0, 5] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have N4 : ⟪U 4, view x vp ve vg⟫ < 0 := by rw [U4]; exact mul_neg_of_pos_of_neg t40 h3
  have N2 : ⟪U 2, view x vp ve vg⟫ < 0 := view_neg F.Vs.u2 (by rw [div_one]; linarith)
  have P7 : 0 < ⟪V 2, view x vp ve vg⟫ := view_pos F.Vs.v2 (by rw [div_one]; linarith)
  refine outline_of F.W (u := view x vp ve vg) (ne_zero_of_pos P7) _ ![7, 8, 9, 0, 1] ![2, 3, 4, 4, 2] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [P7, view_pos F.Vs.v3 (by linarith), view_pos F.Vs.v4 h6, view_pos F.Vs.u0 h7, view_pos F.Vs.u1 (by rw [div_one]; exact h5)]
  · fin_cases j
    exacts [N2, view_neg F.Vs.u3 (by linarith), N4, N4, N2]

/-- The outline `C D E A Q`. -/
theorem Frame.cdeaq (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h1 : 0 < vp) (h2 : vg < 0) (h3 : 0 < vp + ve)
    (h4 : m * ve + vg < 0) (h5 : (1 - c - k) / J * vp + ve + vg < 0) (h6 : 0 < H * vp + s0 * ve + vg)
    (h7 : 0 < N * vp + (N + m - a) * ve + vg) : HasOutline x (view x vp ve vg) ![2, 3, 4, 0, 6] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by rw [U4]; exact mul_pos t40 h3
  have N9 : ⟪V 4, view x vp ve vg⟫ < 0 := view_neg F.Vs.v4 h5
  have N7 : ⟪V 2, view x vp ve vg⟫ < 0 := view_neg F.Vs.v2 (by rw [div_one]; linarith)
  refine outline_of F.W (ne_zero_of_pos P4) _ ![2, 3, 4, 5, 6] ![7, 8, 9, 9, 7] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [view_pos F.Vs.u2 (by rw [div_one]; linarith), view_pos F.Vs.u3 (by linarith), P4, view_pos F.Vs.v0 h6,
      view_pos F.Vs.v1 (by rw [div_one]; exact h7)]
  · fin_cases j
    exacts [N7, view_neg F.Vs.v3 (by linarith), N9, N9, N7]

/-- The outline `A P E D Q`. -/
theorem Frame.apedq (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h1 : 0 < vp) (h2 : vg < 0) (h3 : vp + ve < 0)
    (h5 : (1 - c - k) / J * vp + ve + vg < 0) (h6 : 0 < H * vp + s0 * ve + vg)
    (h7 : 0 < R * vp + s1 * ve + vg) : HasOutline x (view x vp ve vg) ![0, 5, 4, 3, 6] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have N4 : ⟪U 4, view x vp ve vg⟫ < 0 := by rw [U4]; exact mul_neg_of_pos_of_neg t40 h3
  have P3 : 0 < ⟪U 3, view x vp ve vg⟫ := view_pos F.Vs.u3 (by linarith)
  have N8 : ⟪V 3, view x vp ve vg⟫ < 0 := view_neg F.Vs.v3 (by linarith)
  refine outline_of F.W (ne_zero_of_pos P3) _ ![0, 3, 3, 7, 5] ![4, 4, 8, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [view_pos F.Vs.u0 h7, P3, P3, view_pos F.Vs.v2 (by rw [div_one]; linarith), view_pos F.Vs.v0 h6]
  · fin_cases j
    exacts [N4, N4, N8, N8, view_neg F.Vs.v4 h5]

/-- The outline `A B C D E`. -/
theorem Frame.ring5 (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ}
    (p0 : 0 < R * vp + s1 * ve + vg) (p1 : 0 < vp + (m * G + 1 - a) * ve + G * vg) (p2 : m * ve + vg < 0) (p3 : vg < 0) (p4 : 0 < vp + ve)
    (n0 : H * vp + s0 * ve + vg < 0) (n1 : N * vp + (N + m - a) * ve + vg < 0) (n3 : 0 < vp) (n4 : (1 - c - k) / J * vp + ve + vg < 0) :
    HasOutline x (view x vp ve vg) ![0, 1, 2, 3, 4] := by
  obtain ⟨t4, t40, U4⟩ := F.u4
  have P4 : 0 < ⟪U 4, view x vp ve vg⟫ := by rw [U4]; exact mul_pos t40 p4
  refine outline_of F.W (ne_zero_of_pos P4) _ ![0, 1, 2, 3, 4] ![5, 6, 7, 8, 9] (fun j => ?_) (fun j => ?_) (by unfold ringFaces; decide)
  · fin_cases j
    exacts [view_pos F.Vs.u0 p0, view_pos F.Vs.u1 (by rw [div_one]; exact p1), view_pos F.Vs.u2 (by rw [div_one]; linarith),
      view_pos F.Vs.u3 (by linarith), P4]
  · fin_cases j
    exacts [view_neg F.Vs.v0 n0, view_neg F.Vs.v1 (by rw [div_one]; exact n1), view_neg F.Vs.v2 (by rw [div_one]; linarith),
      view_neg F.Vs.v3 (by linarith), view_neg F.Vs.v4 n4]

theorem Frame.indep (F : Frame x U V a m i d f J c k s1 R H s0 G N) {vp ve vg : ℝ} (h : view x vp ve vg = 0) : vp = 0 ∧ ve = 0 ∧ vg = 0 := by
  obtain ⟨t3, t30, U3⟩ := F.Vs.u3
  obtain ⟨q3, q30, V3⟩ := F.Vs.v3
  obtain ⟨t4, t40, U4⟩ := F.u4
  have h1 := U3 vp ve vg
  have h2 := V3 vp ve vg
  have h3 := U4 vp ve vg
  rw [h, inner_zero_right] at h1 h2 h3
  have eg : vg = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_left t30.ne')
  have ep : vp = 0 := neg_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left q30.ne')
  have es := (mul_eq_zero.1 h3.symm).resolve_left t40.ne'
  exact ⟨ep, by linarith, eg⟩

/-- **The first forced perpendicular**: `P - C` is perpendicular to `p - e` and `g`. -/
theorem Frame.first (F : Frame x U V a m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (a0 : 0 < a)
    {X S : ℝ} (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫)
    (W0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫) (S0 : 0 < S) (SX : S < X) (XA : X < J * X + c * S + k) (row : (a - 1) * X + S = m) :
    ⟪view x 1 (-1) 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0 ∧ ⟪view x 0 0 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0 := by
  have a0' := a0.ne'
  have gz : ⟪view x 0 0 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0 := by
    rw [gram, hX, hS]; field_simp; linear_combination ⟪x 6 - x 3, x 6 - x 3⟫ * row
  refine ⟨?_, gz⟩
  -- the depths at `g`
  have X0 : 0 < X := S0.trans SX
  have dg : ∀ v0 v1 v2 : ℝ, ⟪view x 0 0 1, view x v0 v1 v2⟫ = (v0 * X + v1 * S + v2) * ⟪x 6 - x 3, x 6 - x 3⟫ := fun v0 v1 v2 => by
    rw [gram, hX, hS]; ring
  have cz : (1 / a) * X + (-1 / a) * S + m / a = X := by field_simp; linear_combination -row
  have hc : ∀ y : ℝ, Continuous fun ε : ℝ => view x (-ε) (ε * y) 1 := fun y => contView (by fun_prop) (by fun_prop) (by fun_prop)
  have at0 : ∀ y : ℝ, view x (-0) (0 * y) 1 = view x 0 0 1 := fun y => by rw [neg_zero, zero_mul]
  have low : ∀ (y : ℝ) {j l : Fin 7} {u0 u1 u2 v0 v1 v2 : ℝ}, x j - x 3 = view x u0 u1 u2 → x l - x 3 = view x v0 v1 v2 →
      u0 * X + u1 * S + u2 < v0 * X + v1 * S + v2 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x (-ε) (ε * y) 1, x j⟫ < ⟪view x (-ε) (ε * y) 1, x l⟫ := by
    intro y j l u0 u1 u2 v0 v1 v2 hj hl h
    refine lowerEv (hc y) (diff hj hl) ?_
    rw [at0, dg]; exact mul_pos (by linarith) W0
  have split : ∀ (y ε : ℝ), ⟪view x (-ε) (ε * y) 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = ε * ⟪view x (-1) y 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := by
    intro y ε
    rw [gram] at gz ⊢; rw [gram]; linear_combination gz
  have dPC : x 5 - x 2 = view x (1 - 1 / a) (1 / a) (-(m / a)) := by
    rw [diff F.C F.P]; congr 1 <;> ring
  have dCP : x 2 - x 5 = view x (-(1 - 1 / a)) (-(1 / a)) (m / a) := by
    rw [diff F.P F.C]; congr 1 <;> ring
  have neg : ∀ u : ℝ³, ⟪u, view x (-(1 - 1 / a)) (-(1 / a)) (m / a)⟫ = -⟪u, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := fun u => by
    rw [← dCP, ← dPC, ← inner_neg_right, neg_sub]
  -- the signs next to `g`
  have m0 : 0 < m := F.W.pos.2.2.1
  have signs : ∀ y : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 0 < m * (ε * y) + 1 ∧ 0 < -ε + (m * G + 1 - a) * (ε * y) + G * 1 ∧
      0 < (1 - c - k) / J * -ε + ε * y + 1 ∧ 0 < N * -ε + (N + m - a) * (ε * y) + 1 ∧ 0 < R * -ε + s1 * (ε * y) + 1 := by
    intro y
    refine eventually_mem_nhdsWithin.and ((small (q := fun ε => m * (ε * y) + 1) (by fun_prop) (by simp)).and
      ((small (q := fun ε => -ε + (m * G + 1 - a) * (ε * y) + G * 1) (by fun_prop) (by simpa using F.G0)).and
      ((small (q := fun ε => (1 - c - k) / J * -ε + ε * y + 1) (by fun_prop) (by simp)).and
      ((small (q := fun ε => N * -ε + (N + m - a) * (ε * y) + 1) (by fun_prop) (by simp)).and
      (small (q := fun ε => R * -ε + s1 * (ε * y) + 1) (by fun_prop) (by simp))))))
  have hi : ∀ y : ℝ, 1 < y → 0 ≤ ⟪view x (-1) y 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := by
    intro y y1
    by_contra neg'
    rw [not_le] at neg'
    refine noPeak hL ![2, 5, 4, 3, 6] (by decide) (fun ε => view x (-ε) (ε * y) 1) ?_ 4 ![1, 0, 1, 2, 0] (by decide) (fun j j4 j0 => ?_)
    · filter_upwards [signs y] with ε ⟨e0, h4, h5, _, h7, _⟩
      exact F.cpedq (neg_neg_of_pos e0) one_pos (by nlinarith [mul_pos e0 (sub_pos.2 y1)]) h4 h5 h7
    · fin_cases j
      · exact absurd rfl (show (0 : Fin 5) ≠ 4 + 1 from j0)
      · change ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x (-ε) (ε * y) 1, x 5⟫ < ⟪view x (-ε) (ε * y) 1, x 2⟫
        filter_upwards [eventually_mem_nhdsWithin] with ε (e0 : 0 < ε)
        refine lower dCP ?_
        rw [neg, split]; exact neg_pos.2 (mul_neg_of_pos_of_neg e0 neg')
      · exact low y F.E F.P (by linarith)
      · exact low y F.D F.E (by linarith)
      · exact absurd rfl (show (4 : Fin 5) ≠ 4 from j4)
  have lo : ∀ y : ℝ, y < 1 → ⟪view x (-1) y 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ ≤ 0 := by
    intro y y1
    by_contra pos'
    rw [not_le] at pos'
    refine noPeak hL ![2, 3, 4, 0, 5] (by decide) (fun ε => view x (-ε) (ε * y) 1) ?_ 3 ![4, 0, 3, 4, 0] (by decide) (fun j j3 j4 => ?_)
    · filter_upwards [signs y] with ε ⟨e0, h4, h5, h6, _, h7⟩
      exact F.cdeap (neg_neg_of_pos e0) one_pos (by nlinarith [mul_pos e0 (sub_pos.2 y1)]) h4 h5 h6 h7
    · fin_cases j
      · change ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x (-ε) (ε * y) 1, x 2⟫ < ⟪view x (-ε) (ε * y) 1, x 5⟫
        filter_upwards [eventually_mem_nhdsWithin] with ε (e0 : 0 < ε)
        refine lower dPC ?_
        rw [split]; exact mul_pos e0 pos'
      · exact low y F.D F.C (by rw [cz]; linarith)
      · exact low y F.E F.A (by linarith)
      · exact absurd rfl (show (3 : Fin 5) ≠ 3 from j3)
      · exact absurd rfl (show (4 : Fin 5) ≠ 3 + 1 from j4)
  have lin : ∀ y : ℝ, ⟪view x (-1) y 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ =
      ⟪view x (-1) 0 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ + y * ⟪view x 0 1 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := by
    intro y; rw [gram, gram, gram]; ring
  have z := between (fun y h => (hi y h).trans_eq (lin y)) (fun y h => (lin y).symm.trans_le (lo y h))
  have e : ⟪view x 1 (-1) 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = -(⟪view x (-1) 0 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫
      + ⟪view x 0 1 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫) := by
    rw [gram, gram, gram]; ring
  rw [e, z, neg_zero]

/-- **The second forced perpendicular**: `A - Q` is perpendicular to `p - e` and `g`. -/
theorem Frame.second (F : Frame x U V a m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (ma : m < a)
    {X S : ℝ} (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫)
    (W0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫) (SX : S < X) (X0 : 0 < X) (hM : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫) (Hs : s0 < H) (Rs : s1 < R)
    (PC : ⟪view x 1 (-1) 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0) (gC : ⟪view x 0 0 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0) :
    ⟪view x 1 (-1) 0, view x J c (k - 1)⟫ = 0 ∧ ⟪view x 0 0 1, view x J c (k - 1)⟫ = 0 := by
  obtain ⟨a0, -, m0, k0, -, -, -, -⟩ := F.W.pos
  have c0 := F.W.c0
  have J0 : 0 < J := F.W.pos.2.2.2.2.1.trans F.W.iJ
  have I1 : (1 - c - k) / J < 1 := by rw [div_lt_one J0]; linarith [F.cJ]
  have pe0 : 0 < ⟪view x 1 (-1) 0, view x 1 (-1) 0⟫ := real_inner_self_pos.2 fun h => one_ne_zero (F.indep h).1
  have wg : ∀ t : ℝ, ⟪view x 1 (-1) (-t), view x 0 0 1⟫ = (X - S - t) * ⟪x 6 - x 3, x 6 - x 3⟫ := fun t => by
    rw [gram, hX, hS]; ring
  have wv : ∀ (t : ℝ) (y : ℝ³), ⟪view x 1 (-1) (-t), y⟫ = ⟪view x 1 (-1) 0, y⟫ - t * ⟪view x 0 0 1, y⟫ := fun t y => by
    have e : view x 1 (-1) (-t) = view x 1 (-1) 0 - t • view x 0 0 1 := by unfold view; module
    rw [e, inner_sub_left, real_inner_smul_left]
  have wPC : ∀ t : ℝ, ⟪view x 1 (-1) (-t), view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0 := fun t => by rw [wv, PC, gC]; ring
  -- depths which are positive at `t = 0`
  have pC : 0 < ⟪view x 1 (-1) 0, view x (1 / a) (-1 / a) (m / a)⟫ := by
    have e : view x (1 / a) (-1 / a) (m / a) = view x 1 0 0 - view x (1 - 1 / a) (1 / a) (-(m / a)) := by unfold view; module
    rw [e, inner_sub_right, PC, sub_zero, gram]
    have cs := real_inner_mul_inner_self_le (x 5 - x 3) (x 6 - x 3)
    rw [hX] at cs
    have T : X ^ 2 * ⟪x 6 - x 3, x 6 - x 3⟫ ≤ ⟪x 5 - x 3, x 5 - x 3⟫ := le_of_mul_le_mul_right (by linear_combination cs) W0
    rw [hX] at hM ⊢
    linarith [mul_pos (mul_pos X0 (sub_pos.2 SX)) W0]
  have pA : 0 < ⟪view x 1 (-1) 0, view x J (c - 1) k⟫ := by
    have e : view x J (c - 1) k = J • view x 1 (-1) 0 + k • view x 0 0 1 := by
      rw [show c - 1 = -J by linarith [F.cJ]]; unfold view; module
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, gram (x := x) 1 (-1) 0 0 0 1, hX, hS]
    linarith [mul_pos J0 pe0, mul_pos (mul_pos k0 (sub_pos.2 SX)) W0]
  have key : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪view x 1 (-1) (-t), view x J c (k - 1)⟫ = 0 := by
    have cw : Continuous fun t : ℝ => view x 1 (-1) (-t) := contView (by fun_prop) (by fun_prop) (by fun_prop)
    have ev : ∀ y : ℝ³, 0 < ⟪view x 1 (-1) 0, y⟫ → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪view x 1 (-1) (-t), y⟫ := fun y h =>
      small (q := fun t => ⟪view x 1 (-1) (-t), y⟫) (cw.inner continuous_const) (by simpa only [neg_zero] using h)
    filter_upwards [eventually_mem_nhdsWithin, ev _ pC, ev _ pA, ev _ pe0, small (q := fun t => X - S - t) (by fun_prop) (by simpa using SX),
      small (q := fun t => H - s0 - t) (by fun_prop) (by simpa using Hs), small (q := fun t => a - m - t) (by fun_prop) (by simpa using ma),
      small (q := fun t => R - s1 - t) (by fun_prop) (by simpa using Rs)] with t (t0 : 0 < t) qC qA qP qQ qH qa qR
    have dC : ⟪view x 1 (-1) (-t), x 3⟫ < ⟪view x 1 (-1) (-t), x 2⟫ := lower (diff F.D F.C) (by simpa only [sub_zero] using qC)
    have dA : ⟪view x 1 (-1) (-t), x 4⟫ < ⟪view x 1 (-1) (-t), x 0⟫ := lower (diff F.E F.A) (by simpa only [sub_zero] using qA)
    have dP : ⟪view x 1 (-1) (-t), x 4⟫ < ⟪view x 1 (-1) (-t), x 5⟫ := lower (diff F.E F.P) (by simpa only [sub_zero, zero_sub] using qP)
    have dQ : ⟪view x 1 (-1) (-t), x 3⟫ < ⟪view x 1 (-1) (-t), x 6⟫ :=
      lower (diff F.D F.Q) (by simp only [sub_zero]; rw [wg]; exact mul_pos qQ W0)
    have le1 : 0 ≤ ⟪view x 1 (-1) (-t), view x J c (k - 1)⟫ := by
      by_contra neg'
      rw [not_le] at neg'
      have cw' : Continuous fun ε : ℝ => view x 1 (-1 + ε) (-t) := contView (by fun_prop) (by fun_prop) (by fun_prop)
      have pers : ∀ {j l : Fin 7}, ⟪view x 1 (-1) (-t), x j⟫ < ⟪view x 1 (-1) (-t), x l⟫ →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x 1 (-1 + ε) (-t), x j⟫ < ⟪view x 1 (-1 + ε) (-t), x l⟫ := by
        intro j l h
        have h' := small (q := fun ε => ⟪view x 1 (-1 + ε) (-t), x l - x j⟫) (cw'.inner continuous_const)
          (by simp only [add_zero, inner_sub_right]; linarith)
        exact h'.mono fun _ q => by rw [inner_sub_right] at q; linarith
      have dAQ : ⟪view x 1 (-1) (-t), x 0⟫ < ⟪view x 1 (-1) (-t), x 6⟫ := by
        have e : x 0 - x 6 = view x J c (k - 1) := by rw [diff F.Q F.A]; simp
        have := inner_sub_right (𝕜 := ℝ) (view x 1 (-1) (-t)) (x 0) (x 6)
        rw [e] at this; linarith
      refine noPeak hL ![2, 3, 4, 0, 6] (by decide) (fun ε => view x 1 (-1 + ε) (-t)) ?_ 4 ![1, 0, 3, 4, 0] (by decide) (fun j j4 j0 => ?_)
      · filter_upwards [eventually_mem_nhdsWithin, small (q := fun ε => -(m * (-1 + ε) + -t)) (by fun_prop) (by simp; linarith),
          small (q := fun ε => -((1 - c - k) / J * 1 + (-1 + ε) + -t)) (by fun_prop) (by simp; linarith),
          small (q := fun ε => H * 1 + s0 * (-1 + ε) + -t) (by fun_prop) (by simp; linarith),
          small (q := fun ε => N * 1 + (N + m - a) * (-1 + ε) + -t) (by fun_prop) (by simp; linarith)] with ε (e0 : 0 < ε) h4 h5 h6 h7
        exact F.cdeaq one_pos (neg_neg_of_pos t0) (by linarith) (by linarith) (by linarith) h6 h7
      · fin_cases j
        · exact absurd rfl (show (0 : Fin 5) ≠ 4 + 1 from j0)
        · exact pers dC
        · exact pers dA
        · exact pers dAQ
        · exact absurd rfl (show (4 : Fin 5) ≠ 4 from j4)
    have le2 : ⟪view x 1 (-1) (-t), view x J c (k - 1)⟫ ≤ 0 := by
      by_contra pos'
      rw [not_le] at pos'
      have cw' : Continuous fun ε : ℝ => view x 1 (-1 - ε) (-t) := contView (by fun_prop) (by fun_prop) (by fun_prop)
      have pers : ∀ {j l : Fin 7}, ⟪view x 1 (-1) (-t), x j⟫ < ⟪view x 1 (-1) (-t), x l⟫ →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x 1 (-1 - ε) (-t), x j⟫ < ⟪view x 1 (-1 - ε) (-t), x l⟫ := by
        intro j l h
        have h' := small (q := fun ε => ⟪view x 1 (-1 - ε) (-t), x l - x j⟫) (cw'.inner continuous_const)
          (by simp only [sub_zero, inner_sub_right]; linarith)
        exact h'.mono fun _ q => by rw [inner_sub_right] at q; linarith
      have dQA : ⟪view x 1 (-1) (-t), x 6⟫ < ⟪view x 1 (-1) (-t), x 0⟫ := by
        have e : x 0 - x 6 = view x J c (k - 1) := by rw [diff F.Q F.A]; simp
        have := inner_sub_right (𝕜 := ℝ) (view x 1 (-1) (-t)) (x 0) (x 6)
        rw [e] at this; linarith
      refine noPeak hL ![0, 5, 4, 3, 6] (by decide) (fun ε => view x 1 (-1 - ε) (-t)) ?_ 0 ![1, 0, 1, 4, 0] (by decide) (fun j j0 j1 => ?_)
      · filter_upwards [eventually_mem_nhdsWithin, small (q := fun ε => -((1 - c - k) / J * 1 + (-1 - ε) + -t)) (by fun_prop) (by simp; linarith),
          small (q := fun ε => H * 1 + s0 * (-1 - ε) + -t) (by fun_prop) (by simp; linarith),
          small (q := fun ε => R * 1 + s1 * (-1 - ε) + -t) (by fun_prop) (by simp; linarith)] with ε (e0 : 0 < ε) h5 h6 h7
        exact F.apedq one_pos (neg_neg_of_pos t0) (by linarith) (by linarith) h6 h7
      · fin_cases j
        · exact absurd rfl (show (0 : Fin 5) ≠ 0 from j0)
        · exact absurd rfl (show (1 : Fin 5) ≠ 0 + 1 from j1)
        · exact pers dP
        · exact pers dQ
        · exact pers dQA
    exact le_antisymm le2 le1
  have lin : ∀ t : ℝ, ⟪view x 1 (-1) (-t), view x J c (k - 1)⟫ = ⟪view x 1 (-1) 0, view x J c (k - 1)⟫ - t * ⟪view x 0 0 1, view x J c (k - 1)⟫ :=
    fun t => wv t _
  have z1 : ⟪view x 1 (-1) 0, view x J c (k - 1)⟫ = 0 := by
    have cl : Continuous fun t : ℝ => ⟪view x 1 (-1) 0, view x J c (k - 1)⟫ - t * ⟪view x 0 0 1, view x J c (k - 1)⟫ := by fun_prop
    have h := (cl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [zero_mul, sub_zero] at h
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (key.mono fun t q => q.symm.trans (lin t)))
  refine ⟨z1, ?_⟩
  obtain ⟨t, q, t0 : 0 < t⟩ := (key.and eventually_mem_nhdsWithin).exists
  rw [lin, z1, zero_sub, neg_eq_zero] at q
  exact (mul_eq_zero.1 q).resolve_left t0.ne'

/-- **The exceptional ring.** If `A - Q` and `P - C` are both perpendicular to the parallel faces, then they are equal, and the view along them has
the outline `ABCDE` with one peak. -/
theorem Frame.ringEnd (F : Frame x U V a m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (a1 : 1 < a) (ma : m < a)
    (es : J * H + c * s0 + k = 1) (H1 : H < 1) (N1 : N < 1) (G1 : G < 1) (C0 : m - s1 < R * (a - 1))
    (PC : ⟪view x 1 (-1) 0, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0) (gC : ⟪view x 0 0 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ = 0)
    (PA : ⟪view x 1 (-1) 0, view x J c (k - 1)⟫ = 0) (gA : ⟪view x 0 0 1, view x J c (k - 1)⟫ = 0) : False := by
  have a0 : 0 < a := zero_lt_one.trans a1
  have a0' := a0.ne'
  have J0 : 0 < J := F.W.pos.2.2.2.2.1.trans F.W.iJ
  -- the two vectors are equal
  have ez : view x (J - 1 + 1 / a) (-(J - 1 + 1 / a)) (k - 1 + m / a) = view x J c (k - 1) - view x (1 - 1 / a) (1 / a) (-(m / a)) := by
    rw [show c = 1 - J by linarith [F.cJ]]; unfold view; module
  have ez' : view x (J - 1 + 1 / a) (-(J - 1 + 1 / a)) (k - 1 + m / a) = (J - 1 + 1 / a) • view x 1 (-1) 0 + (k - 1 + m / a) • view x 0 0 1 := by
    unfold view; module
  have z0 : view x (J - 1 + 1 / a) (-(J - 1 + 1 / a)) (k - 1 + m / a) = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
    nth_rw 1 [ez']
    rw [ez, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right, PA, PC, gA, gC]
    ring
  obtain ⟨e1, -, e3⟩ := F.indep z0
  have eJ : J = (a - 1) / a := by field_simp; field_simp at e1; linear_combination e1
  have ek : k = (a - m) / a := by field_simp; field_simp at e3; linear_combination e3
  have ec : c = 1 / a := by
    have := F.cJ
    rw [eJ] at this; field_simp at this ⊢; linear_combination this
  have I : (1 - c - k) / J = (m - 1) / (a - 1) := by
    have := (sub_pos.2 a1).ne'
    rw [eJ, ek, ec]; field_simp; ring
  have Hm : H * (a - 1) + s0 = m := by
    rw [eJ, ek, ec] at es; field_simp at es; linear_combination es
  have I1 : (m - 1) / (a - 1) < 1 := by rw [div_lt_one (sub_pos.2 a1)]; linarith
  have I0 : (m - 1) / (a - 1) * (a - 1) = m - 1 := div_mul_cancel₀ _ (sub_pos.2 a1).ne'
  -- depths
  have dP0 : view x (1 - 1 / a) (1 / a) (-(m / a)) ≠ 0 := fun h => by
    have := (F.indep h).2.1
    exact (one_div_pos.2 a0).ne' this
  have δ0 := (real_inner_self_pos.2 dP0)
  generalize hz : view x (1 - 1 / a) (1 / a) (-(m / a)) = z at δ0 PC gC
  have pe : ⟪x 4 - x 3, z⟫ = ⟪x 5 - x 3, z⟫ := by
    have e : view x 1 (-1) 0 = (x 5 - x 3) - (x 4 - x 3) := by unfold view; module
    rw [e, inner_sub_left] at PC; linarith
  have gz : ⟪x 6 - x 3, z⟫ = 0 := by
    have e : view x 0 0 1 = x 6 - x 3 := by unfold view; module
    rwa [e] at gC
  have zz : ⟪z, z⟫ = ⟪x 5 - x 3, z⟫ := by
    have e : ⟪z, z⟫ = ⟪z, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := by rw [hz]
    rw [e, inner_view, real_inner_comm (x 5 - x 3), real_inner_comm (x 4 - x 3), real_inner_comm (x 6 - x 3), pe, gz]
    field_simp; ring
  generalize hδ : ⟪x 5 - x 3, z⟫ = δ at zz pe
  rw [zz] at δ0
  have ws : view x (a - 1) 1 (-m) = a • z := by
    rw [← hz]; unfold view; match_scalars <;> field_simp
  have dep : ∀ v0 v1 v2 : ℝ, ⟪view x (a - 1) 1 (-m), view x v0 v1 v2⟫ = a * ((v0 + v1) * δ) := by
    intro v0 v1 v2
    rw [ws, real_inner_smul_left, inner_view, real_inner_comm (x 5 - x 3), real_inner_comm (x 4 - x 3), real_inner_comm (x 6 - x 3), pe, gz, hδ]
    ring
  -- the views
  have cw : Continuous fun ε : ℝ => view x (a - 1 + ε) 1 (-m - ε) := contView (by fun_prop) (by fun_prop) (by fun_prop)
  have low : ∀ {j l : Fin 7} {u0 u1 u2 v0 v1 v2 : ℝ}, x j - x 3 = view x u0 u1 u2 → x l - x 3 = view x v0 v1 v2 →
      u0 + u1 < v0 + v1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ⟪view x (a - 1 + ε) 1 (-m - ε), x j⟫ < ⟪view x (a - 1 + ε) 1 (-m - ε), x l⟫ := by
    intro j l u0 u1 u2 v0 v1 v2 hj hl h
    refine lowerEv cw (diff hj hl) ?_
    simp only [add_zero, sub_zero]
    rw [dep]
    exact mul_pos a0 (mul_pos (by linarith) δ0)
  have d0 := F.W.d0
  have m0 : 0 < m := F.W.pos.2.2.1
  have di : d < i := by simpa using F.W.pos.2.2.2.2.2.1
  have i1 : i < 1 := F.W.iJ.trans F.W.J1
  have A1 : J + c = 1 := F.cJ
  have C1 : 1 / a + -1 / a = 0 := by ring
  refine noPeak hL ![0, 1, 2, 3, 4] (by decide) (fun ε => view x (a - 1 + ε) 1 (-m - ε)) ?_ 4 ![1, 0, 1, 4, 0] (by decide) (fun j j4 j0 => ?_)
  · have p0 : 0 < R * (a - 1) + s1 - m := by linarith
    filter_upwards [eventually_mem_nhdsWithin, small (q := fun ε => R * (a - 1 + ε) + s1 * 1 + (-m - ε)) (by fun_prop) (by simp; linarith)] with ε (e0 : 0 < ε) q0
    have n0 : H * (a - 1 + ε) + s0 * 1 + (-m - ε) < 0 := by
      linear_combination mul_pos e0 (sub_pos.2 H1) + Hm
    have n1 : N * (a - 1 + ε) + (N + m - a) * 1 + (-m - ε) < 0 := by
      linear_combination mul_pos (show 0 < a + ε by linarith) (sub_pos.2 N1)
    have p1 : 0 < a - 1 + ε + (m * G + 1 - a) * 1 + G * (-m - ε) := by
      linear_combination mul_pos e0 (sub_pos.2 G1)
    have n4 : (1 - c - k) / J * (a - 1 + ε) + 1 + (-m - ε) < 0 := by
      rw [I]; linear_combination mul_pos e0 (sub_pos.2 I1) + I0
    exact F.ring5 q0 p1 (by linarith) (by linarith) (by linarith) n0 n1 (by linarith) n4
  · fin_cases j
    · exact absurd rfl (show (0 : Fin 5) ≠ 4 + 1 from j0)
    · exact low F.B F.A (by linarith)
    · exact low F.C F.B (by linarith)
    · exact low F.D F.E (by norm_num)
    · exact absurd rfl (show (4 : Fin 5) ≠ 4 from j4)

/-- The four rows of the outline `C P E Q` next to a view. -/
theorem Frame.cpeqRow (F : Frame x U V a m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) :
    ∀ {u0 u1 u2 : ℝ → ℝ}, Continuous u0 → Continuous u1 → Continuous u2 →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (u1 ε) (u2 ε)) ![2, 5, 4, 6]) → ∀ (j : Fin 4) {z0 z1 z2 : ℝ},
      0 < form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j (u0 0) (u1 0) (u2 0) →
      (∀ l, 0 ≤ form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] l z0 z1 z2) →
      0 ≤ ⟪view x (u0 0) (u1 0) (u2 0), view x z0 z1 z2⟫ := by
    intro u0 u1 u2 c0' c1' c2' ho j z0 z1 z2 pos hz
    refine row_lim (r := ![2, 5, 4, 6]) (by decide) hL ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] (fun l => ?_) c0' c1' c2' ho j pos hz
    fin_cases l
    exacts [F.C, F.P, F.E, F.Q]

set_option linter.unusedTactic false in
/-- In the tied branch, `S < X`. -/
theorem Frame.strict (F : Frame x U V a m i d f J c k s1 R H s0 G N) (hL : ¬ IsLocallyRupert (univ.image x)) (a0 : 0 < a) (m0 : 0 < m) (ma : m < a) (L1 : 0 < f - d * m)
    (u0 : (a - 1) * f ≤ (1 - i) * m) (hG : G * (1 * f - d * m) = 1 * (1 - i) - d * (a - 1)) {X S : ℝ}
    (hX : ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫) (hS : ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫)
    (hM : ⟪x 4 - x 3, x 5 - x 3⟫ ≤ S * ⟪x 5 - x 3, x 6 - x 3⟫) (SXle : S ≤ X) : S < X := by
  have G0 := F.G0
  have J0 : 0 < J := F.W.pos.2.2.2.2.1.trans F.W.iJ
  have c0 := F.W.c0
  have cpeq : ∀ {u0 u1 u2 : ℝ → ℝ}, Continuous u0 → Continuous u1 → Continuous u2 →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (u1 ε) (u2 ε)) ![2, 5, 4, 6]) → ∀ (j : Fin 4) {z0 z1 z2 : ℝ},
      0 < form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j (u0 0) (u1 0) (u2 0) →
      (∀ l, 0 ≤ form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] l z0 z1 z2) →
      0 ≤ ⟪view x (u0 0) (u1 0) (u2 0), view x z0 z1 z2⟫ := F.cpeqRow hL
  refine lt_of_le_of_ne SXle fun e => ?_
  subst e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℝ, 1 ≤ t ∧ -(N + m - a) < t := ⟨|N + m - a| + 1, by linarith [abs_nonneg (N + m - a)], by linarith [neg_le_abs (N + m - a)]⟩
  have u1' : 0 ≤ m * G + 1 - a := by
    have e : (m * G + 1 - a) * (f - d * m) = (1 - i) * m - (a - 1) * f := by linear_combination m * hG
    exact nonneg_of_mul_nonneg_left (b := f - d * m) (by rw [e]; linarith) L1
  have ho : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x ε 1 t) ![2, 5, 4, 6] := by
    filter_upwards [eventually_mem_nhdsWithin, small (q := fun ε => (1 - c - k) / J * ε + 1 + t) (by fun_prop) (by simp; linarith),
      small (q := fun ε => N * ε + (N + m - a) * 1 + t) (by fun_prop) (by simp; linarith)] with ε (e0 : 0 < ε) h6 h7
    refine F.cpeq e0 (by linarith) (by linarith) (by linarith) ?_ h6 h7
    have := mul_pos G0 (show 0 < t by linarith)
    linarith
  have r := cpeq (u0 := fun ε => ε) (u1 := fun _ => 1) (u2 := fun _ => t) continuous_id continuous_const continuous_const ho 1
    (z0 := 1) (z1 := -1) (z2 := 0) (by norm_num [form]; linarith) (fun l => by fin_cases l <;> simp [form] <;> (try field_simp) <;> (try ring_nf) <;> (try nlinarith [mul_pos m0 a0]))
  rw [gram, hX, hS] at r
  have hYM : ⟪x 4 - x 3, x 4 - x 3⟫ ≤ ⟪x 4 - x 3, x 5 - x 3⟫ := by linear_combination r
  have ind : (x 4 - x 3) - S • (x 6 - x 3) ≠ 0 := fun h => by
    have e : view x 0 1 (-S) = (x 4 - x 3) - S • (x 6 - x 3) := by unfold view; module
    exact one_ne_zero (F.indep (e.trans h)).2.1
  have cs := real_inner_self_pos.2 ind
  have ex : ∀ p q : ℝ³, ⟪p - S • q, p - S • q⟫ = ⟪p, p⟫ - 2 * S * ⟪p, q⟫ + S ^ 2 * ⟪q, q⟫ := fun p q => by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm p q]
    ring
  rw [ex, hS] at cs
  rw [hX] at hM
  linarith only [cs, hYM, hM]

set_option linter.unusedTactic false in
/-- **The branch with a tied view.** -/
theorem tied (W : Ring x U V a 1 m i d f J c k) (Lb : ApexEdgeHeights.Numbers a 1 m i d f J c k H s0 s1) (hL : ¬ IsLocallyRupert (univ.image x))
    (cJ : J + c = 1) (ma : m < a) (hn : (m - a + 1) * c ≤ c - k) (Hs : s0 < H) (u0 : (a - 1) * f ≤ (1 - i) * m) : False := by
  obtain ⟨a0, -, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have K := Lb.K
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have L1 : 0 < f - d * m := by simpa using L0
  have id : d < i := by simpa using di
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (1 * f - d * m) = 1 * (1 - i) - d * (a - 1) := ⟨(1 * (1 - i) - d * (a - 1)) / (1 * f - d * m), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * 1 - d) = 1 * (1 - f) + d * (m - a) := ⟨(1 * (1 - f) + d * (m - a)) / (i * 1 - d), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨R1, Vs, -⟩ := faces W Lb.es hR Lb.e2 Lb.e1 hG hN
  have G0 : 0 < G := pos_of_mul_pos_left (b := 1 * f - d * m) (by rw [hG]; exact K) (by linarith)
  have F : Frame x U V a m i d f J c k s1 R H s0 G N :=
    { W := W, Vs := Vs, cJ := cJ, G0 := G0
      A := by rw [W.hA]; rfl
      B := by rw [W.hB]; unfold view; module
      C := by
        have h := back W
        exact h
      D := by unfold view; module
      E := by unfold view; module
      P := by unfold view; module
      Q := by unfold view; module }
  -- `C` is below the face `015`
  have C0 : m - s1 < R * (a - 1) := by
    obtain ⟨t, t0, h⟩ := Vs.u0
    have o : ⟪U 0, x 2 - x 5⟫ < 0 := off W.a0 2 5
    rw [diff F.P F.C, h] at o
    have q : R * (1 / a - 1) + s1 * (-1 / a - 0) + (m / a - 0) < 0 := by
      by_contra c'
      exact absurd o (not_lt.2 (mul_nonneg t0.le (not_lt.1 c')))
    have e : R * (1 / a - 1) + s1 * (-1 / a - 0) + (m / a - 0) = (m - s1 - R * (a - 1)) / a := by field_simp; ring
    rw [e, div_neg_iff] at q
    rcases q with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  have mb : s1 < m := by simpa using Lb.mb
  have a1 : 1 < a := by
    have : 0 < R * (a - 1) := by linarith
    linarith [pos_of_mul_pos_right this (by linarith : (0 : ℝ) ≤ R)]
  -- the letters of the metric
  have W0 : 0 < ⟪x 6 - x 3, x 6 - x 3⟫ := by
    refine real_inner_self_pos.2 fun h => Δ ?_
    rw [h]; simp [det3]
  obtain ⟨X, hX⟩ : ∃ X, ⟪x 5 - x 3, x 6 - x 3⟫ = X * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨S, hS⟩ : ∃ S, ⟪x 4 - x 3, x 6 - x 3⟫ = S * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪x 2 - x 3, x 6 - x 3⟫ = Z * ⟪x 6 - x 3, x 6 - x 3⟫ := ⟨_, (div_mul_cancel₀ _ W0.ne').symm⟩
  obtain ⟨X0, XS, XZ, -, sS, Ss, hM⟩ := ApexEdgeHeights.heights W Lb hL hX hZ hS
  have s10 := Lb.s10
  have S0 : 0 < S := s10.trans_le sS
  have cpeq : ∀ {u0 u1 u2 : ℝ → ℝ}, Continuous u0 → Continuous u1 → Continuous u2 →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x (u0 ε) (u1 ε) (u2 ε)) ![2, 5, 4, 6]) → ∀ (j : Fin 4) {z0 z1 z2 : ℝ},
      0 < form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j (u0 0) (u1 0) (u2 0) →
      (∀ l, 0 ≤ form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] l z0 z1 z2) →
      0 ≤ ⟪view x (u0 0) (u1 0) (u2 0), view x z0 z1 z2⟫ := F.cpeqRow hL
  have at_g : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline x (view x ε 0 1) ![2, 5, 4, 6] := by
    filter_upwards [eventually_mem_nhdsWithin, small (q := fun ε => ε + (m * G + 1 - a) * 0 + G * 1) (by fun_prop) (by simpa using G0),
      small (q := fun ε => (1 - c - k) / J * ε + 0 + 1) (by fun_prop) (by simp),
      small (q := fun ε => N * ε + (N + m - a) * 0 + 1) (by fun_prop) (by simp)] with ε (e0 : 0 < ε) h5 h6 h7
    exact F.cpeq e0 one_pos (by linarith) (by linarith) h5 h6 h7
  have a1a : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one a0]; exact a1
  have ai : 0 < 1 / a := one_div_pos.2 a0
  have mai : m / a < 1 := (div_lt_one a0).2 ma
  have r1 := cpeq (u0 := fun ε => ε) (u1 := fun _ => 0) (u2 := fun _ => 1) continuous_id continuous_const continuous_const at_g
  have P0 : ∀ j : Fin 4, j = 1 → 0 < form ![![1 / a, -1 / a, m / a], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j 0 0 1 := by
    rintro j rfl; norm_num [form]
  have rowC : 0 ≤ ⟪view x 0 0 1, view x (1 - 1 / a) (1 / a) (-(m / a))⟫ := by
    refine r1 1 (P0 1 rfl) fun l => ?_
    fin_cases l <;> simp [form] <;> (try field_simp) <;> (try ring_nf) <;> (try nlinarith [mul_pos m0 a0])
  have rowE : 0 ≤ ⟪view x 0 0 1, view x 1 (-1) 0⟫ := by
    refine r1 1 (P0 1 rfl) fun l => ?_
    fin_cases l <;> simp [form] <;> (try field_simp) <;> (try ring_nf) <;> (try nlinarith [mul_pos m0 a0])
  have eC : (a - 1) * X + S = m := by
    rw [gram, hX, hS] at rowC
    have e : (a - 1) * X + S - m = a * ((1 - 1 / a) * X + 1 / a * S - m / a) := by field_simp
    have : 0 ≤ (1 - 1 / a) * X + 1 / a * S - m / a :=
      nonneg_of_mul_nonneg_left (b := ⟪x 6 - x 3, x 6 - x 3⟫) (by linear_combination rowC) W0
    have := mul_nonneg a0.le this
    linarith
  have SXle : S ≤ X := by
    rw [gram, hX, hS] at rowE
    have : 0 ≤ X - S := nonneg_of_mul_nonneg_left (b := ⟪x 6 - x 3, x 6 - x 3⟫) (by linear_combination rowE) W0
    linarith
  have SX : S < X := F.strict hL a0 m0 ma L1 u0 hG hX hS hM SXle
  -- the vertex `0`
  have R' : c * R = c * s1 + k := by
    have es := Lb.es
    rw [show J = 1 - c by linarith] at es
    have h : (1 - i) * (c * R - c * s1 - k) = 0 := by linear_combination c * hR - es
    linarith [(mul_eq_zero.1 h).resolve_left j0.ne']
  have XA : X < J * X + c * S + k := by
    have s1q : c - k < c * s1 := by
      have := mul_lt_mul_of_pos_left R1 c0
      linarith
    have nS : m - a + 1 < S := by
      have : c * (m - a + 1) < c * S := by linarith [mul_le_mul_of_nonneg_left sS c0.le]
      exact lt_of_mul_lt_mul_left this c0.le
    have X1 : X < 1 := by
      have : (a - 1) * X < (a - 1) * 1 := by linarith
      exact lt_of_mul_lt_mul_left this (sub_pos.2 a1).le
    have h1 : c * (X - S) < c * (1 - S) := mul_lt_mul_of_pos_left (by linarith) c0
    have h2 : c * (1 - S) ≤ k := by linarith [mul_le_mul_of_nonneg_left sS c0.le]
    rw [show J = 1 - c by linarith]
    linarith
  obtain ⟨PC, gC⟩ := F.first hL a0 hX hS W0 S0 SX XA eC
  have s1R : s1 < R := by linarith [Vs.ss, Vs.s01]
  obtain ⟨PA, gA⟩ := F.second hL ma hX hS W0 SX (S0.trans SX) hM Hs s1R PC gC
  have H1 : H < 1 := by
    obtain ⟨t, t0, h⟩ := Vs.v0
    have o : ⟪V 0, x 5 - x 6⟫ < 0 := off W.b0 5 6
    rw [diff F.Q F.P, h] at o
    by_contra c'
    exact absurd o (not_lt.2 (mul_nonneg t0.le (by linarith)))
  exact F.ringEnd hL a1 ma Lb.e1 H1 Vs.N1 Vs.G1 C0 PC gC PA gA

/-! ## The three cases -/

open MinimalityExtra.EdgeViewOfABipyramid (rename)

theorem det3_view (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) : det3 (view x a0 a1 a2) (view x b0 b1 b2) (view x c0 c1 c2) =
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) := by
  simp only [view, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `n > q`, first numbering `B A E D C P Q`. -/
theorem parallel1 (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1) (ma : m < a) (Jk : J * m < k) (ca : c * a < c * m + k)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (Hs : s0 < H + m) : IsLocallyRupert (univ.image x) := by
  have a0 := W.pos.1
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := W.pos.2.2.2.2.1.trans W.iJ
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 5, 6]
  have hσ : Function.Injective σ := by decide
  have hm : x 5 - x 3 = a • (x 2 - x 3) + (x 4 - x 3) - m • (x 6 - x 3) := by simpa only [one_smul] using W.hm
  have he : x 4 - x 3 = (x 5 - x 3) - a • (x 2 - x 3) + m • (x 6 - x 3) := by rw [hm]; module
  have eJ : J = 1 - c := by linarith
  have last : (i - d) + (f - d * m) < 1 + (i - d) * (c * m + k) := by
    have i0 := W.pos.2.2.2.2.1
    have h := mul_pos (add_pos (mul_pos i0 c0) (mul_pos d0 J0)) (show 0 < H + m - s0 by linarith)
    have e : 1 + (i - d) * (c * m + k) - (i - d) - (f - d * m) = (i * c + d * J) * (H + m - s0) := by
      rw [eJ] at e1 ⊢
      linear_combination -e2 - (d - i) * e1
    linarith
  have key := bipyramidWithParallelFacesIsLocallyRupert (fun i => x (σ i)) ![U 0, U 4, U 3, U 2, U 1] ![V 0, V 4, V 3, V 2, V 1]
    (i - d) (d * a) (f - d * m) (c * a) (c * m + k) a m
    (rename W.a0 σ (by decide)) (rename W.a4 σ (by decide)) (rename W.a3 σ (by decide)) (rename W.a2 σ (by decide)) (rename W.a1 σ (by decide))
    (rename W.b0 σ (by decide)) (rename W.b4 σ (by decide)) (rename W.b3 σ (by decide)) (rename W.b2 σ (by decide)) (rename W.b1 σ (by decide))
    (by change x 1 - x 3 = (i - d) • (x 5 - x 3) + (d * a) • (x 2 - x 3) + (f - d * m) • (x 6 - x 3)
        rw [W.hB, he]; module)
    (by change x 0 - x 3 = (x 5 - x 3) - (c * a) • (x 2 - x 3) + (c * m + k) • (x 6 - x 3)
        rw [W.hA, he, eJ]; module)
    (by change x 4 - x 3 = (x 5 - x 3) - a • (x 2 - x 3) + m • (x 6 - x 3)
        exact he)
    (mul_pos d0 a0) (mul_pos c0 a0) (by simpa only [one_mul] using mul_lt_mul_of_pos_right (show c < 1 by linarith) a0) ca ma
    (by rw [eJ] at Jk; linarith) last (LinearEquiv.refl ℝ ℝ³)
  have e : (univ.image fun j => (LinearEquiv.refl ℝ ℝ³) (x (σ j))) = univ.image x := by
    have s : univ.image σ = univ := by decide
    conv_rhs => rw [← s, image_image]
    rfl
  rwa [e] at key

/-- `n > q`, second numbering `B C D E A Q P`. -/
theorem parallel2 (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1) (ma : m < a) (Jk : J * m < k) (ca : c * a < c * m + k)
    (K : 0 < (1 - i) - d * (a - 1)) (cp : 0 < f - 1 - d + i) : IsLocallyRupert (univ.image x) := by
  obtain ⟨a0, -, m0, k0, i0, -, -, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have a0' := a0.ne'
  have k0' := k0.ne'
  let σ : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 6, 5]
  have hσ : Function.Injective σ := by decide
  have eJ : J = 1 - c := by linarith
  have hm : x 2 - x 3 = (1 / a) • (x 5 - x 3) - (1 / a) • (x 4 - x 3) + (m / a) • (x 6 - x 3) := by
    rw [back W]; unfold view; module
  obtain ⟨c', hc⟩ : ∃ c', c' = (f - 1 - d + i) / k := ⟨_, rfl⟩
  have c'0 : 0 < c' := hc ▸ div_pos cp k0
  have c'k : c' * k = f - 1 - d + i := by rw [hc]; field_simp
  have am : 0 < a - m := sub_pos.2 ma
  have cak : c * (a - m) < k := by linear_combination ca
  have t1 : (a - m) / (a * k) < 1 / k := by
    rw [div_lt_div_iff₀ (mul_pos a0 k0) k0]; nlinarith [mul_pos m0 k0]
  have t2 : (a - m) / (a * k) < (1 + J * (a - m) / k) / a := by
    have e : (1 + J * (a - m) / k) / a = (k + J * (a - m)) / (a * k) := by field_simp
    rw [e, div_lt_div_iff_of_pos_right (mul_pos a0 k0), eJ]; linarith
  have t3 : J / k < 1 / k := (div_lt_div_iff_of_pos_right k0).2 W.J1
  have t4 : J / k < (1 + J * (a - m) / k) / a := by
    have e : (1 + J * (a - m) / k) / a = (k + J * (a - m)) / (a * k) := by field_simp
    have e' : J / k = (J * a) / (a * k) := by field_simp
    rw [e, e', div_lt_div_iff_of_pos_right (mul_pos a0 k0)]; linear_combination Jk
  have t5 : (1 - i + d) + (i - J * c') < 1 + (1 - i + d) * ((1 + J * (a - m) / k) / a) := by
    have h1 : d < (1 - i + d) * ((1 + J * (a - m) / k) / a) := by
      have h2 : 1 / a ≤ (1 + J * (a - m) / k) / a := by
        refine div_le_div_of_nonneg_right ?_ a0.le
        linarith [div_nonneg (mul_nonneg J0.le am.le) k0.le]
      have j0 : 0 < 1 - i + d := by linarith [W.iJ.trans W.J1]
      have h3 : d < (1 - i + d) * (1 / a) := by rw [mul_one_div, lt_div_iff₀ a0]; linear_combination K
      exact h3.trans_le (mul_le_mul_of_nonneg_left h2 j0.le)
    linarith [mul_pos J0 c'0]
  have key := bipyramidWithParallelFacesIsLocallyRupert (fun i => x (σ i)) ![V 1, V 2, V 3, V 4, V 0] ![U 1, U 2, U 3, U 4, U 0]
    (1 - i + d) c' (i - J * c') ((a - m) / (a * k)) ((1 + J * (a - m) / k) / a) (1 / k) (J / k)
    (rename W.b1 σ (by decide)) (rename W.b2 σ (by decide)) (rename W.b3 σ (by decide)) (rename W.b4 σ (by decide)) (rename W.b0 σ (by decide))
    (rename W.a1 σ (by decide)) (rename W.a2 σ (by decide)) (rename W.a3 σ (by decide)) (rename W.a4 σ (by decide)) (rename W.a0 σ (by decide))
    (by change x 1 - x 4 = (1 - i + d) • (x 6 - x 4) + c' • (x 0 - x 4) + (i - J * c') • (x 5 - x 4)
        have eB : x 1 - x 4 = (x 1 - x 3) - (x 4 - x 3) := by abel
        have eA : x 0 - x 4 = (x 0 - x 3) - (x 4 - x 3) := by abel
        have eP : x 5 - x 4 = (x 5 - x 3) - (x 4 - x 3) := by abel
        have eQ : x 6 - x 4 = (x 6 - x 3) - (x 4 - x 3) := by abel
        rw [eB, eA, eP, eQ, W.hA, W.hB, eJ]
        have ef : f = c' * k + 1 + d - i := by linarith
        rw [ef]; module)
    (by change x 2 - x 4 = (x 6 - x 4) - ((a - m) / (a * k)) • (x 0 - x 4) + ((1 + J * (a - m) / k) / a) • (x 5 - x 4)
        have eC : x 2 - x 4 = (x 2 - x 3) - (x 4 - x 3) := by abel
        have eA : x 0 - x 4 = (x 0 - x 3) - (x 4 - x 3) := by abel
        have eP : x 5 - x 4 = (x 5 - x 3) - (x 4 - x 3) := by abel
        have eQ : x 6 - x 4 = (x 6 - x 3) - (x 4 - x 3) := by abel
        rw [eC, eA, eP, eQ, W.hA, hm, eJ]
        match_scalars <;> field_simp <;> ring)
    (by change x 3 - x 4 = (x 6 - x 4) - (1 / k) • (x 0 - x 4) + (J / k) • (x 5 - x 4)
        have eD : x 3 - x 4 = -(x 4 - x 3) := by abel
        have eA : x 0 - x 4 = (x 0 - x 3) - (x 4 - x 3) := by abel
        have eP : x 5 - x 4 = (x 5 - x 3) - (x 4 - x 3) := by abel
        have eQ : x 6 - x 4 = (x 6 - x 3) - (x 4 - x 3) := by abel
        rw [eD, eA, eP, eQ, W.hA, eJ]
        match_scalars <;> field_simp <;> ring)
    c'0 (div_pos am (mul_pos a0 k0)) t1 t2 t3 t4 t5 (LinearEquiv.refl ℝ ℝ³)
  have e : (univ.image fun j => (LinearEquiv.refl ℝ ℝ³) (x (σ j))) = univ.image x := by
    have s : univ.image σ = univ := by decide
    conv_rhs => rw [← s, image_image]
    rfl
  rwa [e] at key

/-- `n ≤ q` and `H ≤ s0`: a view behind the vertex `3`, numbering `C D E A B Q P`. -/
theorem behind (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1) (ma : m < a) (Jk : J * m < k) (hn : (m - a + 1) * c ≤ c - k)
    (e1 : J * H + c * s0 + k = 1) (e2 : i * H - d * s0 + f = 1) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (s10 : 0 < s1) (mb : s1 < m) (v1 : 1 - f - i * (a - m) < (i - d) * s1) (u0 : (a - 1) * f ≤ (1 - i) * m) (Hs : H ≤ s0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨a0, -, m0, k0, i0, di, L0, Δ⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have j0 : 0 < 1 - i := sub_pos.2 i1
  have id : d < i := by simpa using di
  have L1 : 0 < f - d * m := by simpa using L0
  have eJ : J = 1 - c := by linarith
  obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G * (1 * f - d * m) = 1 * (1 - i) - d * (a - 1) := ⟨(1 * (1 - i) - d * (a - 1)) / (1 * f - d * m), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * 1 - d) = 1 * (1 - f) + d * (m - a) := ⟨(1 * (1 - f) + d * (m - a)) / (i * 1 - d), div_mul_cancel₀ _ (by linarith)⟩
  obtain ⟨R1, Vs, -⟩ := faces W es hR e2 e1 hG hN
  have s1s0 := Vs.ss
  have s01 := Vs.s01
  have R0 : 0 < R := zero_lt_one.trans R1
  have s1R : s1 < R := by linarith
  have R' : c * R = c * s1 + k := by
    have es' := es
    rw [eJ] at es'
    have h : (1 - i) * (c * R - c * s1 - k) = 0 := by linear_combination c * hR - es'
    linarith [(mul_eq_zero.1 h).resolve_left j0.ne']
  have na : 1 - a + m ≤ 1 := by linarith
  have q1 : 0 < c * (R - s1) := mul_pos c0 (sub_pos.2 s1R)
  have q2 : c - k < c * s1 := by
    have := mul_lt_mul_of_pos_left R1 c0
    linarith
  have jf : 1 - i + d < f := by
    have h1 : i * H ≤ i * s0 := mul_le_mul_of_nonneg_left Hs i0.le
    have h2 := mul_pos (sub_pos.2 id) (sub_pos.2 s01)
    linarith
  -- `u < s / R` and `v < s / R N + ...`
  have uG : m * G + 1 - a < G * s1 := by
    have h : (m * G + 1 - a) * f = (1 - i) + d * (m * G + 1 - a) - (1 - i) + f * (m * G + 1 - a) - d * (m * G + 1 - a) := by ring
    have fG : G * f = (1 - i) + d * (m * G + 1 - a) := by linear_combination hG
    have A1 : J + c * (m * G + 1 - a) + k * G < 1 := by
      obtain ⟨t, t0, h⟩ := Vs.u1
      have o : ⟪U 1, x 0 - x 5⟫ < 0 := off W.a1 0 5
      have eA : x 0 - x 3 = view x J c k := by rw [W.hA]; rfl
      have eP : x 5 - x 3 = view x 1 0 0 := by unfold view; module
      rw [diff eP eA, h] at o
      by_contra c'
      refine absurd o (not_lt.2 (mul_nonneg t0.le ?_))
      rw [div_one]; linarith [not_lt.1 c']
    have h1 : (m * G + 1 - a) + G * (R - s1) < 1 := by
      have : c * ((m * G + 1 - a) + G * (R - s1)) < c * 1 := by
        have e : c * (G * (R - s1)) = k * G := by linear_combination G * R'
        rw [eJ] at A1
        linear_combination A1 + e
      exact lt_of_mul_lt_mul_left this c0.le
    have h2 := mul_lt_mul_of_pos_left h1 j0
    have h3 : (m * G + 1 - a) * (1 - i + d) < G * s1 * (1 - i + d) := by
      have e : (1 - i) * (G * (R - s1)) = G * f - d * G * s1 - (1 - i) * G * s1 := by linear_combination G * hR
      linear_combination h2 - e - fG
    exact lt_of_mul_lt_mul_right h3 (by linarith)
  have G0 : 0 < G := by
    have K : 0 < (1 - i) - d * (a - 1) := by
      rcases le_or_gt a 1 with h | h
      · linarith [mul_nonneg d0.le (sub_nonneg.2 h)]
      have h1 : (a - 1) * (d * m) < (a - 1) * f := mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 h)
      have h2 : (d * (a - 1)) * m < (1 - i) * m := by linear_combination h1 + u0
      linarith [lt_of_mul_lt_mul_right h2 m0.le]
    exact pos_of_mul_pos_left (b := 1 * f - d * m) (by rw [hG]; linarith) (by linarith)
  have uR : (m * G + 1 - a) * R ≤ s1 := by
    have e : (1 - i) * (G * s1 - (m * G + 1 - a)) * 1 = (1 - i) * G * s1 - (1 - i) * (m * G + 1 - a) := by ring
    have fG : G * f = (1 - i) + d * (m * G + 1 - a) := by linear_combination hG
    have h : (1 - i) * ((m * G + 1 - a) * R) ≤ (1 - i) * s1 := by
      have h1 : (1 - i) * ((m * G + 1 - a) * R) - (1 - i) * s1 = (m * G + 1 - a) * f - d * s1 * (m * G + 1 - a) - (1 - i) * s1 := by
        linear_combination (m * G + 1 - a) * hR
      have h2 : G * ((1 - i) * ((m * G + 1 - a) * R) - (1 - i) * s1) = (G * f) * ((m * G + 1 - a) - G * s1) := by
        rw [h1]; linear_combination (G * s1) * fG
      have h3 : G * ((1 - i) * ((m * G + 1 - a) * R) - (1 - i) * s1) ≤ 0 := by
        rw [h2]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg G0.le (by linarith [mul_pos d0 m0])) (by linarith)
      have := nonpos_of_mul_nonpos_right h3 G0
      linarith
    exact le_of_mul_le_mul_left h j0
  have vR : (N + m - a) * R ≤ N * s1 := by
    have vs : N + m - a < s1 := by
      have e : (i - d) * (N + m - a) = 1 - f - i * (a - m) := by linear_combination hN
      exact lt_of_mul_lt_mul_left (by rw [e]; exact v1) (sub_pos.2 id).le
    have q : k ≤ c * (a - m) := by linear_combination hn
    have h : c * ((N + m - a) * R - N * s1) ≤ 0 := by
      have e : c * ((N + m - a) * R - N * s1) = k * ((N + m - a) - s1) + s1 * (k - c * (a - m)) := by
        linear_combination (N + m - a) * R'
      have h1 := mul_nonpos_of_nonneg_of_nonpos k0.le (show (N + m - a) - s1 ≤ 0 by linarith)
      have h2 := mul_nonpos_of_nonneg_of_nonpos s10.le (show k - c * (a - m) ≤ 0 by linarith)
      linarith
    have := nonpos_of_mul_nonpos_right h c0
    linarith
  have last : (a - 1) * d ≤ (1 - i) * (s1 / R) * 1 ^ 2 := by
    rw [one_pow, mul_one, ← mul_div_assoc, le_div_iff₀ R0]
    rcases le_or_gt a 1 with h | h
    · have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) d0.le) R0.le
      linarith [mul_pos j0 s10]
    have h1 : (a - 1) * (1 - i + d) ≤ (a - 1) * f := mul_le_mul_of_nonneg_left jf.le (sub_pos.2 h).le
    have h2 : (a - 1) * d ≤ (1 - i) * (m - a + 1) := by linear_combination h1 + u0
    have h3 : c * ((m - a + 1) * R) ≤ c * s1 := by
      have h4 := mul_le_mul_of_nonneg_right hn R0.le
      have h5 : (c - k) * R ≤ c * s1 := by
        have e : c * s1 - (c - k) * R = k * (R - 1) := by linear_combination -R'
        linarith [mul_nonneg k0.le (sub_nonneg.2 R1.le)]
      linear_combination h4 + h5
    have h6 := le_of_mul_le_mul_left h3 c0
    have h7 := mul_le_mul_of_nonneg_right h2 R0.le
    have h8 := mul_le_mul_of_nonneg_left h6 j0.le
    linear_combination h7 + h8
  -- the theorem
  let σ : Fin 7 → Fin 7 := ![2, 3, 4, 0, 1, 6, 5]
  have hσ : Function.Injective σ := by decide
  have eA : x 0 - x 3 = view x J c k := by rw [W.hA]; rfl
  have eB : x 1 - x 3 = view x i (-d) f := by rw [W.hB]; unfold view; module
  have eC : x 2 - x 3 = view x (1 / a) (-1 / a) (m / a) := back W
  have eD : x 3 - x 3 = view x 0 0 0 := by unfold view; module
  have eE : x 4 - x 3 = view x 0 1 0 := by unfold view; module
  have eP : x 5 - x 3 = view x 1 0 0 := by unfold view; module
  have eQ : x 6 - x 3 = view x 0 0 1 := by unfold view; module
  have Z0 : 0 ≤ (k / J - m) / a := by
    refine div_nonneg (sub_nonneg.2 ?_) a0.le
    rw [le_div_iff₀ J0]; linarith
  have key := bipyramidWithAViewBehindAVertexIsLocallyRupert (fun i => x (σ i)) ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1]
    s1 a 1 m i d f (s1 / R) 0 ((k / J - m) / a)
    (rename W.b2 σ (by decide)) (rename W.b3 σ (by decide)) (rename W.b4 σ (by decide)) (rename W.b0 σ (by decide)) (rename W.b1 σ (by decide))
    (rename W.a2 σ (by decide)) (rename W.a3 σ (by decide)) (rename W.a4 σ (by decide)) (rename W.a0 σ (by decide)) (rename W.a1 σ (by decide))
  have D2 : 0 < det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := mul_self_pos.2 Δ
  have vw : view x 0 (-1) s1 = s1 • (x 6 - x 3) - (x 4 - x 3) := by unfold view; module
  have o1 : 0 < det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3) := by
    rw [eE, eA, eQ, eP, det3_view, det3_view]
    have := mul_pos D2 c0
    linear_combination this
  have o2 : det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) < 0 := by
    rw [eE, eB, eQ, eP, det3_view, det3_view]
    have := mul_pos D2 d0
    linear_combination this
  have U0 := Vs.u0
  have val : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → ∀ {w : ℝ³} {vp ve vg : ℝ},
      w = view x vp ve vg → q vp ve vg = 0 → ⟪n, w⟫ = 0 := by
    intro n q ⟨t, _, h⟩ w vp ve vg e z
    rw [e, h, z, mul_zero]
  have neg : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → ∀ {w : ℝ³} {vp ve vg : ℝ},
      w = view x vp ve vg → q vp ve vg < 0 → ⟪n, w⟫ < 0 := fun h _ _ _ _ e z => e ▸ view_neg h z
  have pos : ∀ {n : ℝ³} {q : ℝ → ℝ → ℝ → ℝ}, (∃ t : ℝ, 0 < t ∧ ∀ vp ve vg, ⟪n, view x vp ve vg⟫ = t * q vp ve vg) → ∀ {w : ℝ³} {vp ve vg : ℝ},
      w = view x vp ve vg → 0 < q vp ve vg → 0 < ⟪n, w⟫ := fun h _ _ _ _ e z => e ▸ view_pos h z
  have ev : (x 2 - x 3) + ((k / J - m) / a) • (x 6 - x 3) = view x (1 / a) (-1 / a) (k / J / a) := by
    rw [eC]; unfold view; match_scalars <;> field_simp <;> ring
  have eu : (x 4 - x 3) - (s1 / R) • (x 5 - x 3) - (0 : ℝ) • (x 6 - x 3) = view x (-(s1 / R)) 1 0 := by unfold view; module
  have h1R : s1 / R < 1 := by rw [div_lt_one R0]; exact s1R
  have I0 : (1 - c - k) / J = 1 - k / J := by
    rw [show 1 - c - k = J - k by linarith]; field_simp
  have key' := key o1 o2
    (val Vs.u0 vw.symm (by ring)) (neg Vs.v0 vw.symm (by linarith)) (pos Vs.u2 vw.symm (by rw [div_one]; linarith))
    (neg Vs.u0 (w := x 3 - x 6) (vp := 0) (ve := 0) (vg := -1) (by unfold view; module) (by linarith))
    (by change x 5 - x 3 = a • (x 2 - x 3) + (1 : ℝ) • (x 4 - x 3) - m • (x 6 - x 3); exact W.hm)
    (by change x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3); exact W.hB)
    Z0 (Or.inr ⟨(val Vs.v4 ev (by rw [I0]; field_simp; ring)).ge, by
      obtain ⟨t, t0, h⟩ := Vs.u4
      refine ((val (n := U 4) (q := fun vp ve vg => vp + ve + (1 - J - c) / k * vg) ⟨t, t0, h⟩ ev ?_)).ge
      rw [show 1 - J - c = 0 by linarith]; ring, by
      change 0 < det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) * det3 (x 4 - x 2) (x 6 - x 2) (x 5 - x 2)
      rw [diff eC eD, diff eC eE, diff eC eQ, diff eC eP, det3_view, det3_view]
      have h := mul_pos D2 (div_pos (sub_pos.2 ma) (mul_pos a0 a0))
      refine h.trans_eq ?_
      field_simp
      ring⟩)
    (div_nonneg s10.le R0.le) le_rfl
    (neg Vs.v2 eu (by rw [div_one, neg_neg]; linarith))
    (by
      have h : N * -(s1 / R) + (N + m - a) / 1 * 1 + 0 ≤ 0 := by
        have e : N * -(s1 / R) + (N + m - a) / 1 * 1 + 0 = ((N + m - a) * R - N * s1) / R := by field_simp; ring
        rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) R0.le
      obtain ⟨t, t0, hv⟩ := Vs.v1
      change ⟪V 1, _⟫ ≤ 0
      rw [show (x (σ 2) - x (σ 1)) - (s1 / R) • (x (σ 6) - x (σ 1)) - (0 : ℝ) • (x (σ 5) - x (σ 1)) = view x (-(s1 / R)) 1 0 from eu, hv]
      exact mul_nonpos_of_nonneg_of_nonpos t0.le h)
    (by
      have h : -(s1 / R) + (m * G + 1 - a) / 1 * 1 + G * 0 ≤ 0 := by
        have e : -(s1 / R) + (m * G + 1 - a) / 1 * 1 + G * 0 = ((m * G + 1 - a) * R - s1) / R := by field_simp; ring
        rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) R0.le
      obtain ⟨t, t0, hu⟩ := Vs.u1
      change ⟪U 1, _⟫ ≤ 0
      rw [show (x (σ 2) - x (σ 1)) - (s1 / R) • (x (σ 6) - x (σ 1)) - (0 : ℝ) • (x (σ 5) - x (σ 1)) = view x (-(s1 / R)) 1 0 from eu, hu]
      exact mul_nonpos_of_nonneg_of_nonpos t0.le h)
    (val Vs.u0 eu (by field_simp; ring)).ge last (LinearEquiv.refl ℝ ℝ³)
  have e : (univ.image fun j => (LinearEquiv.refl ℝ ℝ³) (x (σ j))) = univ.image x := by
    have s : univ.image σ = univ := by decide
    conv_rhs => rw [← s, image_image]
    rfl
  rwa [e] at key'

/-- **A bipyramid with two parallel faces that share no vertex**, in coordinates. -/
theorem isLocallyRupert (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1) (ma : m < a) (Jk : J * m < k)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : s1 < m) (v1 : 1 - f - i * (a - m) < (i - d) * s1)
    (u0 : (a - 1) * f ≤ (1 - i) * m) : IsLocallyRupert (univ.image x) := by
  obtain ⟨a0, -, m0, k0, i0, di, L0, -⟩ := W.pos
  have c0 := W.c0
  have d0 := W.d0
  have J0 : 0 < J := i0.trans W.iJ
  have i1 : i < 1 := W.iJ.trans W.J1
  have id : d < i := by simpa using di
  have L1 : 0 < f - d * m := by simpa using L0
  have det : 0 < J * d + c * i := add_pos (mul_pos J0 d0) (mul_pos c0 i0)
  have det' := det.ne'
  obtain ⟨H, hH⟩ : ∃ H, H = ((1 - k) * d + c * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  obtain ⟨s0, hs⟩ : ∃ s0, s0 = (i * (1 - k) - J * (1 - f)) / (J * d + c * i) := ⟨_, rfl⟩
  have e1 : J * H + c * s0 + k = 1 := by rw [hH, hs]; field_simp; ring
  have e2 : i * H - d * s0 + f = 1 := by rw [hH, hs]; field_simp; ring
  have K : 0 < (1 - i) - d * (a - 1) := by
    rcases le_or_gt a 1 with h | h
    · linarith [mul_nonneg d0.le (sub_nonneg.2 h)]
    have h1 : (a - 1) * (d * m) < (a - 1) * f := mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 h)
    have h2 : (d * (a - 1)) * m < (1 - i) * m := by linear_combination h1 + u0
    linarith [lt_of_mul_lt_mul_right h2 m0.le]
  rcases le_or_gt ((m - a + 1) * c) (c - k) with hn | hn
  · rcases le_or_gt H s0 with h | h
    · exact behind W cJ ma Jk hn e1 e2 es s10 mb v1 u0 h
    by_contra hL
    have Lb : ApexEdgeHeights.Numbers a 1 m i d f J c k H s0 s1 :=
      { e1 := e1, e2 := e2, es := es, s10 := s10, mb := by simpa using mb, v1 := by simpa using v1, K := by simpa using K }
    exact tied W Lb hL cJ ma hn h u0
  have ca : c * a < c * m + k := by linear_combination hn
  rcases lt_or_ge s0 (H + m) with h | h
  · exact parallel1 W cJ ma Jk ca e1 e2 h
  refine parallel2 W cJ ma Jk ca K ?_
  -- `H ≤ s0 - m`, so `f > 1 - i + d`
  have e : i * (1 - k) - J * (1 - f) = (J * d + c * i) * s0 := by rw [hs]; field_simp
  have s01 : s0 < 1 := by
    have j0 : 0 < 1 - i := sub_pos.2 i1
    obtain ⟨R, hR⟩ : ∃ R, (1 - i) * R = f - d * s1 := ⟨(f - d * s1) / (1 - i), mul_div_cancel₀ _ j0.ne'⟩
    obtain ⟨G, hG⟩ : ∃ G, G * (1 * f - d * m) = 1 * (1 - i) - d * (a - 1) := ⟨(1 * (1 - i) - d * (a - 1)) / (1 * f - d * m), div_mul_cancel₀ _ (by linarith)⟩
    obtain ⟨N, hN⟩ : ∃ N, N * (i * 1 - d) = 1 * (1 - f) + d * (m - a) := ⟨(1 * (1 - f) + d * (m - a)) / (i * 1 - d), div_mul_cancel₀ _ (by linarith)⟩
    exact (faces W es hR e2 e1 hG hN).2.1.s01
  have h1 : i * H ≤ i * s0 := mul_le_mul_of_nonneg_left (by linarith) i0.le
  have h2 := mul_pos (sub_pos.2 id) (sub_pos.2 s01)
  linarith

/-! ## The face `015` -/

/-- The equation of `s1` says that the view `s1 g - e` is in the plane of the face `015`. -/
theorem es_of_wall (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1) (h : ⟪U 0, s1 • (x 6 - x 3) - (x 4 - x 3)⟫ = 0) :
    s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k := by
  have P0 : 0 < ⟪U 0, x 5 - x 3⟫ := off' W.a0 5 3
  have e1 := on W.a0 0 5
  have e2 := on W.a0 1 5
  have eA : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
  have eB : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
  rw [eA, inner_sub_right, (W.ev (U 0)).2.1] at e1
  rw [eB, inner_sub_right, (W.ev (U 0)).2.2] at e2
  rw [inner_sub_right, real_inner_smul_right] at h
  have E : ⟪U 0, x 4 - x 3⟫ = s1 * ⟪U 0, x 6 - x 3⟫ := by linarith
  rw [E] at e1 e2
  generalize ⟪U 0, x 5 - x 3⟫ = P at P0 e1 e2
  generalize ⟪U 0, x 6 - x 3⟫ = G at e1 e2
  have eJ : J = 1 - c := by linarith
  rw [eJ] at e1 ⊢
  have G0 : G ≠ 0 := by
    rintro rfl
    have hc : c * P = 0 := by linear_combination -e1
    have := (mul_eq_zero.1 hc).resolve_left W.c0.ne'
    linarith [this ▸ P0]
  have z : (s1 * (c * (1 - i) + d * (1 - (1 - c))) - ((1 - (1 - c)) * f - (1 - i) * k)) * G = 0 := by
    linear_combination (1 - i) * e1 - c * e2
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right G0)

/-- `1 < a`: the vertex `2` is below the face `015`. -/
theorem one_lt_a (W : Ring x U V a 1 m i d f J c k) (cJ : J + c = 1)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (s10 : 0 < s1) (mb : s1 < m) : 1 < a := by
  obtain ⟨a0, -, m0, k0, -, -, -, -⟩ := W.pos
  have c0 := W.c0
  have i1 : i < 1 := W.iJ.trans W.J1
  have eJ : J = 1 - c := by linarith
  have P0 : 0 < ⟪U 0, x 5 - x 3⟫ := off' W.a0 5 3
  have e1 := on W.a0 0 5
  have e2 := on W.a0 1 5
  have o := off W.a0 2 5
  have eA : x 0 - x 5 = (x 0 - x 3) - (x 5 - x 3) := by abel
  have eB : x 1 - x 5 = (x 1 - x 3) - (x 5 - x 3) := by abel
  have eC : x 2 - x 5 = (x 2 - x 3) - (x 5 - x 3) := by abel
  rw [eA, inner_sub_right, (W.ev (U 0)).2.1] at e1
  rw [eB, inner_sub_right, (W.ev (U 0)).2.2] at e2
  rw [eC, inner_sub_right] at o
  have hC := (W.ev (U 0)).1
  generalize ⟪U 0, x 5 - x 3⟫ = P at P0 e1 e2 o hC
  generalize ⟪U 0, x 6 - x 3⟫ = G at e1 e2 hC
  generalize ⟪U 0, x 4 - x 3⟫ = E at e1 e2 hC
  generalize ⟪U 0, x 2 - x 3⟫ = C at o hC
  rw [eJ] at e1 es
  have E' : E = s1 * G := by
    have z : c * (1 - i + d) * (E - s1 * G) = 0 := by
      have es' : s1 * (c * (1 - i + d)) = c * f - (1 - i) * k := by linear_combination es
      linear_combination (1 - i) * e1 - c * e2 - G * es'
    have : 0 < c * (1 - i + d) := mul_pos c0 (by linarith [W.d0])
    exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left this.ne')
  rw [E'] at e1 hC
  have G0 : 0 < G := by
    have h : c * P = (c * s1 + k) * G := by linear_combination -e1
    exact pos_of_mul_pos_right (h ▸ mul_pos c0 P0) (add_pos (mul_pos c0 s10) k0).le
  have h1 : (m - s1) * G < (a - 1) * P := by
    have h2 : a * C < a * P := mul_lt_mul_of_pos_left (by linarith) a0
    linear_combination h2 + hC
  have h2 : 0 < (a - 1) * P := (mul_pos (sub_pos.2 mb) G0).trans h1
  linarith [pos_of_mul_pos_left h2 P0.le]

end ParallelFacesTied

open ParallelFacesTied in
theorem bipyramidWithOppositeParallelFacesAndAWallViewIsLocallyRupert : BipyramidWithOppositeParallelFacesAndAWallViewIsLocallyRupert := by
  intro x U V a m i d f c k s u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hm hA hB c0 d0 ic ma Jk u wall s0 sm label A
  have W : StoppedWall.Ring x U V a 1 m i d f (1 - c) c k :=
    { a0 := u0, a1 := u1, a2 := u2, a3 := u3, a4 := u4, b0 := v0, b1 := v1, b2 := v2, b3 := v3, b4 := v4
      hm := by rwa [one_smul], hA := hA, hB := hB, c0 := c0, d0 := d0, iJ := ic, J1 := by linarith }
  have cJ : 1 - c + c = 1 := by ring
  have W' := W.map A
  exact ParallelFacesTied.isLocallyRupert W' cJ ma Jk (ParallelFacesTied.es_of_wall W cJ wall) s0 sm label u

/-! ### An example -/

namespace ParallelFacesTied

noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[2/5, 3/5, 2/5], !₂[1/4, -1/10, 21/25], !₂[2/3, -2/3, 8/15], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def exU : Fin 5 → ℝ³ := ![!₂[16/15, 2/5, 1], !₂[1, 9/38, 35/38], !₂[0, -4/5, -1], !₂[0, 0, -1], !₂[1, 1, 0]]

noncomputable def exV : Fin 5 → ℝ³ := ![!₂[78/95, 43/95, 1], !₂[3/5, -1/10, 1], !₂[-1, -1, 0], !₂[-1, 0, 0], !₂[0, 1, 1]]

theorem ex_face {t : Finset (Fin 7)} {n : ℝ³} (c : ℝ) (h : ∀ j, (j ∈ t → ⟪n, ex j⟫ = c) ∧ (j ∉ t → ⟪n, ex j⟫ < c)) : IsOuterNormal ex t n :=
  fun i hi j => by rw [(h i).1 hi]; exact h j

/-- The hypotheses are satisfied by the example. -/
example : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (Finset.univ.image fun j => A (ex j)) := by
  have face : ∀ (t : Finset (Fin 7)) (n : ℝ³) (c : ℝ), (∀ j, (j ∈ t → ⟪n, ex j⟫ = c) ∧ (j ∉ t → ⟪n, ex j⟫ < c)) → IsOuterNormal ex t n :=
    fun _ _ c h => ex_face c h
  refine bipyramidWithOppositeParallelFacesAndAWallViewIsLocallyRupert ex exU exV (3/2) (4/5) (1/4) (1/10) (21/25) (3/5) (2/5) (2/5)
    (face _ _ (16/15) ?_) (face _ _ 1 ?_) (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_)
    (face _ _ 1 ?_) (face _ _ 1 ?_) (face _ _ 0 ?_) (face _ _ 0 ?_) (face _ _ 1 ?_) ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num)
  case refine_14 =>
    simp [ex, exU, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals
    first
    | (intro j; fin_cases j <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
    | (ext j; fin_cases j <;> norm_num [ex])

end ParallelFacesTied

end MinimalityExtra
