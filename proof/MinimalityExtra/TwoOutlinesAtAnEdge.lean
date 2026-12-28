module

public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.AnEdgeAndOneMoreView

/-!
# Two outlines of a bipyramid, one of them at an apex edge

Proof of `BipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert` and of `BipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert`, with
`twoOutlinesWithOppositeTurnsAreLocallyRupert`.

- `strict1`, `strict2`: Strictness of an outline in the views next to a view. `two`: The two outlines for the points `o + L (K i)`.
- `pts`, `coords`: The coordinates.
- `cell1`, `pent1`, `quad1`, `quad_turns1`, `atEdge35`: The edge `35`.
- `facts2`, `cell2`, `pent2`, `quad_turns2`, `atEdge51`: The edge `51`.
- `ex35`, `ex51`: One solid for each theorem, with its ten faces.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoOutlinesAtAnEdge

open _root_.MinimalityExtra.PairOfOutlines (turn det3_map)
open _root_.MinimalityExtra.LeverPentagon (S)

/-! ### Small facts -/

theorem ev1 {a b : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a + t * b := by
  rcases h with h | ⟨h, hb⟩
  · have c : Tendsto (fun t : ℝ => a + t * b) (𝓝 0) (𝓝 (a + 0 * b)) := (by fun_prop : Continuous fun t : ℝ => a + t * b).tendsto 0
    exact nhdsWithin_le_nhds (c.eventually_const_lt (by linarith))
  · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by rw [h, zero_add]; exact mul_pos ht hb

theorem ev2 {a b c : ℝ} (h : 0 < a ∨ a = 0 ∧ (0 < b ∨ b = 0 ∧ 0 < c)) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < a + t * b + t ^ 2 * c := by
  rcases h with h | ⟨h, hb⟩
  · have c' : Tendsto (fun t : ℝ => a + t * b + t ^ 2 * c) (𝓝 0) (𝓝 (a + 0 * b + 0 ^ 2 * c)) :=
      (by fun_prop : Continuous fun t : ℝ => a + t * b + t ^ 2 * c).tendsto 0
    exact nhdsWithin_le_nhds (c'.eventually_const_lt (by linarith))
  · refine ((ev1 hb).and self_mem_nhdsWithin).mono fun t ⟨h1, (ht : 0 < t)⟩ => ?_
    have := mul_pos ht h1
    rw [h]; nlinarith

theorem ev_le {a b : ℝ} (h : a < 0 ∨ a = 0 ∧ b ≤ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), a + t * b ≤ 0 := by
  rcases h with h | ⟨h, hb⟩
  · refine (ev1 (a := -a) (b := -b) (Or.inl (by linarith))).mono fun t ht => ?_
    linarith
  · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by rw [h, zero_add]; exact mul_nonpos_of_nonneg_of_nonpos ht.le hb

theorem det3_add (x y u z : ℝ³) (t : ℝ) : det3 x y (u + t • z) = det3 x y u + t * det3 x y z := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### Strict outlines in coordinates -/

section
variable {k : ℕ}

/-- `r` is a strict outline of the points `K` in the view `u`, with the orientation `s`. -/
def Strict (K : Fin 7 → ℝ³) (r : Fin (k + 1) → Fin 7) (s : ℝ) (u : ℝ³) : Prop :=
  ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u

theorem strict1 {K : Fin 7 → ℝ³} {r : Fin (k + 1) → Fin 7} {s : ℝ} {u z : ℝ³}
    (H : ∀ i j, j ≠ r i → j ≠ r (i + 1) →
      0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u ∨
        s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u = 0 ∧ 0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K r s (u + t • z) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h1 : j = r i
  · exact Eventually.of_forall fun _ h => absurd h1 h
  by_cases h2 : j = r (i + 1)
  · exact Eventually.of_forall fun _ _ h => absurd h2 h
  refine (ev1 (H i j h1 h2)).mono fun t ht _ _ => ?_
  rw [det3_add]; linear_combination ht

theorem strict2 {K : Fin 7 → ℝ³} {r : Fin (k + 1) → Fin 7} {s : ℝ} {u y z : ℝ³}
    (H : ∀ i j, j ≠ r i → j ≠ r (i + 1) →
      0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u ∨
        s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u = 0 ∧
          (0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) y ∨
            s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) y = 0 ∧ 0 < s * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) z)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K r s (u + t • y + t ^ 2 • z) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  by_cases h1 : j = r i
  · exact Eventually.of_forall fun _ h => absurd h1 h
  by_cases h2 : j = r (i + 1)
  · exact Eventually.of_forall fun _ _ h => absurd h2 h
  refine (ev2 (H i j h1 h2)).mono fun t ht _ _ => ?_
  rw [det3_add, det3_add]; linear_combination ht

end

/-- The condition of `strict1` with the orientation `1`: The outline is strict in the views next to `u` toward `z`. -/
def Near {k : ℕ} (K : Fin 7 → ℝ³) (r : Fin (k + 1) → Fin 7) (u z : ℝ³) : Prop :=
  ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < 1 * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u ∨
    1 * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) u = 0 ∧ 0 < 1 * det3 (K (r (i + 1)) - K (r i)) (K j - K (r i)) z

/-! ### Two outlines in coordinates -/

/-- `twoOutlinesWithOppositeTurnsAreLocallyRupert` for the points `o + L (K i)`. The first outline `r` is strict in the view `v`, the second one `r'` in the views `W t`, which converge to `w`. -/
theorem two {x K : Fin 7 → ℝ³} {L : ℝ³ →ₗ[ℝ] ℝ³} {o : ℝ³} (hx : ∀ i, x i = o + L (K i))
    (hL : det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) ≠ 0) {k l : ℕ} {r : Fin (k + 3) → Fin 7} {r' : Fin (l + 3) → Fin 7}
    (hr : Function.Injective r) (hr' : Function.Injective r') {v w : ℝ³} {s s' : ℝ} (v0 : v ≠ 0) (w0 : w ≠ 0)
    (hv : Strict K r s v) (hw : ∀ i, 0 ≤ s * turn K r i w) (hq : ∀ i, s' * turn K r' i v ≤ 0)
    {W : ℝ → ℝ³} (hW : Tendsto W (𝓝 0) (𝓝 w)) (hc : ∀ᶠ t in 𝓝[>] (0:ℝ), Strict K r' s' (W t)) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  set Δ := det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) with hΔ
  have dL : ∀ a b c, det3 (L a) (L b) (L c) = Δ * det3 a b c := fun a b c => det3_map L a b c
  have dx : ∀ i j i' j' u, det3 (x j - x i) (x j' - x i') (L u) = Δ * det3 (K j - K i) (K j' - K i') u := fun i j i' j' u => by
    rw [hx i, hx j, hx i', hx j', add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← map_sub, ← map_sub, dL]
  have inj : ∀ u : ℝ³, u ≠ 0 → L u ≠ 0 := by
    intro u u0 h
    have z : ∀ b c, det3 u b c = 0 := fun b c => by
      have := dL u b c
      rw [h] at this
      have z0 : det3 0 (L b) (L c) = 0 := by simp [det3]
      exact (mul_eq_zero.1 (z0 ▸ this).symm).resolve_left hL
    refine u0 (PiLp.ext fun i => ?_)
    fin_cases i
    · simpa [det3] using z !₂[0, 1, 0] !₂[0, 0, 1]
    · simpa [det3] using z !₂[0, 0, 1] !₂[1, 0, 0]
    · simpa [det3] using z !₂[1, 0, 0] !₂[0, 1, 0]
  have out : ∀ {n : ℕ} {c : Fin (n + 1) → Fin 7} {s u}, u ≠ 0 → Strict K c s u → HasOutline x (L u) c := by
    intro n c s u u0 h
    refine EdgeRow.outline_of_sign (σ := s * Δ) (inj u u0) fun i j h1 h2 => ?_
    have e : s * Δ * S x (L u) (c i) (c (i + 1)) j = Δ ^ 2 * (s * det3 (K (c (i + 1)) - K (c i)) (K j - K (c i)) u) := by
      rw [S, dx]; ring
    rw [e]; exact mul_pos (by positivity) (h i j h1 h2)
  have tx : ∀ {n : ℕ} (c : Fin (n + 3) → Fin 7) i u, turn x c i (L u) = Δ * turn K c i u := fun c i u => dx _ _ _ _ _
  have pos : ∀ i, 0 < s * turn K r i v := by
    intro i
    have ne := fun i : Fin (k + 3) => LeverPentagon.index_ne (k := k + 2) (by omega) i
    have e : i + 2 = i + 1 + 1 := by
      rw [add_assoc]; exact congrArg (i + ·) (Fin.ext (Nat.add_mod 1 1 (k + 3)))
    have h := hv i (r (i + 2)) (hr.ne (by rw [e]; exact (ne i).2.symm)) (hr.ne (by rw [e]; exact (ne (i + 1)).1.symm))
    have d : det3 (K (r (i + 1)) - K (r i)) (K (r (i + 2)) - K (r i)) v = turn K r i v := by
      simp only [turn, det3, PiLp.sub_apply]; ring
    rwa [d] at h
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 k l x r r' (L v) (L w) hr hr' (out v0 hv) (fun i => ?_) (inj w w0) ?_
  · change 0 ≤ turn x r i (L v) * turn x r i (L w)
    rw [tx, tx]
    have s0 : s ≠ 0 := fun h => by have := pos i; simp [h] at this
    have : 0 ≤ Δ ^ 2 * ((s * turn K r i v) * (s * turn K r i w)) / s ^ 2 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (pos i).le (hw i))) (sq_nonneg _)
    refine this.trans_eq ?_
    field_simp
  · have c : Tendsto (fun t => L (W t)) (𝓝[>] 0) (𝓝 (L w)) :=
      (L.continuous_of_finiteDimensional.tendsto w).comp (hW.mono_left nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto c ?_
    have ne : ∀ᶠ t in 𝓝[>] (0:ℝ), W t ≠ 0 := (hW.eventually_ne w0).filter_mono nhdsWithin_le_nhds
    refine (hc.and ne).mono fun t ⟨h, h0⟩ => ⟨out h0 h, fun i => ?_⟩
    change turn x r' i (L v) * turn x r' i (L (W t)) ≤ 0
    rw [tx, tx]
    have p : 0 < s' * turn K r' i (W t) := by
      have ne := fun i : Fin (l + 3) => LeverPentagon.index_ne (k := l + 2) (by omega) i
      have e : i + 2 = i + 1 + 1 := by
        rw [add_assoc]; exact congrArg (i + ·) (Fin.ext (Nat.add_mod 1 1 (l + 3)))
      have q := h i (r' (i + 2)) (hr'.ne (by rw [e]; exact (ne i).2.symm)) (hr'.ne (by rw [e]; exact (ne (i + 1)).1.symm))
      have d : det3 (K (r' (i + 1)) - K (r' i)) (K (r' (i + 2)) - K (r' i)) (W t) = turn K r' i (W t) := by
        simp only [turn, det3, PiLp.sub_apply]; ring
      rwa [d] at q
    have s0 : s' ≠ 0 := fun h => by simp [h] at p
    have : Δ ^ 2 * ((s' * turn K r' i v) * (s' * turn K r' i (W t))) / s' ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (mul_nonpos_of_nonpos_of_nonneg (hq i) p.le)) (sq_nonneg _)
    refine le_of_eq_of_le ?_ this
    field_simp

/-- `two` with the first outline strict next to the view `x 5 - x 3`, toward `z - (J, c, k)`. -/
theorem finish {x K : Fin 7 → ℝ³} {L : ℝ³ →ₗ[ℝ] ℝ³} {o : ℝ³} (hx : ∀ i, x i = o + L (K i))
    (hL : det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) ≠ 0) {n l : ℕ} {r : Fin (n + 3) → Fin 7} {r' : Fin (l + 3) → Fin 7}
    (hr : Function.Injective r) (hr' : Function.Injective r') {t J c k : ℝ} (c0 : 0 < c) {w : ℝ³} (w0 : w ≠ 0)
    (Hr : Near K r !₂[1, 0, 0] (t • !₂[0, 0, 1] - !₂[J, c, k])) (Hw : ∀ i, 0 ≤ 1 * turn K r i w)
    (Hq : ∀ i, turn K r' i !₂[1, 0, 0] < 0 ∨ turn K r' i !₂[1, 0, 0] = 0 ∧ turn K r' i (t • !₂[0, 0, 1] - !₂[J, c, k]) ≤ 0)
    {W : ℝ → ℝ³} {w' : ℝ³} (hW : Tendsto W (𝓝 0) (𝓝 w')) (hc : ∀ᶠ s in 𝓝[>] (0:ℝ), Strict K r' (-1) (W s)) (e : -w' = w) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  have Ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Strict K r 1 (!₂[1, 0, 0] + δ • (t • !₂[0, 0, 1] - !₂[J, c, k])) ∧
      ∀ i, 1 * turn K r' i (!₂[1, 0, 0] + δ • (t • !₂[0, 0, 1] - !₂[J, c, k])) ≤ 0 := by
    refine (strict1 Hr).and (eventually_all.2 fun i => (ev_le (Hq i)).mono fun δ h => ?_)
    simp only [turn, det3_add, one_mul] at h ⊢; exact h
  obtain ⟨δ, ⟨hv, hq⟩, (δ0 : 0 < δ)⟩ := (Ev.and self_mem_nhdsWithin).exists
  refine two (s := 1) (s' := 1) (w := w) (W := fun s => -W s) hx hL hr hr' (fun h => ?_) w0 hv Hw hq (e ▸ hW.neg) ?_
  · have := congrArg (fun u : ℝ³ => u 1) h
    simp [δ0.ne', c0.ne'] at this
  · refine hc.mono fun s h i j h1 h2 => ?_
    have := h i j h1 h2
    have e : ∀ a b u : ℝ³, det3 a b (-u) = -det3 a b u := fun a b u => by simp only [det3, PiLp.neg_apply]; ring
    rw [e]; linear_combination this

/-! ### The coordinates -/

/-- The seven points for the origin `3` and the three edges from `3` to `5`, `4` and `6`. The number `g` is `1 / a`. -/
noncomputable def pts (g b m i d f J c k : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[J, c, k], !₂[i, -d, f], !₂[g, -(b * g), m * g], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

theorem coords {x : Fin 7 → ℝ³} {a b m i d f J c k : ℝ} (a0 : a ≠ 0)
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) :
    ∃ L : ℝ³ →ₗ[ℝ] ℝ³, (∀ n, x n = x 3 + L (pts a⁻¹ b m i d f J c k n)) ∧ det3 (L !₂[1, 0, 0]) (L !₂[0, 1, 0]) (L !₂[0, 0, 1]) ≠ 0 := by
  let L : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun u => u 0 • (x 5 - x 3) + u 1 • (x 4 - x 3) + u 2 • (x 6 - x 3)
      map_add' := fun u v => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun t u => by simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply] }
  have La : ∀ u, L u = u 0 • (x 5 - x 3) + u 1 • (x 4 - x 3) + u 2 • (x 6 - x 3) := fun _ => rfl
  have h2 : x 2 - x 3 = a⁻¹ • (x 5 - x 3) + (-(b * a⁻¹)) • (x 4 - x 3) + (m * a⁻¹) • (x 6 - x 3) := by
    have e : x 5 - x 3 - b • (x 4 - x 3) + m • (x 6 - x 3) = a • (x 2 - x 3) := by rw [h5]; abel
    rw [mul_comm b, mul_comm m, neg_smul, mul_smul, mul_smul, ← smul_neg, ← smul_add, ← smul_add, ← sub_eq_add_neg, e, inv_smul_smul₀ a0]
  refine ⟨L, fun n => ?_, ?_⟩
  · rw [← sub_eq_iff_eq_add']
    fin_cases n <;> simp [pts, La]
    · exact h0
    · rw [h1, sub_eq_add_neg (i • _)]
    · rw [h2, neg_smul]
  · simpa [La] using hΔ

/-! ### The edge `35` -/

section Edge35
variable {g b m i d f J c k : ℝ}

/-- What follows from the hypotheses on the edge `35`. -/
theorem facts1 (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (m0 : 0 < m) (mb : m < b) (ck : c + k < 1)
    (iq : d < b * i) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m)) :
    0 < b - b * k - c * m ∧ 0 < b - b * f + d * m := by
  have b0 : 0 < b := m0.trans mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have Z : 0 < b - b * k - c * m := by nlinarith [mul_lt_mul_of_pos_left mb c0, mul_lt_mul_of_pos_left (show c < 1 - k by linarith) b0]
  exact ⟨Z, pos_of_mul_pos_right ((mul_pos i0 Z).trans q4) J0.le⟩

/-- The quadrilateral `5 3 6 0` next to the view `-b (x 4 - x 3) + m (x 6 - x 3)`. -/
theorem cell1 (g0 : 0 < g) (g1 : g < 1) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m < b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q1 : b * (1 - J - k) ≤ c * m)
    (q3 : (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m)) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (q5 : g * (b - b * k - c * m) < J * b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict (pts g b m i d f J c k) ![5, 3, 6, 0] (-1) (!₂[0, -b, m] + t • !₂[1, 0, 0] + t ^ 2 • !₂[0, -1, 0]) := by
  have b0 : 0 < b := m0.trans mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 m0 mb ck iq q4
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have X : 0 < b * k + c * m := add_pos (mul_pos b0 k0) (mul_pos c0 m0)
  have AC : g * (b * k + c * m) < b * k + c * m := mul_lt_of_lt_one_left X g1
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_lt_mul_of_pos_left mb d0]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have q2 : m * (1 - J - c) < b * k := by
    rcases le_or_gt (1 - J - c) 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos m0.le h, mul_pos b0 k0]
    · nlinarith [mul_le_mul_of_nonneg_right mb.le h.le, mul_pos c0 (sub_pos.2 mb)]
  have Jm : J * m < J * b := mul_lt_mul_of_pos_left mb J0
  refine strict2 fun i j => ?_
  fin_cases i <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
  all_goals simp [pts, det3]
  all_goals rcases q1.lt_or_eq with q1' | q1'
  all_goals first
    | linarith
    | (left; positivity)
    | (left; linarith)
    | (right; refine ⟨by linarith, ?_⟩; (left; linarith))
    | (right; refine ⟨by ring1, ?_⟩; positivity)

/-- The signs for the pentagon `1 2 3 4 6`. Here `n` is `g` times the determinant of the face `126` in the view `x 5 - x 3`. -/
theorem pent1 {n T : ℝ} (g0 : 0 < g) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m < b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (hn : n = d - g * (b - b * f + d * m))
    (hT : T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i)
    (P : 0 < n ∨ n = 0 ∧ 0 < T) :
    Near (pts g b m i d f J c k) ![1, 2, 3, 4, 6] !₂[1, 0, 0] ((0:ℝ) • !₂[0, 0, 1] - !₂[J, c, k]) ∧
    ∀ i', 0 ≤ 1 * turn (k := 2) (pts g b m i d f J c k) ![1, 2, 3, 4, 6] i' !₂[0, b, -m] := by
  have b0 : 0 < b := m0.trans mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 m0 mb ck iq q4
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have X : 0 < b * k + c * m := add_pos (mul_pos b0 k0) (mul_pos c0 m0)
  have n0 : 0 ≤ n := by rcases P with h | h; exacts [h.le, h.1.ge]
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_lt_mul_of_pos_left mb d0]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have H1 : 0 < c * f + d * k + g * (b * f - d * m - (b * k + c * m)) := by
    have e : b * (c * f + d * k + g * (b * f - d * m - (b * k + c * m))) =
        (b * k + c * m) * n + (b * f - d * m) * (g * (b - b * k - c * m) + c) := by rw [hn]; ring
    refine pos_of_mul_pos_right (e ▸ ?_) b0.le
    exact add_pos_of_nonneg_of_pos (mul_nonneg X.le n0) (mul_pos Y (add_pos (mul_pos g0 Z) c0))
  have H2 : 0 < f + g * (b * f - d * m - m) := by
    have e : b * (f + g * (b * f - d * m - m)) = (b * f - d * m) * (1 + g * (b - m)) + m * n := by rw [hn]; ring
    refine pos_of_mul_pos_right (e ▸ ?_) b0.le
    exact add_pos_of_pos_of_nonneg (mul_pos Y (add_pos one_pos (mul_pos g0 (sub_pos.2 mb)))) (mul_nonneg m0.le n0)
  have H6 : g * (b - b * f + d * m) < b * i := by
    linarith
  have h7 : 0 < c * (1 - f) + d * (1 - k) := by
    have e : b * (c * (1 - f) + d * (1 - k)) = c * (b - b * f + d * m) + d * (b - b * k - c * m) := by ring
    exact pos_of_mul_pos_right (e ▸ add_pos (mul_pos c0 W) (mul_pos d0 Z)) b0.le
  have gH1 := mul_pos g0 H1
  have gH2 := mul_pos g0 H2
  have gm : 0 < g * m := mul_pos g0 m0
  have gY : 0 < g * (b * f - d * m) := mul_pos g0 Y
  have gX : 0 < g * (b * k + c * m) := mul_pos g0 X
  have im : i * m < i * b := mul_lt_mul_of_pos_left mb i0
  have abm : 0 < 1 + g * (b - m) := add_pos one_pos (mul_pos g0 (sub_pos.2 mb))
  have gabm := mul_pos g0 abm
  have gb : 0 < g * b := mul_pos g0 b0
  subst hn hT
  refine ⟨fun i' j => ?_, fun i' => ?_⟩
  · fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
    all_goals simp [pts, det3]
    all_goals rcases P with P | ⟨P1, P2⟩
    all_goals first
      | linarith
      | (left; positivity)
      | (left; linarith)
      | (right; refine ⟨by linarith, ?_⟩; linarith)
  · fin_cases i' <;> simp [turn, pts, det3]
    all_goals first
      | linarith

/-- The signs for the quadrilateral `2 3 4 6`. -/
theorem quad1 {n T : ℝ} (g0 : 0 < g) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m < b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (hn : n = d - g * (b - b * f + d * m))
    (hT : T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i)
    (P : n < 0 ∨ n = 0 ∧ T ≤ 0) :
    Near (pts g b m i d f J c k) ![2, 3, 4, 6] !₂[1, 0, 0] ((k / 2) • !₂[0, 0, 1] - !₂[J, c, k]) ∧
    ∀ i', 0 ≤ 1 * turn (k := 1) (pts g b m i d f J c k) ![2, 3, 4, 6] i' !₂[0, b, -m] := by
  have b0 : 0 < b := m0.trans mb
  have i0 : 0 < i := pos_of_mul_pos_right (d0.trans iq) b0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  obtain ⟨Z, W⟩ := facts1 J0 c0 d0 m0 mb ck iq q4
  have h8 : 0 < c + g * (b - b * k - c * m) := add_pos c0 (mul_pos g0 Z)
  have gh8 := mul_pos g0 h8
  have gm : 0 < g * m := mul_pos g0 m0
  have gb : 0 < g * b := mul_pos g0 b0
  have gc : 0 < g * c := mul_pos g0 c0
  have gZ : 0 < g * (b - b * k - c * m) := mul_pos g0 Z
  have abm : 0 < 1 + g * (b - m) := add_pos one_pos (mul_pos g0 (sub_pos.2 mb))
  have gabm := mul_pos g0 abm
  have kiq : 0 < k * (b * i - d) := mul_pos k0 (sub_pos.2 iq)
  have gX : 0 < g * (b * k + c * m) := mul_pos g0 (add_pos (mul_pos b0 k0) (mul_pos c0 m0))
  have gY : 0 < g * (b * f - d * m) := mul_pos g0 (sub_pos.2 L0)
  have gbk : 0 < g * (b * k) := mul_pos g0 (mul_pos b0 k0)
  have gcm : 0 < g * (c * m) := mul_pos g0 (mul_pos c0 m0)
  have fd : 0 < 1 + d - f := by
    have : b * f < b * (1 + d) := by nlinarith [mul_lt_mul_of_pos_left mb d0]
    have := lt_of_mul_lt_mul_left this b0.le
    linarith
  have gmb : g * m ≤ g * b := mul_le_mul_of_nonneg_left mb.le g0.le
  have gkiq : 0 < g * (k * (b * i - d)) := mul_pos g0 kiq
  subst hn hT
  refine ⟨fun i' j => ?_, fun i' => ?_⟩
  · fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
    all_goals simp [pts, det3]
    all_goals rcases P with P | ⟨P1, P2⟩
    all_goals first
      | linarith
      | (left; positivity)
      | (left; linarith)
      | (right; refine ⟨by linarith, ?_⟩; linarith)
  · fin_cases i' <;> simp [turn, pts, det3]
    all_goals first
      | linarith

/-- The turns of the quadrilateral `5 3 6 0` in the views from the segment `30` to the segment `56`. -/
theorem quad_turns1 {t : ℝ} (c0 : 0 < c) (t0 : 0 ≤ t) :
    ∀ i', turn (k := 1) (pts g b m i d f J c k) ![5, 3, 6, 0] i' !₂[1, 0, 0] < 0 ∨
      turn (k := 1) (pts g b m i d f J c k) ![5, 3, 6, 0] i' !₂[1, 0, 0] = 0 ∧
        turn (k := 1) (pts g b m i d f J c k) ![5, 3, 6, 0] i' (t • !₂[0, 0, 1] - !₂[J, c, k]) ≤ 0 := by
  intro i'
  have ct : 0 ≤ c * t := mul_nonneg c0.le t0
  fin_cases i' <;> simp [turn, pts, det3]
  all_goals first
      | linarith
      | (left; positivity)
      | (left; linarith)

theorem atEdge35 {x : Fin 7 → ℝ³} {a : ℝ} (a1 : 1 < a) (J0 : 0 < J) (c0 : 0 < c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (mb : m < b)
    (ck : c + k < 1) (iq : d < b * i) (L0 : d * m < b * f) (q1 : b * (1 - J - k) ≤ c * m)
    (q3 : (1 - J) * (b * f - d * m) < (1 - i) * (b * k + c * m)) (q4 : i * (b - b * k - c * m) < J * (b - b * f + d * m))
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  have b0 : 0 < b := m0.trans mb
  have a0 : 0 < a := one_pos.trans a1
  have g0 : 0 < a⁻¹ := inv_pos.2 a0
  have g1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ a1
  obtain ⟨Z, -⟩ := facts1 J0 c0 d0 m0 mb ck iq q4
  have q5 : a⁻¹ * (b - b * k - c * m) < J * b := by
    have e : b - b * k - c * m < J * a * b := by nlinarith [mul_pos (mul_pos J0 b0) (sub_pos.2 a1)]
    exact (inv_mul_lt_iff₀ a0).2 (e.trans_eq (by ring))
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  set g := a⁻¹
  have hW : Tendsto (fun t : ℝ => !₂[0, -b, m] + t • !₂[1, 0, 0] + t ^ 2 • !₂[0, -1, 0]) (𝓝 0) (𝓝 !₂[0, -b, m]) := by
    have c : Continuous fun t : ℝ => (!₂[0, -b, m] : ℝ³) + t • !₂[1, 0, 0] + t ^ 2 • !₂[0, -1, 0] := by fun_prop
    simpa using c.tendsto 0
  have w0 : (!₂[0, b, -m] : ℝ³) ≠ 0 := fun h => by
    have := congrArg (fun u : ℝ³ => u 1) h
    simp [b0.ne'] at this
  -- the other outline, next to the view `x 5 - x 3`
  have key : ∀ (n : ℕ) (r : Fin (n + 3) → Fin 7), Function.Injective r → ∀ t : ℝ, 0 ≤ t →
      Near (pts g b m i d f J c k) r !₂[1, 0, 0] (t • !₂[0, 0, 1] - !₂[J, c, k]) ∧
        (∀ i', 0 ≤ 1 * turn (pts g b m i d f J c k) r i' !₂[0, b, -m]) →
      ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
    intro n r hr t t0 ⟨Hr, Hw⟩
    exact finish (l := 1) (r' := ![5, 3, 6, 0]) hx hL hr (by decide) c0 w0 Hr Hw (quad_turns1 c0 t0) hW
      (cell1 g0 g1 J0 c0 d0 k0 m0 mb ck iq L0 q1 q3 q4 q5) (by ext j; fin_cases j <;> simp)
  -- the sign of the face `126` in the view `x 5 - x 3`
  obtain ⟨n, hn⟩ : ∃ n, n = d - g * (b - b * f + d * m) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = g * (J * b - J * b * f + J * d * m + b * i * k + c - c * f + c * i * m - d * k) - J * d - c * i := ⟨_, rfl⟩
  by_cases P : 0 < n ∨ n = 0 ∧ 0 < T
  · exact key 2 ![1, 2, 3, 4, 6] (by decide) 0 le_rfl (pent1 g0 J0 c0 d0 k0 m0 mb ck iq L0 q4 hn hT P)
  · have N0 : n ≤ 0 := le_of_not_gt fun h => P (Or.inl h)
    have T0 : n < 0 ∨ n = 0 ∧ T ≤ 0 := N0.lt_or_eq.imp id fun h => ⟨h, le_of_not_gt fun h' => P (Or.inr ⟨h, h'⟩)⟩
    exact key 1 ![2, 3, 4, 6] (by decide) (k / 2) (by linarith) (quad1 g0 J0 c0 d0 k0 m0 mb ck iq L0 q4 hn hT T0)

end Edge35

/-! ### The edge `51` -/

section Edge51
variable {a g b m i d f J c k : ℝ}

/-- What follows from the hypotheses on the edge `51`. -/
theorem facts2 (J0 : 0 < J) (J1 : J < 1) (F : 1 < J + c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (i0 : 0 < i)
    (iq : d < b * i) (L0 : d * m < b * f) (t : i + f < 1 + d) (E : (1 - i) * (1 - c - k) < J * (f - d))
    (r : c * (1 - f - i) < d * (J + k - 1))
    (pbc : k * (b * (1 - i) - d * (a - 1)) ≤ (J + c - 1) * (f * (a - 1) - m * (1 - i))) :
    0 < b ∧ 0 < f ∧ i < 1 ∧ 1 < a ∧ m * (1 - i) < f * (a - 1) ∧ (J + c - 1) * (1 - f - i) < d * k ∧ b * (1 - i) - d * (a - 1) < b * f - d * m ∧
      (J + c - 1) * (J - i - J * f) < k * (J * d + i * (1 - J)) := by
  have b0 : 0 < b := pos_of_mul_pos_left (d0.trans iq) i0.le
  have f0 : 0 < f := pos_of_mul_pos_right ((mul_pos d0 m0).trans L0) b0.le
  have F0 : 0 < J + c - 1 := by linarith
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have i1 : i < 1 := by
    by_contra h
    push Not at h
    have h1 : J * (f - d) ≤ J * (1 - i) := mul_le_mul_of_nonneg_left (by linarith) J0.le
    have h2 : (1 - i) * (1 - c - k) < (1 - i) * J := by linear_combination E + h1
    rcases h.lt_or_eq with h | h
    · have := (mul_lt_mul_left_of_neg (show 1 - i < 0 by linarith)).1 h2
      linarith
    · rw [← h] at h2; simp at h2
  have U : 0 < f * (a - 1) - m * (1 - i) := by
    by_contra h
    push Not at h
    have X : b * (1 - i) - d * (a - 1) ≤ 0 := nonpos_of_mul_nonpos_right (pbc.trans (mul_nonpos_of_nonneg_of_nonpos F0.le h)) k0
    have h1 := mul_pos (sub_pos.2 i1) Y
    have h2 := mul_nonpos_of_nonneg_of_nonpos f0.le X
    have : 0 < d * (f * (a - 1) - m * (1 - i)) := by linear_combination h1 + h2
    exact absurd (pos_of_mul_pos_right this d0.le) h.not_gt
  have u : m * (1 - i) < f * (a - 1) := sub_pos.1 U
  have a1 : 1 < a := by
    have : 0 < f * (a - 1) := (mul_pos m0 (sub_pos.2 i1)).trans u
    have := pos_of_mul_pos_right this f0.le
    linarith
  have ha : (J + c - 1) * (1 - f - i) < d * k := by
    rcases le_or_gt (1 - f - i) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos F0.le h).trans_lt (mul_pos d0 k0)
    · have h1 := mul_nonneg (sub_pos.2 J1).le h.le
      have h2 := mul_le_mul_of_nonneg_left (show J + k - 1 ≤ k by linarith) d0.le
      linear_combination r + h2 + h1
  refine ⟨b0, f0, i1, a1, u, ha, ?_, ?_⟩
  · set X := b * (1 - i) - d * (a - 1) with hX
    set Z := b * f - d * m with hZ
    set V := f * (a - 1) - m * (1 - i) with hV
    have e : d * V + f * X = (1 - i) * Z := by rw [hX, hZ, hV]; ring
    have h1 : X * (k * d + (J + c - 1) * f) ≤ (J + c - 1) * (1 - i) * Z := by
      have := mul_le_mul_of_nonneg_left pbc d0.le
      linear_combination this + (J + c - 1) * e
    have h2 : (J + c - 1) * (1 - i) < k * d + (J + c - 1) * f := by linear_combination ha
    refine lt_of_mul_lt_mul_right (h1.trans_lt (mul_lt_mul_of_pos_right h2 Y |>.trans_eq (mul_comm _ _))) ?_
    exact add_nonneg (mul_nonneg k0.le d0.le) (mul_nonneg F0.le f0.le)
  · have Jd : 0 < J * d := mul_pos J0 d0
    have is : 0 < i * (1 - J) := mul_pos i0 (sub_pos.2 J1)
    rcases le_or_gt (1 - f - i) 0 with h | h
    · have h1 := mul_nonpos_of_nonneg_of_nonpos J0.le h
      exact (mul_nonpos_of_nonneg_of_nonpos F0.le (by linear_combination h1 + is)).trans_lt (mul_pos k0 (add_pos Jd is))
    · have h1 := mul_lt_mul_of_pos_left ha J0
      have h2 := mul_pos F0 is
      have h3 := mul_pos k0 is
      linear_combination h1 + h2 + h3

/-- The quadrilateral `4 5 1 6` next to the view `-(1 - J - c) (x 4 - x 3) + k (x 6 - x 3)`. -/
theorem cell2 (g0 : 0 < g) (J0 : 0 < J) (J1 : J < 1) (F : 1 < J + c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (i0 : 0 < i) (i1 : i < 1)
    (b0 : 0 < b) (f0 : 0 < f) (g1 : g < 1) (iq : d < b * i)
    (ha : (J + c - 1) * (1 - f - i) < d * k) (hc : (J + c - 1) * (J - i - J * f) < k * (J * d + i * (1 - J)))
    (u : m * g * (1 - i) < f * (1 - g))
    (pbc : k * (b * g * (1 - i) - d * (1 - g)) ≤ (J + c - 1) * (f * (1 - g) - m * g * (1 - i)))
    (bqc : k * (g * (b * i - d)) ≤ (J + c - 1) * (i + g * (f - i * m - 1))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict (pts g b m i d f J c k) ![4, 5, 1, 6] (-1) (!₂[0, J + c - 1, k] + t • !₂[0, 1, 0] + t ^ 2 • !₂[1, 0, 0]) := by
  have F0 : 0 < J + c - 1 := by linarith
  have c0 : 0 < c := by linarith
  have s0 : 0 < 1 - J := sub_pos.2 J1
  have gU : 0 < f * (1 - g) - m * g * (1 - i) := sub_pos.2 u
  have v : 0 < i + g * (f - i * m - 1) := by
    have h1 : 0 < k * (g * (b * i - d)) := mul_pos k0 (mul_pos g0 (sub_pos.2 iq))
    exact pos_of_mul_pos_right (h1.trans_le bqc) F0.le
  have gF0 : 0 < g * (J + c - 1) := mul_pos g0 F0
  have gk : 0 < g * k := mul_pos g0 k0
  have iF0 : 0 < i * (J + c - 1) := mul_pos i0 F0
  have ik : 0 < i * k := mul_pos i0 k0
  have JF0 : 0 < J * (J + c - 1) := mul_pos J0 F0
  have Jk : 0 < J * k := mul_pos J0 k0
  have dk : 0 < d * k := mul_pos d0 k0
  have fF0 : 0 < f * (J + c - 1) := mul_pos f0 F0
  have EPB : 0 < f * (J + c - 1) + k * (d + 1 - i) := add_pos fF0 (mul_pos k0 (by linarith))
  have EPC : 0 < g * (m * (J + c - 1)) + k * (1 + g * b - g) :=
    add_pos (mul_pos g0 (mul_pos m0 F0)) (mul_pos k0 (by have := mul_pos g0 b0; linarith))
  have PBA : 0 < (1 - J) * (f * (J + c - 1) + k * (d + 1 - i)) := mul_pos s0 EPB
  refine strict2 fun i' j => ?_
  fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
  all_goals simp [pts, det3]
  all_goals rcases pbc.lt_or_eq with p | p
  all_goals rcases bqc.lt_or_eq with q | q
  all_goals first
    | linarith
    | (left; linarith)
    | (right; refine ⟨by ring1, Or.inl ?_⟩; linarith)
    | (right; refine ⟨by linarith, Or.inl ?_⟩; linarith)

/-- The signs for the pentagon `5 2 3 4 0`. -/
theorem pent2 (g0 : 0 < g) (g1 : g < 1) (J0 : 0 < J) (J1 : J < 1) (F : 1 < J + c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (i1 : i < 1)
    (b0 : 0 < b) (f0 : 0 < f) (L0 : d * m < b * f) (t : i + f < 1 + d) (E : (1 - i) * (1 - c - k) < J * (f - d))
    (r : c * (1 - f - i) < d * (J + k - 1)) (r1 : g * (b * (1 - i)) - d * (1 - g) < g * (b * f - d * m))
    (u : m * g * (1 - i) < f * (1 - g))
    (pbc : k * (b * g * (1 - i) - d * (1 - g)) ≤ (J + c - 1) * (f * (1 - g) - m * g * (1 - i))) :
    (∀ i' j, j ≠ (![5, 2, 3, 4, 0] : Fin 5 → Fin 7) i' → j ≠ (![5, 2, 3, 4, 0] : Fin 5 → Fin 7) (i' + 1) →
      0 < -1 * det3 (pts g b m i d f J c k (![5, 2, 3, 4, 0] (i' + 1)) - pts g b m i d f J c k (![5, 2, 3, 4, 0] i'))
            (pts g b m i d f J c k j - pts g b m i d f J c k (![5, 2, 3, 4, 0] i')) !₂[i - 1, -d, f] ∨
        -1 * det3 (pts g b m i d f J c k (![5, 2, 3, 4, 0] (i' + 1)) - pts g b m i d f J c k (![5, 2, 3, 4, 0] i'))
              (pts g b m i d f J c k j - pts g b m i d f J c k (![5, 2, 3, 4, 0] i')) !₂[i - 1, -d, f] = 0 ∧
          0 < -1 * det3 (pts g b m i d f J c k (![5, 2, 3, 4, 0] (i' + 1)) - pts g b m i d f J c k (![5, 2, 3, 4, 0] i'))
              (pts g b m i d f J c k j - pts g b m i d f J c k (![5, 2, 3, 4, 0] i')) !₂[1, 0, -1]) ∧
    ∀ i', 0 ≤ -1 * turn (k := 2) (pts g b m i d f J c k) ![5, 2, 3, 4, 0] i' !₂[0, J + c - 1, k] := by
  have F0 : 0 < J + c - 1 := by linarith
  have c0 : 0 < c := by linarith
  have s0 : 0 < 1 - J := sub_pos.2 J1
  have gU : 0 < f * (1 - g) - m * g * (1 - i) := sub_pos.2 u
  have Y : 0 < b * f - d * m := sub_pos.2 L0
  have gY : 0 < g * (b * f - d * m) := mul_pos g0 Y
  have r3 : 0 < (1 - J) * (g * (b * f - d * m)) + c * (f * (1 - g) - m * g * (1 - i)) - k * (b * g * (1 - i) - d * (1 - g)) := by
    have := mul_pos s0 (add_pos gY gU)
    linear_combination this + pbc
  have fm : 0 < f + m * (1 - i) := add_pos f0 (mul_pos m0 (sub_pos.2 i1))
  have gfm : 0 < g * (f + m * (1 - i)) := mul_pos g0 fm
  have ggfm : 0 < g * g * (f + m * (1 - i)) := mul_pos (mul_pos g0 g0) fm
  have ggY : 0 < g * g * (b * f - d * m) := mul_pos (mul_pos g0 g0) Y
  have q : 0 < b * (1 - i) + d := add_pos (mul_pos b0 (sub_pos.2 i1)) d0
  have r4 : 0 < g * g * (J * (b * f - d * m) + k * (b * (1 - i) + d) + c * (f + m * (1 - i))) :=
    mul_pos (mul_pos g0 g0) (add_pos (add_pos (mul_pos J0 Y) (mul_pos k0 q)) (mul_pos c0 fm))
  have de : 0 < J * f + k * (1 - i) := add_pos (mul_pos J0 f0) (mul_pos k0 (sub_pos.2 i1))
  have gde : 0 < g * (J * f + k * (1 - i)) := mul_pos g0 de
  have cfdk : 0 < c * f + d * k := add_pos (mul_pos c0 f0) (mul_pos d0 k0)
  have gcfdk : 0 < g * (c * f + d * k) := mul_pos g0 cfdk
  have gk : 0 < g * k := mul_pos g0 k0
  have Jk : 0 < J * k := mul_pos J0 k0
  have r6 : 0 < g * (J * (b * f - d * m)) + f * (J + c - 1) + (1 - c) * (f * (1 - g) - m * g * (1 - i)) +
      k * ((1 - i) * (1 + g * b) + g * d) := by
    have h1 : 0 < g * (J * (b * f - d * m)) := mul_pos g0 (mul_pos J0 Y)
    have h2 : 0 < k * ((1 - i) * (1 + g * b) + g * d) :=
      mul_pos k0 (add_pos (mul_pos (sub_pos.2 i1) (add_pos one_pos (mul_pos g0 b0))) (mul_pos g0 d0))
    have h3 : 0 ≤ f * (J + c - 1) + (1 - c) * (f * (1 - g) - m * g * (1 - i)) := by
      rcases le_or_gt c 1 with h | h
      · exact add_nonneg (mul_nonneg f0.le F0.le) (mul_nonneg (sub_nonneg.2 h) gU.le)
      · have h4 : f * (1 - g) - m * g * (1 - i) ≤ f := by
          have := mul_pos (mul_pos m0 g0) (sub_pos.2 i1)
          have := mul_pos f0 g0
          linarith
        have h5 := mul_le_mul (show c - 1 ≤ J + c - 1 by linarith) h4 gU.le F0.le
        linear_combination h5
    linarith
  have gr6 := mul_pos g0 r6
  have gr3 := mul_pos g0 r3
  have tC : 0 < g * g * (m * (J + c - 1) + b * k) :=
    mul_pos (mul_pos g0 g0) (add_pos (mul_pos m0 F0) (mul_pos b0 k0))
  have tP : 0 < (1 - J) * (g * (m * (J + c - 1)) + k * (1 + g * b - g)) :=
    mul_pos s0 (add_pos (mul_pos g0 (mul_pos m0 F0)) (mul_pos k0 (by have := mul_pos g0 b0; linarith)))
  have gtP := mul_pos g0 tP
  have r4' : 0 < g * (J * (b * f - d * m) + k * (b * (1 - i) + d) + c * (f + m * (1 - i))) :=
    mul_pos g0 (add_pos (add_pos (mul_pos J0 Y) (mul_pos k0 q)) (mul_pos c0 fm))
  have gq : 0 < g * (b * (1 - i) + d) := mul_pos g0 q
  have tC' : 0 < g * (m * (J + c - 1) + b * k) := mul_pos g0 (add_pos (mul_pos m0 F0) (mul_pos b0 k0))
  refine ⟨fun i' j => ?_, fun i' => ?_⟩
  · fin_cases i' <;> fin_cases j <;> intro h1 h2 <;> try first | exact (h1 rfl).elim | exact (h2 rfl).elim
    all_goals simp [pts, det3]
    all_goals first
      | linarith
      | (left; linarith)
      | (right; refine ⟨by ring1, ?_⟩; linarith)
  · fin_cases i' <;> simp [turn, pts, det3]
    all_goals first
      | linarith

/-- The turns of the quadrilateral `4 5 1 6` in the views from the segment `56` to the segment `14`. -/
theorem quad_turns2 (g b m J c k : ℝ) (t : i + f < 1 + d) :
    ∀ i', -turn (k := 1) (pts g b m i d f J c k) ![4, 5, 1, 6] i' !₂[i - 1, -d, f] < 0 ∨
      -turn (k := 1) (pts g b m i d f J c k) ![4, 5, 1, 6] i' !₂[i - 1, -d, f] = 0 ∧
        -turn (k := 1) (pts g b m i d f J c k) ![4, 5, 1, 6] i' !₂[1, 0, -1] ≤ 0 := by
  intro i'
  fin_cases i' <;> simp [turn, pts, det3]
  all_goals first
    | (left; linarith)
    | (right; exact ⟨by ring, by linarith⟩)

theorem atEdge51 {x : Fin 7 → ℝ³} (J0 : 0 < J) (J1 : J < 1) (F : 1 < J + c) (d0 : 0 < d) (k0 : 0 < k) (m0 : 0 < m) (i0 : 0 < i)
    (iq : d < b * i) (L0 : d * m < b * f) (t : i + f < 1 + d) (E : (1 - i) * (1 - c - k) < J * (f - d))
    (r : c * (1 - f - i) < d * (J + k - 1))
    (pbc : k * (b * (1 - i) - d * (a - 1)) ≤ (J + c - 1) * (f * (a - 1) - m * (1 - i)))
    (bqc : k * (b * i - d) ≤ (J + c - 1) * (a * i + f - i * m - 1))
    (h5 : x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3))
    (h0 : x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3))
    (h1 : x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3))
    (hΔ : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0) :
    ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (x i)) := by
  obtain ⟨b0, f0, i1, a1, u, ha, r1, hc⟩ := facts2 J0 J1 F d0 k0 m0 i0 iq L0 t E r pbc
  have a0 : 0 < a := one_pos.trans a1
  obtain ⟨L, hx, hL⟩ := coords a0.ne' h5 h0 h1 hΔ
  obtain ⟨g, hg⟩ : ∃ g, g = a⁻¹ := ⟨_, rfl⟩
  rw [← hg] at hx
  have g0 : 0 < g := hg ▸ inv_pos.2 a0
  have g1 : g < 1 := hg ▸ inv_lt_one_of_one_lt₀ a1
  have ga : g * a = 1 := hg ▸ inv_mul_cancel₀ a0.ne'
  -- the hypotheses with `g = 1 / a`
  have r1' : g * (b * (1 - i)) - d * (1 - g) < g * (b * f - d * m) := by
    linear_combination (mul_lt_mul_of_pos_left r1 g0) + d * ga
  have u' : m * g * (1 - i) < f * (1 - g) := by
    linear_combination (mul_lt_mul_of_pos_left u g0) + f * ga
  have pbc' : k * (b * g * (1 - i) - d * (1 - g)) ≤ (J + c - 1) * (f * (1 - g) - m * g * (1 - i)) := by
    linear_combination (mul_le_mul_of_nonneg_left pbc g0.le) + (d * k + (J + c - 1) * f) * ga
  have bqc' : k * (g * (b * i - d)) ≤ (J + c - 1) * (i + g * (f - i * m - 1)) := by
    linear_combination (mul_le_mul_of_nonneg_left bqc g0.le) + (J + c - 1) * i * ga
  obtain ⟨Hr, Hw⟩ := pent2 g0 g1 J0 J1 F d0 k0 m0 i1 b0 f0 L0 t E r r1' u' pbc'
  have Ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), Strict (pts g b m i d f J c k) ![5, 2, 3, 4, 0] (-1) (!₂[i - 1, -d, f] + δ • !₂[1, 0, -1]) ∧
      ∀ i', -1 * turn (pts g b m i d f J c k) (k := 1) ![4, 5, 1, 6] i' (!₂[i - 1, -d, f] + δ • !₂[1, 0, -1]) ≤ 0 := by
    refine (strict1 Hr).and (eventually_all.2 fun i' => (ev_le (quad_turns2 g b m J c k t i')).mono fun δ h => ?_)
    simp only [turn, det3_add] at h ⊢; linear_combination h
  obtain ⟨δ, hv, hq⟩ := Ev.exists
  have hW : Tendsto (fun s : ℝ => !₂[0, J + c - 1, k] + s • !₂[0, 1, 0] + s ^ 2 • !₂[1, 0, 0]) (𝓝 0) (𝓝 !₂[0, J + c - 1, k]) := by
    have e : Continuous fun s : ℝ => (!₂[0, J + c - 1, k] : ℝ³) + s • !₂[0, 1, 0] + s ^ 2 • !₂[1, 0, 0] := by fun_prop
    simpa using e.tendsto 0
  refine two (k := 2) (l := 1) (r := ![5, 2, 3, 4, 0]) (r' := ![4, 5, 1, 6]) hx hL (by decide) (by decide) (fun h => ?_) (fun h => ?_)
    hv Hw hq hW (cell2 g0 J0 J1 F d0 k0 m0 i0 i1 b0 f0 g1 iq ha hc u' pbc' bqc')
  · have := congrArg (fun u : ℝ³ => u 1) h
    simp [d0.ne'] at this
  · have := congrArg (fun u : ℝ³ => u 2) h
    simp [k0.ne'] at this

end Edge51

/-! ### The theorems and two solids -/

theorem _root_.MinimalityExtra.bipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert :
    BipyramidWithAnOutlineNextToTheApexEdge35IsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ a1 J0 c0 d0 k0 m0 mb ck iq L0 q1 q3 q4 => atEdge35 a1 J0 c0 d0 k0 m0 mb ck iq L0 q1 q3 q4 h5 h0 h1 hΔ

theorem _root_.MinimalityExtra.bipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert :
    BipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ h5 h0 h1 hΔ J0 J1 F d0 k0 m0 i0 iq L0 t E r pbc bqc => atEdge51 J0 J1 F d0 k0 m0 i0 iq L0 t E r pbc bqc h5 h0 h1 hΔ

/-- The coordinates of `pts` are the coordinates of the two theorems. -/
theorem pts_coords {a b m i d f J c k : ℝ} (a0 : a ≠ 0) :
    let x := pts a⁻¹ b m i d f J c k
    x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧
    x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
    x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧
    det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext j; fin_cases j <;> simp [pts, a0] <;> field_simp <;> ring
  · ext j; fin_cases j <;> simp [pts]
  · ext j; fin_cases j <;> simp [pts]
  · simp [pts, det3]

/-- A solid for the edge `35`. -/
noncomputable def ex35 : Fin 7 → ℝ³ := pts (27 / 10)⁻¹ (7 / 2) (7 / 5) (16 / 25) (13 / 10) (41 / 50) (22 / 25) (33 / 100) (1 / 25)

theorem ex35_isLocallyRupert : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (ex35 i)) := by
  obtain ⟨h5, h0, h1, hΔ⟩ := pts_coords (a := 27 / 10) (b := 7 / 2) (m := 7 / 5) (i := 16 / 25) (d := 13 / 10) (f := 41 / 50)
    (J := 22 / 25) (c := 33 / 100) (k := 1 / 25) (by norm_num)
  exact atEdge35 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 h0 h1 hΔ

/-- A solid for the edge `51`. -/
noncomputable def ex51 : Fin 7 → ℝ³ :=
  pts (62037 / 10000)⁻¹ (18017 / 10000) (881 / 10000) (1941 / 10000) (1461 / 5000) (8073 / 10000) (87 / 400) (1011 / 1000) (3889 / 5000)

theorem ex51_isLocallyRupert : ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => A (ex51 i)) := by
  obtain ⟨h5, h0, h1, hΔ⟩ := pts_coords (a := 62037 / 10000) (b := 18017 / 10000) (m := 881 / 10000) (i := 1941 / 10000) (d := 1461 / 5000)
    (f := 8073 / 10000) (J := 87 / 400) (c := 1011 / 1000) (k := 3889 / 5000) (by norm_num)
  exact atEdge51 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5 h0 h1 hΔ

theorem outer {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {m : ℝ³} (c : ℝ) (h : ∀ j, (j ∈ t → ⟪m, x j⟫ = c) ∧ (j ∉ t → ⟪m, x j⟫ < c)) : IsOuterNormal x t m :=
  fun i hi j => by rw [(h i).1 hi]; exact h j

/-- `ex35` has the ten faces of a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. -/
theorem ex35_faces : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ n, IsOuterNormal ex35 t n := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[1613, 420, 1374], outer (1613) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[105, -89, -95], outer (105) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[0, -2, -5], outer (0) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[0, 0, -1], outer (0) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three]⟩
  · exact ⟨!₂[4, 4, -21], outer (4) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[6537, 2280, 6776], outer (6776) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-265, -163, 235], outer (235) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-7, -2, 0], outer (0) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-1, 0, 0], outer (0) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three]⟩
  · exact ⟨!₂[63, 88, 88], outer (88) fun j => by fin_cases j <;> simp [ex35, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩

/-- `ex51` has the ten faces of a bipyramid over the pentagon `0 1 2 3 4` with the apexes `5` and `6`. -/
theorem ex51_faces : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))), ∃ n, IsOuterNormal ex51 t n := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[104345346, 488323, 104341140], outer (104345346) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[142876959, -412994722, -6853111], outer (142876959) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[0, -881, -18017], outer (0) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[0, 0, -1], outer (0) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three]⟩
  · exact ⟨!₂[7778, 7778, -2285], outer (7778) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[8658218, 40559, 8659620], outer (8659620) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-20568439, -14204828, 821571], outer (821571) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-18017, -10000, 0], outer (0) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩
  · exact ⟨!₂[-1, 0, 0], outer (0) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three]⟩
  · exact ⟨!₂[-272, 75, 75], outer (75) fun j => by fin_cases j <;> simp [ex51, pts, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩

end MinimalityExtra.TwoOutlinesAtAnEdge
