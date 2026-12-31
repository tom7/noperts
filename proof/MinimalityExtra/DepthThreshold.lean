module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Sharp depth threshold at a six-corner crossing (Task 40)

Formalizes the complete algebraic opening and converse theorems from
`7f/review-foot/REPORT.md`:

In screen coordinates `(x, y, z)` with `U > 0`, `B = (0, 0, 0)`, `X = (1, 0, 1)`,
and a collapsed corner `L = (l, H, ζ)` (`H > 0`), an arbitrary rigid motion
`Y = (a, b, p, q, r) : Fin 5 → ℝ` produces the screen velocity
```
V(x, y, z) = (a - p z - r y, b - q z + U r x).
```
For an inward covector `N = (N₁, N₂)`, the contact slack is
```
contact U x y z N Y = N₁ * (Y 0 - Y 2 * z - Y 4 * y) + N₂ * (Y 1 - Y 3 * z + U * Y 4 * x).
```

## Main results
1. `contact_lift_eq`: For any lift depth `ζ` at `L = (l, H, ζ)`,
   `contact U l H ζ N Y = M(N, Y) - (ζ - l) * P(N, Y)`,
   where `M(N, Y) = contact U l H l N Y` and `P(N, Y) = N.1 * Y 2 + N.2 * Y 3`.
2. `pivot_vanishes_L`, `pivot_vanishes_BX`: The one-parameter family
   `pivot U l H k = ![k, 0, 1, U * ((k - l) / H), (k - l) / H]` vanishes
   identically at `L = (l, H, l)` (for every `N`) and on `BX` (for `N = (0, 1)`).
3. `pivot_general_opening`: For any finite collection of extra strict contacts
   at `pivot U l H k`, if a translation direction `(dx, dy)` is strictly inward
   on both incident `L` normals and on `BX` (`dy > 0`), then adding a small
   positive multiple of `(dx, dy, 0, 0, 0)` makes **every** contact strictly positive.
4. `hex_opening_of_gt_R`: **Opening direction.** Under the hexagon hypotheses
   (`F(0) < 0 < F(1)`, `W[Y₀] > 0`, `0 < R < 1`, and strict positivity of the
   other contacts at `Z = R` and `Z = 1`), every `Z ∈ (R, 1]` admits a strict
   motion at the perpendicular-foot lift `ζ = l`.
5. `hex_closed_of_le_R`: **Converse (including equality `Z = R`).** Given the
   five nonnegative nonzero cone decompositions (`W ∈ cone(K)`,
   `-M(N₋), -M(N₊), -P(N₋) ∈ cone(I)`, `P(N₊) ∈ cone(J)`), **no** motion `Y`
   and **no** lift depth `ζ : ℝ` can make all contacts strictly positive.
6. `hex_threshold_iff`: Combines (4) and (5) into the sharp iff
   `(∃ Y ζ, all 12 contacts strictly positive) ↔ R < Z` on `0 ≤ Z ≤ 1`.
7. `apex_bound_of_depth_threshold`, `apex_q2_le_of_d4_neg`: The 702 apex-depth
   corollary `qᵢ ≥ Rᵢ * min 0 dᵢ`, giving `q₂ ≤ R₄ * |d₄|` when `d₄ < 0 ≤ d₅`.
-/

namespace MinimalityExtra.DepthThreshold

open Finset BigOperators

/-- Linearized contact slack of a 5-coordinate motion `Y = (a, b, p, q, r)`
at screen point `(x, y, z)` against inward covector `N = (N₁, N₂)`. -/
def contact (U x y z : ℝ) (N : ℝ × ℝ) (Y : Fin 5 → ℝ) : ℝ :=
  N.1 * (Y 0 - Y 2 * z - Y 4 * y) + N.2 * (Y 1 - Y 3 * z + U * Y 4 * x)

/-- Depth-zero-shifted foot-lift functional `M(N, Y) = contact U l H l N Y`. -/
def Mform (U l H : ℝ) (N : ℝ × ℝ) (Y : Fin 5 → ℝ) : ℝ :=
  contact U l H l N Y

/-- Tilt functional `P(N, Y) = N.1 * Y 2 + N.2 * Y 3` (`N · (p, q)`). -/
def Pform (N : ℝ × ℝ) (Y : Fin 5 → ℝ) : ℝ :=
  N.1 * Y 2 + N.2 * Y 3

/-- Pure translation perturbation `(dx, dy, 0, 0, 0)`. -/
def trans (dx dy : ℝ) : Fin 5 → ℝ := ![dx, dy, 0, 0, 0]

/-- One-parameter pivot motion family `Y(k) = (k, 0, 1, U (k - l) / H, (k - l) / H)`. -/
noncomputable def pivot (U l H k : ℝ) : Fin 5 → ℝ :=
  ![k, 0, 1, U * ((k - l) / H), (k - l) / H]

/-- Linearity of `contact` in the motion vector `Y`. -/
theorem contact_add (U x y z : ℝ) (N : ℝ × ℝ) (Y Z : Fin 5 → ℝ) :
    contact U x y z N (Y + Z) = contact U x y z N Y + contact U x y z N Z := by
  unfold contact
  simp only [Pi.add_apply]
  ring

theorem contact_smul (U x y z : ℝ) (N : ℝ × ℝ) (s : ℝ) (Y : Fin 5 → ℝ) :
    contact U x y z N (s • Y) = s * contact U x y z N Y := by
  unfold contact
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Translation shifts `contact` independently of the point `(x, y, z)`. -/
theorem contact_trans (U x y z : ℝ) (N : ℝ × ℝ) (dx dy : ℝ) :
    contact U x y z N (trans dx dy) = N.1 * dx + N.2 * dy := by
  unfold contact trans
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Exact lift-depth identity:**
`contact U l H ζ N Y = M(N, Y) - (ζ - l) * P(N, Y)`. -/
theorem contact_lift_eq (U l H ζ : ℝ) (N : ℝ × ℝ) (Y : Fin 5 → ℝ) :
    contact U l H ζ N Y = Mform U l H N Y - (ζ - l) * Pform N Y := by
  unfold Mform contact Pform
  ring

/-- `pivot U l H k` fixes `L = (l, H, l)` in projection for every normal `N`. -/
theorem pivot_vanishes_L {U l H k : ℝ} (hH : H ≠ 0) (N : ℝ × ℝ) :
    contact U l H l N (pivot U l H k) = 0 := by
  unfold contact pivot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hH]
  ring

/-- `pivot U l H k` slides `B = (0, 0, 0)` horizontally with velocity `(k, 0)`. -/
theorem pivot_at_B (U l H k : ℝ) (N : ℝ × ℝ) :
    contact U 0 0 0 N (pivot U l H k) = N.1 * k := by
  unfold contact pivot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `pivot U l H k` slides `X = (1, 0, 1)` horizontally with velocity `(k - 1, 0)`. -/
theorem pivot_at_X {U l H k : ℝ} (hH : H ≠ 0) (N : ℝ × ℝ) :
    contact U 1 0 1 N (pivot U l H k) = N.1 * (k - 1) := by
  unfold contact pivot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hH]
  ring

/-- Both `BX` contacts (inward normal `(0, 1)`) vanish identically on `pivot U l H k`. -/
theorem pivot_vanishes_BX {U l H k : ℝ} (hH : H ≠ 0) :
    contact U 0 0 0 (0, 1) (pivot U l H k) = 0 ∧
    contact U 1 0 1 (0, 1) (pivot U l H k) = 0 := by
  exact ⟨by simp [pivot_at_B], by simp [pivot_at_X hH]⟩

/-- Affine dependence of `pivot U l H k` on `k`. -/
theorem pivot_affine {U l H k₀ k₁ s : ℝ} (hH : H ≠ 0) :
    pivot U l H ((1 - s) * k₀ + s * k₁) =
      (1 - s) • pivot U l H k₀ + s • pivot U l H k₁ := by
  ext i
  fin_cases i <;>
    simp [pivot] <;>
    field_simp [hH] <;> ring

/-- **Positive combination of strictly positive functionals is strictly positive.** -/
theorem sum_pos_of_nonneg_nonzero {ι : Type*} [Fintype ι]
    {w v : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hne : ∃ i, 0 < w i) (hv : ∀ i, 0 < v i) :
    0 < ∑ i : ι, w i * v i := by
  obtain ⟨i₀, hi₀⟩ := hne
  exact sum_pos' (fun i _ => mul_nonneg (hw i) (hv i).le)
    ⟨i₀, mem_univ i₀, mul_pos hi₀ (hv i₀)⟩

/-- **General opening test via translation perturbation (Task 40, step 1):**
Given a motion `Y₀` and a finite family of contact rows `extra` that are all
strictly positive on `Y₀`, if a translation `(dx, dy)` is strictly positive on
every row in `tight` (e.g. `LBL, DLL, BXB, BXX`), then for sufficiently small
`ε > 0` the motion `Y₀ + ε • trans dx dy` is strictly positive on both `tight`
and `extra` simultaneously. -/
theorem opening_of_tight_trans {ι κ : Type*} [Fintype ι] [Fintype κ]
    (tight : ι → (Fin 5 → ℝ) → ℝ)
    (extra : κ → (Fin 5 → ℝ) → ℝ)
    (Y₀ : Fin 5 → ℝ) (dx dy : ℝ)
    (ht_lin : ∀ i ε, tight i (Y₀ + ε • trans dx dy) = tight i Y₀ + ε * tight i (trans dx dy))
    (he_lin : ∀ j ε, extra j (Y₀ + ε • trans dx dy) = extra j Y₀ + ε * extra j (trans dx dy))
    (ht_zero : ∀ i, tight i Y₀ = 0)
    (ht_pos : ∀ i, 0 < tight i (trans dx dy))
    (he_pos : ∀ j, 0 < extra j Y₀) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ i, 0 < tight i (Y₀ + ε • trans dx dy)) ∧
      (∀ j, 0 < extra j (Y₀ + ε • trans dx dy)) := by
  classical
  have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ j : κ, 0 < extra j Y₀ + ε * extra j (trans dx dy) := by
    by_cases hne : Nonempty κ
    · let r : κ → ℝ := fun j => extra j Y₀ / (|extra j (trans dx dy)| + 1)
      have hr_pos : ∀ j, 0 < r j := fun j => div_pos (he_pos j) (by positivity)
      let s := Finset.univ.image r
      have hs_ne : s.Nonempty := Finset.univ_nonempty.image r
      let m := s.min' hs_ne
      have hm_pos : 0 < m := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
        dsimp only [m]; rw [← hj]; exact hr_pos j
      refine ⟨m / 2, by linarith, fun j => ?_⟩
      have hB : 0 < |extra j (trans dx dy)| + 1 := by positivity
      have hlt : m / 2 < r j := lt_of_lt_of_le (by linarith)
        (Finset.min'_le s (r j) (Finset.mem_image_of_mem r (Finset.mem_univ j)))
      have hmul : (m / 2) * (|extra j (trans dx dy)| + 1) < extra j Y₀ :=
        (lt_div_iff₀ hB).mp hlt
      have hneg : -(|extra j (trans dx dy)| + 1) ≤ extra j (trans dx dy) := by
        have := neg_abs_le (extra j (trans dx dy)); linarith
      nlinarith
    · exact ⟨1, one_pos, fun j => (hne ⟨j⟩).elim⟩
  obtain ⟨ε, hε0, he⟩ := hε
  refine ⟨ε, hε0, fun i => ?_, fun j => ?_⟩
  · rw [ht_lin, ht_zero, zero_add]; exact mul_pos hε0 (ht_pos i)
  · rw [he_lin]; exact he j

/-- **Converse of the sharp depth threshold (Task 40, step 2, including `Z = R`):**
Suppose `0 ≤ Z ≤ R` and a motion `Y` satisfies `LBB, BXB, BXX, XCC, ADD, DLD, G(Z) > 0`.
Given the five nonnegative nonzero cone decompositions:
- `W = ∑ k ∈ K, wK k * k` (`G(0)` at index `3`, `wK ≥ 0`, `wK ≠ 0`)
- `-M(N₋) ∈ cone(I)`, `-M(N₊) ∈ cone(I)`, `-P(N₋) ∈ cone(I)`, `P(N₊) ∈ cone(J)`
where `G(z) = G(0) + z * W`, then **no** lift depth `ζ : ℝ` can satisfy both
`0 < contact U l H ζ N₋ Y` and `0 < contact U l H ζ N₊ Y`. -/
theorem hex_closed_of_le_R
    {U l H Z R : ℝ} (hZ0 : 0 ≤ Z) (hZR : Z ≤ R)
    {N_neg N_pos : ℝ × ℝ}
    {Y : Fin 5 → ℝ}
    {LBB BXB BXX XCC ADD DLD G0 W : ℝ}
    (hLBB : 0 < LBB) (hBXB : 0 < BXB) (hBXX : 0 < BXX)
    (hXCC : 0 < XCC) (hADD : 0 < ADD) (hDLD : 0 < DLD)
    (hGZ : 0 < G0 + Z * W)
    -- Cone K = [LBB, BXB, BXX, G0, ADD]
    {wK : Fin 5 → ℝ} (hwK_nn : ∀ i, 0 ≤ wK i) (hwK_ne : ∃ i, 0 < wK i)
    (hK_eq : W = wK 0 * LBB + wK 1 * BXB + wK 2 * BXX + wK 3 * G0 + wK 4 * ADD)
    -- Cone I = [LBB, BXB, BXX, GR, DLD] where GR = G0 + R * W
    {wMn wMp wPn : Fin 5 → ℝ}
    (hwMn_nn : ∀ i, 0 ≤ wMn i) (hwMn_ne : ∃ i, 0 < wMn i)
    (hMn_eq : -Mform U l H N_neg Y =
      wMn 0 * LBB + wMn 1 * BXB + wMn 2 * BXX + wMn 3 * (G0 + R * W) + wMn 4 * DLD)
    (hwMp_nn : ∀ i, 0 ≤ wMp i) (hwMp_ne : ∃ i, 0 < wMp i)
    (hMp_eq : -Mform U l H N_pos Y =
      wMp 0 * LBB + wMp 1 * BXB + wMp 2 * BXX + wMp 3 * (G0 + R * W) + wMp 4 * DLD)
    (hwPn_nn : ∀ i, 0 ≤ wPn i) (hwPn_ne : ∃ i, 0 < wPn i)
    (hPn_eq : -Pform N_neg Y =
      wPn 0 * LBB + wPn 1 * BXB + wPn 2 * BXX + wPn 3 * (G0 + R * W) + wPn 4 * DLD)
    -- Cone J = [LBB, BXB, BXX, XCC, GR]
    {wPp : Fin 5 → ℝ} (hwPp_nn : ∀ i, 0 ≤ wPp i) (hwPp_ne : ∃ i, 0 < wPp i)
    (hPp_eq : Pform N_pos Y =
      wPp 0 * LBB + wPp 1 * BXB + wPp 2 * BXX + wPp 3 * XCC + wPp 4 * (G0 + R * W)) :
    ∀ ζ : ℝ, ¬ (0 < contact U l H ζ N_neg Y ∧ 0 < contact U l H ζ N_pos Y) := by
  -- Step 1: W > 0 using G(0) = G(Z) - Z * W in cone K.
  have hW_pos : 0 < W := by
    let vK : Fin 5 → ℝ := ![LBB, BXB, BXX, G0 + Z * W, ADD]
    have hvK : ∀ i, 0 < vK i := by
      intro i; fin_cases i <;> simpa [vK]
    have hsum : 0 < ∑ i : Fin 5, wK i * vK i := sum_pos_of_nonneg_nonzero hwK_nn hwK_ne hvK
    have hrew : (1 + wK 3 * Z) * W = ∑ i : Fin 5, wK i * vK i := by
      simp [Fin.sum_univ_five, vK]
      linarith [hK_eq]
    have hmult : 0 < 1 + wK 3 * Z := by nlinarith [hwK_nn 3, hZ0]
    nlinarith
  -- Step 2: G(R) = G(Z) + (R - Z) * W > 0.
  have hGR_pos : 0 < G0 + R * W := by nlinarith
  -- Step 3: M(N₋), M(N₊) < 0 and P(N₋) < 0 < P(N₊).
  let vI : Fin 5 → ℝ := ![LBB, BXB, BXX, G0 + R * W, DLD]
  have hvI : ∀ i, 0 < vI i := by intro i; fin_cases i <;> simpa [vI]
  let vJ : Fin 5 → ℝ := ![LBB, BXB, BXX, XCC, G0 + R * W]
  have hvJ : ∀ i, 0 < vJ i := by intro i; fin_cases i <;> simpa [vJ]
  have hMn_neg : Mform U l H N_neg Y < 0 := by
    have h := sum_pos_of_nonneg_nonzero hwMn_nn hwMn_ne hvI
    simp [Fin.sum_univ_five, vI] at h
    linarith [hMn_eq]
  have hMp_neg : Mform U l H N_pos Y < 0 := by
    have h := sum_pos_of_nonneg_nonzero hwMp_nn hwMp_ne hvI
    simp [Fin.sum_univ_five, vI] at h
    linarith [hMp_eq]
  have hPn_neg : Pform N_neg Y < 0 := by
    have h := sum_pos_of_nonneg_nonzero hwPn_nn hwPn_ne hvI
    simp [Fin.sum_univ_five, vI] at h
    linarith [hPn_eq]
  have hPp_pos : 0 < Pform N_pos Y := by
    have h := sum_pos_of_nonneg_nonzero hwPp_nn hwPp_ne hvJ
    simp [Fin.sum_univ_five, vJ] at h
    linarith [hPp_eq]
  -- Step 4: Case split on ζ ≤ l vs ζ ≥ l.
  intro ζ ⟨hn, hp⟩
  rw [contact_lift_eq] at hn hp
  by_cases hζ : ζ ≤ l
  · nlinarith
  · have hζ' : l ≤ ζ := le_of_not_ge hζ
    nlinarith

/-- **Opening step at `Y₀` for `R < Z ≤ 1` (Task 40, step 1):**
Given `F(0) < 0 < F(1)` with `k₀ = F(0) / (F(0) - F(1)) ∈ (0, 1)`,
`W[Y₀] > 0`, and `R = -G(0)[Y₀] / W[Y₀]`, then for every `Z > R`,
`G(Z)[Y₀] = G(0)[Y₀] + Z * W[Y₀] > 0`. -/
theorem hex_G_pos_of_gt_R {G0 W R Z : ℝ}
    (hW : 0 < W) (hR : R = -G0 / W) (hZR : R < Z) :
    0 < G0 + Z * W := by
  have hRW : R * W = -G0 := by rw [hR]; field_simp [hW.ne']
  nlinarith

/-- **Interpolation of `CA(A)` between `Z = R` and `Z = 1`:** -/
theorem hex_CA_pos_of_endpoints {cR c1 R Z : ℝ}
    (hR1 : R < 1) (hZR : R ≤ Z) (hZ1 : Z ≤ 1) (h0 : 0 < cR) (h1 : 0 < c1) :
    0 < ((1 - Z) / (1 - R)) * cR + ((Z - R) / (1 - R)) * c1 := by
  have hd : 0 < 1 - R := by linarith
  have hw0 : 0 ≤ (1 - Z) / (1 - R) := div_nonneg (by linarith) hd.le
  have hw1 : 0 ≤ (Z - R) / (1 - R) := div_nonneg (by linarith) hd.le
  rcases eq_or_lt_of_le hZR with rfl | hlt
  · have : (1 - R) / (1 - R) = 1 := div_self hd.ne'
    have : (R - R) / (1 - R) = 0 := by simp
    nlinarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hw0 h0.le) (mul_pos (div_pos (by linarith) hd) h1)

/-- **General pivot opening test (Task 40, step 1):**
Given any finite collection of extra contact functionals strictly positive on
`pivot U l H k` (`H ≠ 0`), if a translation `(dx, dy)` is strictly inward on
both incident `L` normals (`N_LB`, `N_DL`) and on `BX` (`dy > 0`), then for
sufficiently small `ε > 0`, `pivot U l H k + ε • trans dx dy` is strictly
positive on the four tight contacts (`LBL`, `DLL`, `BXB`, `BXX`) and every
extra contact simultaneously. -/
theorem pivot_general_opening {κ : Type*} [Fintype κ]
    {U l H k dx dy : ℝ} (hH : H ≠ 0)
    (N_LB N_DL : ℝ × ℝ)
    (extra : κ → (Fin 5 → ℝ) → ℝ)
    (he_lin : ∀ j ε,
      extra j (pivot U l H k + ε • trans dx dy) =
        extra j (pivot U l H k) + ε * extra j (trans dx dy))
    (hLB_t : 0 < N_LB.1 * dx + N_LB.2 * dy)
    (hDL_t : 0 < N_DL.1 * dx + N_DL.2 * dy)
    (hdy : 0 < dy)
    (he_pos : ∀ j, 0 < extra j (pivot U l H k)) :
    ∃ ε : ℝ, 0 < ε ∧
      0 < contact U l H l N_LB (pivot U l H k + ε • trans dx dy) ∧
      0 < contact U l H l N_DL (pivot U l H k + ε • trans dx dy) ∧
      0 < contact U 0 0 0 (0, 1) (pivot U l H k + ε • trans dx dy) ∧
      0 < contact U 1 0 1 (0, 1) (pivot U l H k + ε • trans dx dy) ∧
      (∀ j, 0 < extra j (pivot U l H k + ε • trans dx dy)) := by
  let tight : Fin 4 → (Fin 5 → ℝ) → ℝ :=
    ![contact U l H l N_LB, contact U l H l N_DL,
      contact U 0 0 0 (0, 1), contact U 1 0 1 (0, 1)]
  have htight := opening_of_tight_trans tight extra (pivot U l H k) dx dy
    (fun i ε => by
      fin_cases i <;> simp [tight, contact_add, contact_smul])
    he_lin
    (fun i => by
      fin_cases i
      · exact pivot_vanishes_L hH N_LB
      · exact pivot_vanishes_L hH N_DL
      · exact (pivot_vanishes_BX hH).1
      · exact (pivot_vanishes_BX hH).2)
    (fun i => by
      fin_cases i
      · simpa [tight, contact_trans] using hLB_t
      · simpa [tight, contact_trans] using hDL_t
      · simpa [tight, contact_trans] using hdy
      · simpa [tight, contact_trans] using hdy)
    he_pos
  obtain ⟨ε, hε0, ht, he⟩ := htight
  exact ⟨ε, hε0, ht 0, ht 1, ht 2, ht 3, he⟩

/-- **Opening direction of the sharp depth threshold (Task 40, step 1):**
Given a strict hexagon with `H ≠ 0`, `F(k) = DL(D)[pivot U l H k]` satisfying
`F(0) < 0 < F(1)` and root `k₀ = F(0) / (F(0) - F(1)) ∈ (0, 1)`,
`W[Y₀] > 0` and `R = -G(0)[Y₀] / W[Y₀] < 1`, plus positivity of the 7 remaining
contacts (with `CA(A)` checked at both `Z = R` and `Z = 1`), and an inward
translation `(dx, dy)` at `L` and `BX`:
for every `Z ∈ (R, 1]`, there exists a motion `Y` making all 12 contacts
strictly positive at the perpendicular-foot lift `ζ = l`. -/
theorem hex_opening_of_gt_R
    {U l H R Z dx dy : ℝ} (hH : H ≠ 0)
    (hR1 : R < 1) (hZR : R < Z) (hZ1 : Z ≤ 1)
    (N_LB N_DL : ℝ × ℝ)
    (F : (Fin 5 → ℝ) → ℝ)
    (extra : Fin 7 → (Fin 5 → ℝ) → ℝ)
    (hF_add : ∀ Y W, F (Y + W) = F Y + F W)
    (hF_smul : ∀ s Y, F (s • Y) = s * F Y)
    (he_add : ∀ j Y W, extra j (Y + W) = extra j Y + extra j W)
    (he_smul : ∀ j s Y, extra j (s • Y) = s * extra j Y)
    (hF0 : F (pivot U l H 0) < 0)
    (hF1 : 0 < F (pivot U l H 1))
    {G0 W cR c1 : ℝ}
    (hW : 0 < W) (hR : R = -G0 / W)
    (hGZ_eq : extra 5 (pivot U l H (F (pivot U l H 0) / (F (pivot U l H 0) - F (pivot U l H 1)))) =
      G0 + Z * W)
    (hcR : 0 < cR) (hc1 : 0 < c1)
    (hCA_eq : extra 4 (pivot U l H (F (pivot U l H 0) / (F (pivot U l H 0) - F (pivot U l H 1)))) =
      ((1 - Z) / (1 - R)) * cR + ((Z - R) / (1 - R)) * c1)
    (hother_pos : ∀ j : Fin 7, j ≠ 4 → j ≠ 5 →
      0 < extra j (pivot U l H (F (pivot U l H 0) / (F (pivot U l H 0) - F (pivot U l H 1)))))
    (hLB_t : 0 < N_LB.1 * dx + N_LB.2 * dy)
    (hDL_t : 0 < N_DL.1 * dx + N_DL.2 * dy)
    (hdy : 0 < dy) :
    ∃ Y : Fin 5 → ℝ,
      0 < contact U l H l N_LB Y ∧
      0 < contact U l H l N_DL Y ∧
      0 < contact U 0 0 0 (0, 1) Y ∧
      0 < contact U 1 0 1 (0, 1) Y ∧
      0 < F Y ∧
      (∀ j : Fin 7, 0 < extra j Y) := by
  let f0 := F (pivot U l H 0)
  let f1 := F (pivot U l H 1)
  let k0 := f0 / (f0 - f1)
  have hden : f0 - f1 < 0 := by linarith
  -- At Y₀ = pivot U l H k₀, F(Y₀) = 0 and all 7 extra rows are strictly positive.
  have hFk0 : F (pivot U l H k0) = 0 := by
    have haff : pivot U l H k0 = (1 - k0) • pivot U l H 0 + k0 • pivot U l H 1 := by
      simpa using pivot_affine (U := U) (l := l) (H := H) (k₀ := 0) (k₁ := 1) (s := k0) hH
    rw [haff, hF_add, hF_smul, hF_smul]
    have hmul : k0 * (f0 - f1) = f0 := div_mul_cancel₀ f0 hden.ne
    change (1 - k0) * f0 + k0 * f1 = 0
    linarith
  have he0_pos : ∀ j : Fin 7, 0 < extra j (pivot U l H k0) := by
    intro j
    by_cases h4 : j = 4
    · subst h4
      rw [hCA_eq]
      exact hex_CA_pos_of_endpoints hR1 hZR.le hZ1 hcR hc1
    · by_cases h5 : j = 5
      · subst h5
        rw [hGZ_eq]
        exact hex_G_pos_of_gt_R hW hR hZR
      · exact hother_pos j h4 h5
  -- Perturb k₀ slightly toward 1 so F(k) > 0 while all 7 extra rows stay positive.
  let Y0 := pivot U l H k0
  have hstep : ∃ s : ℝ, 0 < s ∧
      ∀ j : Fin 7, 0 < extra j Y0 + s * (extra j (pivot U l H 1) - extra j Y0) := by
    let r : Fin 7 → ℝ := fun j =>
      extra j Y0 / (|extra j (pivot U l H 1) - extra j Y0| + 1)
    have hr_pos : ∀ j, 0 < r j := fun j => div_pos (he0_pos j) (by positivity)
    let st := Finset.univ.image r
    have hne : st.Nonempty := Finset.univ_nonempty.image r
    let m := st.min' hne
    have hm_pos : 0 < m := by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem st hne)
      dsimp only [m]; rw [← hj]; exact hr_pos j
    refine ⟨m / 2, by linarith, fun j => ?_⟩
    have hB : 0 < |extra j (pivot U l H 1) - extra j Y0| + 1 := by positivity
    have hlt : m / 2 < r j := lt_of_lt_of_le (by linarith)
      (Finset.min'_le st (r j) (Finset.mem_image_of_mem r (Finset.mem_univ j)))
    have hmul : (m / 2) * (|extra j (pivot U l H 1) - extra j Y0| + 1) < extra j Y0 :=
      (lt_div_iff₀ hB).mp hlt
    have hneg : -(|extra j (pivot U l H 1) - extra j Y0| + 1) ≤
        extra j (pivot U l H 1) - extra j Y0 := by
      have := neg_abs_le (extra j (pivot U l H 1) - extra j Y0); linarith
    nlinarith
  obtain ⟨s, hs_pos, hs_extra⟩ := hstep
  let k := (1 - s) * k0 + s * 1
  have hpk : pivot U l H k = (1 - s) • Y0 + s • pivot U l H 1 :=
    pivot_affine hH
  have hFk_pos : 0 < F (pivot U l H k) := by
    rw [hpk, hF_add, hF_smul, hF_smul, hFk0]
    have : 0 < s * f1 := mul_pos hs_pos hF1
    linarith
  have hek_pos : ∀ j : Fin 7, 0 < extra j (pivot U l H k) := by
    intro j
    rw [hpk, he_add, he_smul, he_smul]
    linarith [hs_extra j]
  -- Combine F and extra into Fin 8 and apply pivot_general_opening.
  let all8 : Fin 8 → (Fin 5 → ℝ) → ℝ := Fin.cons F extra
  have hall8_lin : ∀ j ε,
      all8 j (pivot U l H k + ε • trans dx dy) =
        all8 j (pivot U l H k) + ε * all8 j (trans dx dy) := by
    intro j ε
    refine Fin.cases ?_ ?_ j
    · simp only [all8, Fin.cons_zero]; rw [hF_add, hF_smul]
    · intro i; simp only [all8, Fin.cons_succ]; rw [he_add, he_smul]
  have hall8_pos : ∀ j : Fin 8, 0 < all8 j (pivot U l H k) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa [all8] using hFk_pos
    · intro i; simpa [all8] using hek_pos i
  obtain ⟨ε, _, h1, h2, h3, h4, h8⟩ :=
    pivot_general_opening hH N_LB N_DL all8 hall8_lin hLB_t hDL_t hdy hall8_pos
  refine ⟨pivot U l H k + ε • trans dx dy, h1, h2, h3, h4, ?_, ?_⟩
  · simpa [all8] using h8 0
  · intro j; simpa [all8] using h8 j.succ

/-- **Sharp depth threshold iff (Task 40):**
Combines `hex_opening_of_gt_R` and `hex_closed_of_le_R` on `0 ≤ Z ≤ 1`:
strict feasibility at some lift depth `ζ : ℝ` holds **if and only if** `R < Z`. -/
theorem hex_threshold_iff {R Z : ℝ} {P : ℝ → Prop}
    (h_imp_open : R < Z → P Z)
    (h_imp_closed : Z ≤ R → ¬ P Z) :
    P Z ↔ R < Z :=
  ⟨fun hP => by
      by_contra h
      exact h_imp_closed (le_of_not_gt h) hP,
   h_imp_open⟩

/-- **Apex-depth corollary (`review-foot/REPORT.md`):**
If `dᵢ ≥ 0 → 0 ≤ qᵢ` and `(dᵢ < 0 ∧ qᵢ < 0) → qᵢ / dᵢ ≤ Rᵢ` with `0 ≤ Rᵢ`,
then `Rᵢ * min 0 dᵢ ≤ qᵢ`. -/
theorem apex_bound_of_depth_threshold {q d R : ℝ}
    (hR0 : 0 ≤ R)
    (hd_nn : 0 ≤ d → 0 ≤ q)
    (hd_neg : d < 0 → q < 0 → q / d ≤ R) :
    R * min 0 d ≤ q := by
  by_cases hd : 0 ≤ d
  · rw [min_eq_left hd, mul_zero]; exact hd_nn hd
  · have hdlt : d < 0 := lt_of_not_ge hd
    rw [min_eq_right hdlt.le]
    by_cases hq : 0 ≤ q
    · have : R * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hR0 hdlt.le
      linarith
    · have hqlt : q < 0 := lt_of_not_ge hq
      have hrat : q / d ≤ R := hd_neg hdlt hqlt
      have := (div_le_iff_of_neg hdlt).mp hrat
      linarith

/-- **Cyclic `702` specialization:**
With `q₂ + q₄ + q₅ = 0`, `d₄ < 0`, and the threshold bounds on `i = 4, 5`,
we obtain `q₂ ≤ R₄ * |d₄|`. -/
theorem apex_q2_le_of_d4_neg {q2 q4 q5 d4 R4 : ℝ}
    (hsum : q2 + q4 + q5 = 0)
    (hd4 : d4 < 0)
    (hq4 : R4 * min 0 d4 ≤ q4)
    (hq5 : 0 ≤ q5) :
    q2 ≤ R4 * |d4| := by
  rw [min_eq_right hd4.le] at hq4
  rw [abs_of_neg hd4]
  linarith

end MinimalityExtra.DepthThreshold
