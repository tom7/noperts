module

public import Compact.Icosahedral

@[expose] public section

/-!
# The reduction for solids with all symmetries of the icosahedron

`icosaFull_reduces`: the domain `Symmetry.icosaFull` is enough for every group that contains the rotations of the icosahedron and `-1`. Such a group has `-g` for each rotation `g`,
for example the mirrors. The views and the inequalities for the rotations are those of `Icosahedral.lean`.

The quaternions for the other inequalities are `(0, 1, 0, 0)`, and nine with the coordinates `0`, `±1`, `±φ` and `±φ²` and the length `2 φ`. The integers in `Symmetry.icosaFull` are
34 and about 21 times these. The rounding changes the left side only a little (`flip_near`), because the vector part of the relative rotation isn't large in the cell.
-/

namespace Compact

open scoped Matrix

local notation "φ" => golden

/-- The left side of the inequality `Wall.flip`. -/
def flipSide (n : Fin 3 → ℝ) (t : ℝ) (u : Fin 3 → ℝ) (m₀ : ℝ) (m : Fin 3 → ℝ) : ℝ := t * (n ⬝ᵥ m) + u ⬝ᵥ (m₀ • n + m ⨯₃ n)

/-- It is the scalar part of a product of three quaternions, up to the sign. -/
theorem flipSide_sq_le (n : Fin 3 → ℝ) (t : ℝ) (u : Fin 3 → ℝ) (m₀ : ℝ) (m : Fin 3 → ℝ) : flipSide n t u m₀ m ^ 2 ≤ (n ⬝ᵥ n) * qsq t u * qsq m₀ m := by
  have h1 := qsq_mul 0 t n u
  have h2 := qsq_mul (0 * t - n ⬝ᵥ u) m₀ ((0 : ℝ) • u + t • n + n ⨯₃ u) m
  have e : (0 * t - n ⬝ᵥ u) * m₀ - ((0 : ℝ) • u + t • n + n ⨯₃ u) ⬝ᵥ m = -flipSide n t u m₀ m := by
    simp [flipSide, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  have e0 : qsq 0 n = n ⬝ᵥ n := by simp [qsq]
  rw [e, h1, e0] at h2
  rw [← h2, qsq, neg_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- **Rounding.** If the inequality holds for the quaternion `m₀ + m` of length `s`, then it holds for one close to it, with a bound that is larger by 1. -/
theorem flip_near {n : Fin 3 → ℝ} {t : ℝ} {u : Fin 3 → ℝ} (hu : qsq t u ≤ 4 * t ^ 2) {m₀ m₁ m₂ m₃ s : ℝ} (hs : 0 ≤ s)
    (h : flipSide n t u m₀ ![m₁, m₂, m₃] ^ 2 ≤ s ^ 2 * t ^ 2 * (n ⬝ᵥ n)) {k₀ : ℤ} {k : Pt} {K : ℕ} (hK : s + 1 ≤ K)
    (h0 : |k₀ - m₀| ≤ 1 / 4) (h1 : |k.1 - m₁| ≤ 1 / 4) (h2 : |k.2.1 - m₂| ≤ 1 / 4) (h3 : |k.2.2 - m₃| ≤ 1 / 4) : (Wall.flip k₀ k K).Holds 1 n t u := by
  have hn : 0 ≤ n ⬝ᵥ n := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set N := √(n ⬝ᵥ n)
  have hN : N ^ 2 = n ⬝ᵥ n := Real.sq_sqrt hn
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have sq : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ^ 2 ≤ 1 / 16 := fun h => (sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2).trans_eq (by norm_num)
  have hd : qsq (k₀ - m₀) ![k.1 - m₁, k.2.1 - m₂, k.2.2 - m₃] ≤ 1 / 4 := by
    simp only [qsq, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
    linarith [sq h0, sq h1, sq h2, sq h3]
  have a : |flipSide n t u m₀ ![m₁, m₂, m₃]| ≤ s * (|t| * N) :=
    abs_le_of_sq_le_sq (h.trans_eq (by rw [mul_pow, mul_pow, sq_abs, hN]; ring)) (by positivity)
  have b : |flipSide n t u (k₀ - m₀) ![k.1 - m₁, k.2.1 - m₂, k.2.2 - m₃]| ≤ |t| * N := by
    refine abs_le_of_sq_le_sq ((flipSide_sq_le _ _ _ _ _).trans ?_) (by positivity)
    rw [mul_pow, sq_abs, hN]
    have := qsq_nonneg (k₀ - m₀) ![k.1 - m₁, k.2.1 - m₂, k.2.2 - m₃]
    calc _ ≤ (n ⬝ᵥ n) * (4 * t ^ 2) * (1 / 4) := by gcongr
      _ = _ := by ring
  have e : t * (n ⬝ᵥ vec k) + u ⬝ᵥ ((k₀ : ℝ) • n + vec k ⨯₃ n) = flipSide n t u m₀ ![m₁, m₂, m₃] + flipSide n t u (k₀ - m₀) ![k.1 - m₁, k.2.1 - m₂, k.2.2 - m₃] := by
    simp [flipSide, vec, dotProduct, Fin.sum_univ_three, crossProduct]; ring
  have c : |t * (n ⬝ᵥ vec k) + u ⬝ᵥ ((k₀ : ℝ) • n + vec k ⨯₃ n)| ≤ K * (|t| * N) := by
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
    calc _ = (s + 1) * (|t| * N) := by ring
      _ ≤ _ := by gcongr
  show _ ≤ ((1 : ℕ) : ℝ) * K ^ 2 * t ^ 2 * (n ⬝ᵥ n)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) c 2).trans_eq ?_
  rw [mul_pow, mul_pow, sq_abs, hN, Nat.cast_one]; ring

/-- The inequalities for the rotations don't depend on the view, and have no square root. -/
theorem icosa_cell_congr {d d' : ℕ} {n n' : Fin 3 → ℝ} {t : ℝ} {u : Fin 3 → ℝ} (h : Cell d Symmetry.icosa.walls n t u) : Cell d' Symmetry.icosa.walls n' t u := fun w hw => by
  have := h w hw
  cases w with
  | turn => exact this
  | flip => simp [Symmetry.icosa] at hw

namespace Icosahedral
variable {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} {t : ℝ} {u : Fin 3 → ℝ} (hG : Icosahedral G)
include hG

/-- The half-turn around the `x`-axis changes two signs. -/
theorem turns_signs {q a b c : ℝ} (h : Turns G q ![a, b, c]) : Turns G q ![a, -b, -c] := by
  have hx := hG.turns_shift (hG.turns_shift hG.half_y)
  refine ((hx.mul hG.toIsFiniteGroup h).mul hG.toIsFiniteGroup (hx.inv hG.toIsFiniteGroup)).of_smul (k := 1) one_ne_zero ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three, crossProduct]
  · funext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, crossProduct]

/-- A rotation of order 3 around the axis `(φ², 1, 0)`. -/
theorem turns_third' : Turns G φ ![φ ^ 2, 1, 0] := by
  refine ((hG.turns_fifth_sq.inv hG.toIsFiniteGroup).mul hG.toIsFiniteGroup hG.half_y).of_smul (k := 1) one_ne_zero ?_ ?_
  · simp [dotProduct, Fin.sum_univ_three]
  · funext i; fin_cases i <;> simp [crossProduct]

theorem turns_neg {q a b c : ℝ} (h : Turns G q ![a, b, c]) : Turns G q ![-a, -b, -c] := by
  simpa using h.inv hG.toIsFiniteGroup

variable (h1 : -1 ∈ G) {n : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ} (h : IsMax G n R) (hn : 0 < n ⬝ᵥ n) (hq : 0 < qsq t u) (hR : qsq t u • R = turnMat t u)
include h1 h hn hq hR

/-- The inequality for `-g`, where `g` is a rotation in the group. -/
theorem flip_exact {m₀ : ℝ} {m : Fin 3 → ℝ} (hm : Turns G m₀ m) : flipSide n t u m₀ m ^ 2 ≤ qsq m₀ m * t ^ 2 * (n ⬝ᵥ n) := by
  have hg := hG.mul _ h1 _ hm.2
  rw [neg_one_mul] at hg
  refine h.flip hn hq hR hg ?_ hm.1.le ?_
  · rw [Matrix.det_neg, hm.det, Fintype.card_fin]; norm_num
  · rw [smul_neg, smul_smul, mul_inv_cancel₀ hm.1.ne', one_smul]

/-- The inequality with integers close to 21 times the coordinates of the quaternion. -/
theorem flip_round (hu : qsq t u ≤ 4 * t ^ 2) {m₀ m₁ m₂ m₃ : ℝ} (hm : Turns G m₀ ![m₁, m₂, m₃]) (hl : m₀ ^ 2 + (m₁ * m₁ + m₂ * m₂ + m₃ * m₃) = 4 * φ ^ 2) {k₀ : ℤ} {k : Pt}
    (e0 : |k₀ - 21 * m₀| ≤ 1 / 4) (e1 : |k.1 - 21 * m₁| ≤ 1 / 4) (e2 : |k.2.1 - 21 * m₂| ≤ 1 / 4) (e3 : |k.2.2 - 21 * m₃| ≤ 1 / 4) :
    (Wall.flip k₀ k 69).Holds 1 n t u := by
  refine flip_near hu (s := 42 * φ) (by linarith [golden_pos]) ?_ (by push_cast; linarith [golden_upper]) e0 e1 e2 e3
  have hm' : Turns G (21 * m₀) ![21 * m₁, 21 * m₂, 21 * m₃] :=
    hm.of_smul (k := 1 / 21) (by norm_num) (by ring) (by funext i; fin_cases i <;> simp)
  refine (hG.flip_exact h1 h hn hq hR hm').trans_eq ?_
  have e : qsq (21 * m₀) ![21 * m₁, 21 * m₂, 21 * m₃] = (42 * φ) ^ 2 := by
    simp only [qsq, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; linear_combination 441 * hl
  rw [e]

theorem cell_full : Cell Symmetry.icosaFull.rad Symmetry.icosaFull.walls n t u := by
  have hc := hG.cell h hq hR
  -- the vector part isn't large
  have hu : qsq t u ≤ 4 * t ^ 2 := by
    have b := fun i => sq_le_sq.mpr (icosa_abs_le hc i)
    simp only [qsq, dotProduct, Fin.sum_univ_three]
    linarith [b 0, b 1, b 2]
  have s := golden_sq
  have l := golden_lower
  have l' := golden_upper
  have f := fun {m₀ m₁ m₂ m₃ : ℝ} (hm : Turns G m₀ ![m₁, m₂, m₃]) hl {k₀ : ℤ} {k : Pt} => hG.flip_round h1 h hn hq hR hu hm hl (k₀ := k₀) (k := k)
  -- the mirrors
  have m1 := hG.half_edge
  have m2 := hG.turns_signs m1
  have m3 := hG.turns_neg (hG.turns_shift (hG.turns_shift m1))
  -- the quaternions have the length `2 φ`
  have e : 1 + φ ^ 2 * φ ^ 2 + φ * φ = 4 * φ ^ 2 := by linear_combination (φ ^ 2 + φ - 1) * s
  refine List.forall_mem_append.mpr ⟨icosa_cell_congr hc, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, f (hG.turns_shift (hG.turns_shift m2)) ?_ ?_ ?_ ?_ ?_, f (hG.turns_neg (hG.turns_shift hG.turns_fifth_sq)) ?_ ?_ ?_ ?_ ?_,
    f (hG.turns_shift hG.turns_fifth_sq) ?_ ?_ ?_ ?_ ?_, f m3 ?_ ?_ ?_ ?_ ?_, f (hG.turns_neg hG.turns_third') ?_ ?_ ?_ ?_ ?_, f hG.turns_third' ?_ ?_ ?_ ?_ ?_,
    f (hG.turns_signs m3) ?_ ?_ ?_ ?_ ?_, f (hG.turns_shift m2) ?_ ?_ ?_ ?_ ?_, f (hG.turns_neg (hG.turns_shift m1)) ?_ ?_ ?_ ?_ ?_⟩
  · have hx : Turns G 0 ![34, 0, 0] := (hG.turns_shift (hG.turns_shift hG.half_y)).of_smul (k := 1 / 34) (by norm_num) (by simp) (by funext i; fin_cases i <;> simp)
    refine (hG.flip_exact h1 h hn hq hR hx |>.trans_eq' ?_).trans_eq ?_
    · simp [flipSide, vec]
    · show _ = ((1 : ℕ) : ℝ) * (34 : ℕ) ^ 2 * t ^ 2 * (n ⬝ᵥ n)
      rw [show qsq 0 ![34, 0, 0] = 34 ^ 2 by norm_num [qsq, dotProduct, Fin.sum_univ_three]]
      push_cast; ring
  all_goals first | linear_combination e | (rw [abs_le]; push_cast; constructor <;> linarith)

end Icosahedral

/-- **The reduction for solids with all symmetries of the icosahedron.** -/
theorem icosaFull_reduces {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hG : Icosahedral G) (h1 : -1 ∈ G) : Symmetry.icosaFull.Reduces G where
  group := hG.toIsFiniteGroup
  low := by decide
  view _ hn := by
    obtain ⟨g, hg, c, p, q, hc, hv, e⟩ := hG.view hn
    exact ⟨g, hg, c, p, q, hc, ⟨hv.low_p, hv.low_q, hv.p_le, hv.q_le, hv.sorted, hv.rows⟩, e⟩
  cell hn h _ _ hq hR := hG.cell_full h1 h hn hq hR
  chart h hc := inChart_zero h (icosa_abs_le (n := 0) (icosa_cell_congr (List.forall_mem_append.mp hc).1)) (by decide)

/-- **A solid with all symmetries of the icosahedron is a nopert**, if its root box is covered. -/
theorem isNopert_of_covered_icosaFull {J : Type*} {V : J → Fin 3 → ℝ} [Fintype J] (h5 : ∀ j, ∃ j', fifthTurn *ᵥ V j = V j') (h3 : ∀ j, ∃ j', thirdTurn *ᵥ V j = V j')
    (h1 : ∀ j, ∃ j', -V j = V j') {j : J} (hs : V j 0 + V j 1 + V j 2 ≠ 0) (hne : V j 0 ≠ V j 1) {T : List Region} (hT : ∀ R ∈ T, RegionOK V R .icosaFull)
    (h : Covered V .icosaFull T 0 Symmetry.icosaFull.root) : IsNopert (verts V) := by
  obtain ⟨hG, hcop⟩ := icosahedral_symmetries h5 h3 hs hne
  have : Nonempty J := ⟨j⟩
  have hneg : -1 ∈ symmetries V := ⟨by simp, fun j => (h1 j).imp fun _ e => by rw [Matrix.neg_mulVec, Matrix.one_mulVec, e]⟩
  exact ⟨hcop, not_isRupert_of_covered (icosaFull_reduces hG hneg) (acts_symmetries V) hT fun c hc => by obtain rfl := Nat.lt_one_iff.mp hc; exact h⟩

end Compact

end
