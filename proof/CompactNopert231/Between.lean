module

public import CompactNopert231.Models
public import CompactNopert231.Solid
public import Nopert231.Ideal231

@[expose] public section

/-!
# The solids between the lists

The published solids have the four rational seeds `seedVertex`, but the height of the second one can be a little different: in `Ideal231.model` it is the height for which the
quadrilaterals are planar. All these solids are positive combinations of the five lists in `Solid.lean` (`between`).
-/

namespace CompactNopert231

open Compact Noperts Noperts.Pipeline Nopert231 Real
open scoped Matrix

/-! ### The coordinates

All coordinates are combinations of five numbers: 1, the cosine and the sine of 72 degrees, the sine of 144 degrees, and the height `z` of the second seed. A `Row` has the
coefficients. -/

abbrev Row := Fin 5 → ℚ

/-- The five numbers. -/
noncomputable def basis (z : ℝ) : Fin 5 → ℝ := ![1, cos (2 * π / 5), sin (2 * π / 5), sin (4 * π / 5), z]

/-- The value of a combination. -/
noncomputable def val (z : ℝ) (r : Row) : ℝ := ∑ a, (r a : ℝ) * basis z a

/-- The cosine of `72 k` degrees. -/
def cosRow : Fin 5 → Row := ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![-1/2, -1, 0, 0, 0], ![-1/2, -1, 0, 0, 0], ![0, 1, 0, 0, 0]]
/-- The sine of `72 k` degrees. -/
def sinRow : Fin 5 → Row := ![![0, 0, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, -1, 0], ![0, 0, -1, 0, 0]]

/-- The coordinates of vertex `j`. -/
def vertexRow (j : Fin 20) : Fin 3 → Row :=
  let v := Nopert231.seedVertex (fivefoldSeed (s := 4) j)
  let c := cosRow (fivefoldOrbit (s := 4) j)
  let s := sinRow (fivefoldOrbit (s := 4) j)
  ![v 0 • c - v 1 • s, v 0 • s + v 1 • c, if fivefoldSeed (s := 4) j = 1 then ![0, 0, 0, 0, 1] else ![v 2, 0, 0, 0, 0]]

theorem val_cosRow (z : ℝ) (k : Fin 5) : val z (cosRow k) = cos (2 * π * k / 5) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : cos (2 * π * 2 / 5) = -1 / 2 - cos (2 * π / 5) := by
    rw [show 2 * π * 2 / 5 = 2 * (2 * π / 5) by ring, Real.cos_two_mul, Ideal231.cos72_eq]
    linear_combination h5 / 8
  have h3 : cos (2 * π * 3 / 5) = cos (2 * π * 2 / 5) := by rw [← Real.cos_two_pi_sub]; congr 1; ring
  have h4 : cos (2 * π * 4 / 5) = cos (2 * π / 5) := by rw [← Real.cos_two_pi_sub]; congr 1; ring
  fin_cases k <;> simp [val, basis, cosRow, Fin.sum_univ_five, h2, h3, h4] <;> ring

theorem val_sinRow (z : ℝ) (k : Fin 5) : val z (sinRow k) = sin (2 * π * k / 5) := by
  have h2 : sin (2 * π * 2 / 5) = sin (4 * π / 5) := by congr 1; ring
  have h3 : sin (2 * π * 3 / 5) = -sin (4 * π / 5) := by rw [← Real.sin_two_pi_sub]; congr 1; ring
  have h4 : sin (2 * π * 4 / 5) = -sin (2 * π / 5) := by rw [← Real.sin_two_pi_sub]; congr 1; ring
  fin_cases k <;> simp [val, basis, sinRow, Fin.sum_univ_five, h2, h3, h4]

/-- The seeds are the rational ones, except for the height of the second one. -/
def SameSeeds (P : C5Model) : Prop := ∀ (s : Fin 4) (i : Fin 3), ¬ (s = 1 ∧ i = 2) → P.seed s i = Nopert231.seedVertex s i

theorem coords_eq {P : C5Model} (hP : SameSeeds P) (j : Fin 20) (i : Fin 3) : coords P j i = val (P.seed (1 : Fin 4) 2) (vertexRow j i) := by
  have add : ∀ (z : ℝ) (r r' : Row), val z (r + r') = val z r + val z r' := fun z r r' => by simp [val, add_mul, Finset.sum_add_distrib]
  have sub : ∀ (z : ℝ) (r r' : Row), val z (r - r') = val z r - val z r' := fun z r r' => by simp [val, sub_mul, Finset.sum_sub_distrib]
  have smul : ∀ (z : ℝ) (x : ℚ) (r : Row), val z (x • r) = x * val z r := fun z x r => by simp [val, Finset.mul_sum, mul_assoc]
  have e : coords P j = (RzL (2 * π * (fivefoldOrbit (s := 4) j : ℝ) / 5) (P.seed (fivefoldSeed (s := 4) j))).ofLp := congrArg WithLp.ofLp (P.vertex_eq_RzL j)
  rw [e]
  unfold vertexRow
  generalize fivefoldOrbit (s := 4) j = k
  generalize fivefoldSeed (s := 4) j = s
  have h0 := hP s 0 (by simp)
  have h1 := hP s 1 (by simp)
  fin_cases i
  · simp [RzL, Rz_mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, sub, smul, val_cosRow, val_sinRow, h0, h1]
    ring
  · simp [RzL, Rz_mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, add, smul, val_cosRow, val_sinRow, h0, h1]
    ring
  · by_cases hs : s = 1
    · simp [RzL, Rz_mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, hs, val, basis, Fin.sum_univ_five]
    · simp [RzL, Rz_mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, hs, val, basis, Fin.sum_univ_five, hP s 2 (by simp [hs])]

/-! ### The weights -/

/-- The weights of the five lists, multiplied by `factor`. -/
def weights : List (List ℤ) :=
  [[-646266621302518049487262089055247046266009474070439609429877122562771950266751279176194690,
    1760389674642,
    -1760389674642,
    -1760389674642,
    2154851222938457548529951631906858034809073841255647425715436445666245578071566090313400320],
   [-1034731089043,
    2069462178086,
    -2069462178086,
    -1292533242605036098974524178110494092532018948140879218859754245125543900533502867424892824,
    2533179539456444152706956065419599120073793912514135228297795148912802747901218350757314560],
   [-1674230071287,
    3348460142574,
    -1292533242605036098974524178110494092532018948140879218859754245125543900533504146422857312,
    -3348460142574,
    4098770594444452018834615232690997279354382645631370230247355283560604650946677305287639040],
   [543990326186,
    1292533242605036098974524178110494092532018948140879218859754245125543900533499709982062366,
    1087980652372,
    1087980652372,
    -1331771296473866888928832743977637529256901758270315964742224512515607188897452551957381120],
   [646266621302518049487262089055247046266009474070439609429877122562771950266753444147028831,
    -1292533242605036098974524178110494092532018948140879218859754245125543900533506888294057662,
    1292533242605036098974524178110494092532018948140879218859754245125543900533506888294057662,
    1292533242605036098974524178110494092532018948140879218859754245125543900533506888294057662,
    -7455030060358142373535450436059704382288847720272270890542476374400165311938129252361175040]]

/-- The combination of the lists is this multiple of the solid. -/
def factor : ℤ :=
  4746477803130409346416190435534896395128229878805632131666840387840735071498083957725749961499873170737021223484394807315198693872253969699572904308827551556903045693440

/-- The weight of list `k` as a combination of the five numbers. -/
def weightRow (k : Fin 5) : Row := fun a => ((weights.getD k []).getD a 0 : ℤ)

/-- The combination of the lists is the multiple of the solid. -/
theorem combination : ∀ (j : Fin 20) (i : Fin 3) (a : Fin 5), ∑ k : Fin 5, weightRow k a * coord i (pick (solid.lists.getD k []) j) = factor * vertexRow j i a := by
  decide +kernel

/-- The five numbers up to small errors. -/
def approx : Row := ![1, Ideal231.cos72H, Ideal231.sin72H, Ideal231.sin144H, Nopert231.seedVertex 1 2]
/-- Bounds for the errors. -/
def error : Row := ![0, 1 / 10 ^ 38, 1 / 10 ^ 38, 1 / 10 ^ 38, 7 / 10 ^ 16]

theorem weights_pos : ∀ k, 0 < ∑ a, (weightRow k a * approx a - |weightRow k a| * error a) := by
  decide +kernel

theorem basis_close (P : C5Model) (a : Fin 5) : |basis (P.seed (1 : Fin 4) 2) a - approx a| ≤ error a := by
  have hz : |P.seed (1 : Fin 4) 2 - Nopert231.seedVertex 1 2| ≤ 7 / 10 ^ 16 := by
    have h := P.seed_apply_close 0 1 1 rfl 2
    have h' : |rationalVertices 1 2 - Nopert231.seedVertex 1 2| ≤ 1 / 10 ^ 16 := by decide +kernel
    have h' := (Rat.cast_le (K := ℝ)).mpr h'
    push_cast at h'
    simp [RzL, Rz_mat, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] at h
    refine (abs_sub_le _ _ _).trans ((add_le_add h h').trans (by norm_num))
  have hc := Ideal231.cos72_close
  have hs := Ideal231.sin72_close
  have hs' := Ideal231.sin144_close
  fin_cases a <;> simp only [basis, approx, error, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> push_cast
  · simp
  · exact hc.trans (by norm_num [Ideal231.err72Q])
  · exact hs.trans (by norm_num [Ideal231.err72Q])
  · exact hs'.trans (by norm_num [Ideal231.trigErrQ])
  · exact hz

theorem val_weightRow_pos (P : C5Model) (k : Fin 5) : 0 < val (P.seed (1 : Fin 4) 2) (weightRow k) := by
  have h : (0 : ℝ) < ∑ a, ((weightRow k a : ℝ) * approx a - |(weightRow k a : ℝ)| * error a) := by exact_mod_cast weights_pos k
  refine h.trans_le (Finset.sum_le_sum fun a _ => ?_)
  have e := (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (basis_close P a) (abs_nonneg (weightRow k a : ℝ)))
  linarith [neg_abs_le ((weightRow k a : ℝ) * (basis (P.seed (1 : Fin 4) 2) a - approx a)), mul_sub (weightRow k a : ℝ) (basis (P.seed (1 : Fin 4) 2) a) (approx a)]

/-- The vertices are combinations of those in the lists. -/
theorem coords_eq_sum {P : C5Model} (hP : SameSeeds P) (j : Fin 20) :
    coords P j = ∑ k : Fin 5, (val (P.seed (1 : Fin 4) 2) (weightRow k) / factor) • vec (pick (solid.lists.getD k []) j) := by
  have hf : (factor : ℝ) ≠ 0 := by exact_mod_cast (by decide : factor ≠ 0)
  funext i
  have h : ∀ a, ∑ k : Fin 5, (weightRow k a : ℝ) * coord i (pick (solid.lists.getD k []) j) = factor * vertexRow j i a := fun a => by exact_mod_cast combination j i a
  rw [coords_eq hP, Finset.sum_apply, ← mul_right_inj' hf, val, Finset.mul_sum]
  simp only [← mul_assoc, ← h, Pi.smul_apply, vec_apply, smul_eq_mul, val, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by field_simp

/-- **These solids are between the five lists.** -/
theorem between {P : C5Model} (hP : SameSeeds P) : solid.Between (coords P) := by
  have hw : ∀ k : Fin 5, 0 < val (P.seed (1 : Fin 4) 2) (weightRow k) / factor := fun k =>
    div_pos (val_weightRow_pos P k) (by exact_mod_cast (by decide : 0 < factor))
  exact ⟨fun k => val (P.seed (1 : Fin 4) 2) (weightRow k) / factor, fun k => (hw k).le, Finset.sum_pos (fun k _ => hw k) ⟨(0 : Fin 5), Finset.mem_univ _⟩, coords_eq_sum hP⟩

end CompactNopert231

end
