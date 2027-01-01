module

public import MinimalityExtra.PiercingSumOne.Reals
public import MinimalityExtra.SideOfBase
public import MinimalityExtra.TipArcRow
public import MinimalityExtra.ThreeVerticesAtOneHeight
public import MinimalityExtra.TwoViewsWithAFreeNumber
public import MinimalityExtra.RowsAtABaseEdge

/-!
# The numbers of a capped octahedron

A capped octahedron whose piercing numbers have the sum one is described by real numbers, up to similarity. If it is not locally Rupert, then these numbers
satisfy the conditions `Numbers`.

- `Setting`, `exists_setting`: the solid, its normals and its numbers.
- `exists_numbers`: the translation.
- `locally_of_caps`, `locally_of_wrong_sign`: what follows for the solid.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedNumbers

open MinimalityExtra TipPiercing Below AcuteBase EndpointProducts

/-- The numbers `X`. -/
noncomputable def ent (q : Fin 3 → Fin 3 → ℝ) (c R : Fin 3 → ℝ) (i j : Fin 3) : ℝ := q i j / R i - c j

/-- A solid that is not locally Rupert, with its normals. Here `p` are the edges at the tip, and `F` is the altitude of the tip over the base. -/
structure Setting (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c R r D : Fin 3 → ℝ) (p : Fin 3 → ℝ³) (F : ℝ³) (K : ℝ) (g : Fin 3 → ℝ³) (h : ℝ³) : Prop where
  ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m
  coord : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)
  lt_one : ∀ i l, i ≠ l → q i l < 1
  nope : ¬ IsLocallyRupert (univ.image x)
  hp : p = fun l => ![x 0, x 1, x 2] l - x 6
  hR : ∀ i, R i = ∑ j, q i j - 1
  hc : ∀ i, c i = q i i / R i
  sum : ∑ i, c i = 1
  hF : F = ∑ l, c l • p l
  hK : K = ‖F‖ ^ 2
  Fp : ∀ l, ⟪p l, F⟫ = K
  K0 : 0 < K
  obtuse : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0
  ng : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (g l)
  nums : Nums q (fun i l => ⟪g i, p l⟫)
  nh : IsOuterNormal x {3, 4, 5} h
  h_lt : ∀ l, ⟪h, p l⟫ < 1
  h_face : ∀ i, ∑ l, q i l * ⟪h, p l⟫ = 1
  hr : ∀ l, r l = (1 - ⟪h, p l⟫) / ⟪h, F⟫
  hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → K * D i = ⟪p j - p i, p k - p i⟫

theorem exists_setting {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ}
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) {c R : Fin 3 → ℝ}
    (hR : ∀ i, R i = ∑ j, q i j - 1) (hc : ∀ i, c i = q i i / R i) (hs : ∑ i, c i = 1) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ∃ r D p F K g h, Setting x q c R r D p F K g h := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten ten) hq
  obtain ⟨h, nh, h3⟩ := normal_top (ten {3, 4, 5} (by decide)) 3 (by decide) (by decide)
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have ep : ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := fun l => by rw [hp]
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ l, c l • p l := ⟨_, rfl⟩
  obtain ⟨Fp, ob, -, F0⟩ := SimpleShape.sum_one (u := F) ten hq B (fun i => by rw [hc, hR]) hs (by rw [hF, hp]) hN
  have top : ∀ i, ⟪h, ![x 3, x 4, x 5] i - x 6⟫ = 1 := fun i => by
    fin_cases i
    exacts [h3, (same nh (by decide) (by decide)).trans h3, (same nh (by decide) (by decide)).trans h3]
  have low : ∀ l, ⟪h, p l⟫ < 1 := fun l => by
    rw [ep]
    fin_cases l
    exacts [(less nh (by decide) (by decide)).trans_eq h3, (less nh (by decide) (by decide)).trans_eq h3, (less nh (by decide) (by decide)).trans_eq h3]
  have K0 : 0 < ‖F‖ ^ 2 := by positivity
  refine ⟨fun l => (1 - ⟪h, p l⟫) / ⟪h, F⟫, ![⟪p 1 - p 0, p 2 - p 0⟫ / ‖F‖ ^ 2, ⟪p 0 - p 1, p 2 - p 1⟫ / ‖F‖ ^ 2, ⟪p 0 - p 2, p 1 - p 2⟫ / ‖F‖ ^ 2], p, F, ‖F‖ ^ 2, g, h, ?_⟩
  exact
    { ten := ten, coord := hq, lt_one := B, nope := hN, hp := hp, hR := hR, hc := hc, sum := hs, hF := hF, hK := rfl
      Fp := fun l => by rw [ep]; exact Fp l
      K0 := K0
      obtuse := fun i j hij => by rw [ep, ep]; exact ob i j hij
      ng := fun l => by fin_cases l; exacts [H.g0, H.g1, H.g2]
      nums := by rw [hp]; exact H.nums
      nh := nh
      h_lt := low
      h_face := fun i => by
        have := top i
        rw [hq, inner_sum] at this
        simpa only [real_inner_smul_right, ep] using this
      hr := fun _ => rfl
      hD := fun i j k a b d => by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          first
          | exact absurd rfl a | exact absurd rfl b | exact absurd rfl d
          | exact mul_div_cancel₀ _ K0.ne'
          | exact (mul_div_cancel₀ _ K0.ne').trans (real_inner_comm _ _) }

namespace Setting

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c R r D : Fin 3 → ℝ} {p : Fin 3 → ℝ³} {F : ℝ³} {K : ℝ} {g : Fin 3 → ℝ³} {h : ℝ³} {i j k : Fin 3}

theorem R0 (S : Setting x q c R r D p F K g h) (i : Fin 3) : 0 < R i := by rw [S.hR]; exact S.nums.height i

theorem cR (S : Setting x q c R r D p F K g h) (i : Fin 3) : c i * R i = q i i := by rw [S.hc]; exact div_mul_cancel₀ _ (S.R0 i).ne'

theorem c0 (S : Setting x q c R r D p F K g h) (i : Fin 3) : 0 < c i := by rw [S.hc]; exact div_pos (S.nums.pos i i) (S.R0 i)

theorem q_eq (S : Setting x q c R r D p F K g h) (i j : Fin 3) : q i j = R i * (ent q c R i j + c j) := by
  rw [ent, sub_add_cancel, mul_div_cancel₀ _ (S.R0 i).ne']

theorem sub_eq (S : Setting x q c R r D p F K g h) (l m : Fin 3) : ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := by
  rw [S.hp]; exact (sub_sub_sub_cancel_right _ _ _).symm

section Order

variable (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

theorem sum3 (S : Setting x q c R r D p F K g h) : c i + c j + c k = 1 := by
  rw [← RightAngledTipBounds.sum_three c hij hjk hik]; exact S.sum

theorem q3 (S : Setting x q c R r D p F K g h) (m : Fin 3) : q m i + q m j + q m k = R m + 1 := by
  rw [S.hR, RightAngledTipBounds.sum_three _ hij hjk hik]; ring

theorem ent_sum (S : Setting x q c R r D p F K g h) : R i * (ent q c R i j + ent q c R i k) = 1 :=
  entry_sum (S.R0 i) (S.cR i) (S.q3 hij hjk hik i) (S.sum3 hij hjk hik)

theorem ent_gt (S : Setting x q c R r D p F K g h) : c k < ent q c R i j := by
  have a := S.ent_sum hij hjk hik
  have b := S.lt_one i k hik
  rw [S.q_eq i k] at b
  exact lt_of_mul_lt_mul_left (by linarith) (S.R0 i).le

theorem ent_pos (S : Setting x q c R r D p F K g h) : 0 < ent q c R i j := (S.c0 k).trans (S.ent_gt hij hjk hik)

theorem inner_F (S : Setting x q c R r D p F K g h) (m : ℝ³) : ⟪m, F⟫ = c i * ⟪m, p i⟫ + c j * ⟪m, p j⟫ + c k * ⟪m, p k⟫ := by
  rw [S.hF, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik]; simp only [real_inner_smul_right]

theorem h_row (S : Setting x q c R r D p F K g h) : ent q c R i j * (1 - ⟪h, p j⟫) + ent q c R i k * (1 - ⟪h, p k⟫) = ⟪h, F⟫ := by
  have a := S.h_face i
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at a
  exact functional (S.R0 i) (S.cR i) (S.q3 hij hjk hik i) (S.sum3 hij hjk hik) (S.inner_F hij hjk hik h) a

theorem h_pos (S : Setting x q c R r D p F K g h) : 0 < ⟪h, F⟫ := by
  rw [← S.h_row hij hjk hik]
  exact add_pos (mul_pos (S.ent_pos hij hjk hik) (sub_pos.2 (S.h_lt j))) (mul_pos (S.ent_pos hik hjk.symm hij) (sub_pos.2 (S.h_lt k)))

theorem r_eq (S : Setting x q c R r D p F K g h) (l : Fin 3) : r l * ⟪h, F⟫ = 1 - ⟪h, p l⟫ := by
  rw [S.hr]; exact div_mul_cancel₀ _ (S.h_pos hij hjk hik).ne'

theorem r_row (S : Setting x q c R r D p F K g h) : ent q c R i j * r j + ent q c R i k * r k = 1 := by
  have a := S.h_row hij hjk hik
  rw [← S.r_eq hij hjk hik j, ← S.r_eq hij hjk hik k] at a
  exact mul_right_cancel₀ (S.h_pos hij hjk hik).ne' (by linarith)

/-- The product of the normal of the face with only the corner `i` and the altitude. -/
theorem g_row (S : Setting x q c R r D p F K g h) : ent q c R k j * (1 - ⟪g i, p j⟫) = ⟪g i, F⟫ := by
  have a := S.nums.face i k hik
  rw [RightAngledTipBounds.sum_three _ hik.symm hij hjk.symm] at a
  have b := functional (S.R0 k) (S.cR k) (S.q3 hik.symm hij hjk.symm k) (S.sum3 hik.symm hij hjk.symm) (S.inner_F hik.symm hij hjk.symm (g i)) a
  have d : ⟪g i, p i⟫ = 1 := S.nums.diag i
  rw [d] at b
  rw [← b]; unfold ent; ring

theorem g_pos (S : Setting x q c R r D p F K g h) : 0 < ⟪g i, F⟫ := by
  rw [← S.g_row hij hjk hik]
  exact mul_pos (S.ent_pos hjk.symm hij.symm hik.symm) (sub_pos.2 (S.nums.below i j hij))

theorem sign (S : Setting x q c R r D p F K g h) :
    (1 - ⟪g i, p j⟫) * (ent q c R k j + c j + c k * ent q c R k j / ent q c R j k) = 1 ∧
      ⟪g i, p j⟫ = 1 - 1 / (ent q c R k j + c j + c k * ent q c R k j / ent q c R j k) := by
  have e := S.inner_F hij hjk hik (g i)
  have d : ⟪g i, p i⟫ = 1 := S.nums.diag i
  rw [d, mul_one] at e
  exact sign_eq (S.ent_pos hjk.symm hij.symm hik.symm) (S.ent_pos hjk hik.symm hij.symm) (S.c0 j) (S.c0 k) (S.sum3 hij hjk hik) e
    (S.g_row hij hjk hik) (S.g_row hik hjk.symm hij)

theorem corner_i (S : Setting x q c R r D p F K g h) : K * D i = ⟪p j, p k⟫ - ⟪p i, p j⟫ - ⟪p i, p k⟫ + ⟪p i, p i⟫ := by
  rw [S.hD i j k hij hjk hik, LongSide.corner]

theorem gram (S : Setting x q c R r D p F K g h) :
    ⟪p i, p j⟫ = K + c k * (K * D k) - (c i * (1 - c i) * (K * D i) + c j * (1 - c j) * (K * D j) + c k * (1 - c k) * (K * D k)) ∧
    ⟪p i, p i⟫ = K + c j * (K * D i + K * D j) + c k * (K * D i + K * D k) -
      (c i * (1 - c i) * (K * D i) + c j * (1 - c j) * (K * D j) + c k * (1 - c k) * (K * D k)) := by
  have Ei := S.inner_F hij hjk hik (p i)
  have Ej := S.inner_F hij hjk hik (p j)
  have Ek := S.inner_F hij hjk hik (p k)
  rw [S.Fp] at Ei Ej Ek
  have a := S.corner_i hij hjk hik
  have b := S.corner_i hij.symm hik hjk
  have d := S.corner_i hik.symm hij hjk.symm
  have s1 := real_inner_comm (p i) (p j)
  have s2 := real_inner_comm (p i) (p k)
  have s3 := real_inner_comm (p j) (p k)
  rw [s1] at Ej b
  rw [s2, s3] at Ek d
  exact LongSide.gram (Gjj := ⟪p j, p j⟫) (Gkk := ⟪p k, p k⟫) (Gik := ⟪p i, p k⟫) (Gjk := ⟪p j, p k⟫) (S.sum3 hij hjk hik) Ei.symm Ej.symm Ek.symm a (by linarith) (by linarith)

theorem D0 (S : Setting x q c R r D p F K g h) : 0 < D i := by
  have a := (baseIsAcuteForCoordinatesBelowOne x q S.ten S.coord S.lt_one S.nope i j k hij hjk hik).2
  rw [S.sub_eq, S.sub_eq, ← S.hD i j k hij hjk hik] at a
  exact pos_of_mul_pos_right a S.K0.le

/-- The products of two edges at the tip. -/
theorem prod_eq (S : Setting x q c R r D p F K g h) :
    ⟪p j, p k⟫ = -(K * ((1 - c j) * (c j * D j) + (1 - c k) * (c k * D k) - 1 - c i * (c i * D i))) := by
  rw [(S.gram hjk hik.symm hij.symm).1]; ring

theorem pair (S : Setting x q c R r D p F K g h) : 0 ≤ (1 - c j) * (c j * D j) + (1 - c k) * (c k * D k) - 1 - c i * (c i * D i) := by
  have a := S.obtuse j k hjk
  rw [S.prod_eq hij hjk hik] at a
  exact nonneg_of_mul_nonneg_right (by linarith) S.K0

/-- The row for the normals of two faces that are next to each other. -/
theorem tip_arc (S : Setting x q c R r D p F K g h) (n0 : 0 < ⟪g i, p j⟫) : ⟪p k, p j - ⟪g i, p j⟫ • p i⟫ ≤ 0 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t, f, g', H⟩ := exists_solid (nine_of_ten S.ten) S.coord
  have ind : LinearIndependent ℝ p := by
    have e : p = ![x 0 - x 6, x 1 - x 6, x 2 - x 6] := by rw [S.hp]; funext l; fin_cases l <;> rfl
    rw [e]; exact LongSide.independent H
  have N := S.nums
  have faces : HasFacesAroundTheTip q (fun i l => ⟪g i, p l⟫) c := by
    refine ⟨N.pos, S.c0, fun i => by rw [← S.hR]; exact S.cR i, fun i l hil => ?_, N.diag, fun i l hil => ⟨N.below i l hil, ?_⟩, fun i => ?_⟩
    · have a := N.pierce i l hil
      rw [← S.hR, ← S.hR, ← S.cR i] at a
      rw [← S.hR]
      exact lt_of_mul_lt_mul_right (by linarith) (S.R0 i).le
    · rw [← N.face i l hil]; exact sum_congr rfl fun _ _ => mul_comm _ _
    · refine lt_of_eq_of_lt ?_ (N.opposite i); exact sum_congr rfl fun _ _ => mul_comm _ _
  have L := tipArcRowLocally p q _ c (fun l => ⟪h, p l⟫) i j k ind faces
    (fun l => ⟨S.h_lt l, by rw [← S.h_face l]; exact sum_congr rfl fun _ _ => mul_comm _ _⟩) S.lt_one hij hjk hik n0 hlt
  have T := isLocallyRupert_image_add (x 6) _ L
  have ep : ∀ l, x 6 + p l = ![x 0, x 1, x 2] l := fun l => by rw [S.hp]; exact add_sub_cancel _ _
  have ea : ∀ l, x 6 + ∑ m, q l m • p m = ![x 3, x 4, x 5] l := fun l => by
    have := S.coord l
    rw [S.hp, ← this]; exact add_sub_cancel _ _
  have e : (tipAndTwoTriangles p q).image (fun v => x 6 + v) = univ.image x := by
    rw [LongSide.vertices x, tipAndTwoTriangles, image_union, image_image]
    have e1 : (univ.image ((fun v => x 6 + v) ∘ fun l => ∑ m, q l m • p m)) = univ.image ![x 3, x 4, x 5] := by
      refine image_congr fun l _ => ?_
      exact ea l
    have e2 : ({0, p 0, p 1, p 2} : Finset ℝ³).image (fun v => x 6 + v) = insert (x 6) (univ.image ![x 0, x 1, x 2]) := by
      rw [image_insert, image_insert, image_insert, image_singleton, ep, ep, ep, add_zero]
      ext v
      simp [Fin.exists_fin_succ, eq_comm]
    rw [e1, e2, insert_union]
  rw [e] at T
  exact S.nope T

theorem angle (S : Setting x q c R r D p F K g h) :
    ⟪g i, p j⟫ ≤ 0 ∨ ⟪g i, p j⟫ * ((1 - c i) * (c i * D i) + (1 - c k) * (c k * D k) - 1 - c j * (c j * D j))
      ≤ (1 - c j) * (c j * D j) + (1 - c k) * (c k * D k) - 1 - c i * (c i * D i) := by
  rcases le_or_gt ⟪g i, p j⟫ 0 with a | a
  · exact .inl a
  refine .inr ?_
  have b := S.tip_arc hij hjk hik a
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (p j) (p k), real_inner_comm (p i) (p k), S.prod_eq hij hjk hik, S.prod_eq hij.symm hik hjk] at b
  refine le_of_mul_le_mul_left ?_ S.K0
  linarith

theorem edge (S : Setting x q c R r D p F K g h) :
    ent q c R j i < ent q c R i j ∨ r j < r i ∨ c i * ent q c R k j ≤ c j * ent q c R k i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, a2, a3⟩ := hcon
  have E : ∀ m : ℝ³, ⟪m, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ = ⟪m, p j⟫ - ⟪m, p i⟫ := fun m => by rw [S.sub_eq, inner_sub_right]
  refine S.nope (_root_.MinimalityExtra.BaseEdgeRows.base_edge_piercing x q S.ten S.coord S.lt_one i j k hij hjk hik _ rfl c (fun l => by rw [S.hc, S.hR]) (g k) h (S.ng k) S.nh ?_ ?_ ?_)
  · rw [E]
    have b1 := S.g_row hik.symm hij hjk.symm
    have b2 := S.g_row hjk.symm hij.symm hik.symm
    have b3 : 0 < 1 - ⟪g k, p j⟫ := sub_pos.2 (S.nums.below k j hjk.symm)
    have b4 : 0 < 1 - ⟪g k, p i⟫ := sub_pos.2 (S.nums.below k i hik.symm)
    by_contra b
    push Not at b
    have b5 := mul_lt_mul_of_pos_left (show 1 - ⟪g k, p j⟫ < 1 - ⟪g k, p i⟫ by linarith) (S.ent_pos hij hjk hik)
    have b6 := mul_le_mul_of_nonneg_right a1 b4.le
    linarith
  · rw [E]
    have b := mul_le_mul_of_nonneg_right a2 (S.h_pos hij hjk hik).le
    rw [S.r_eq hij hjk hik, S.r_eq hij hjk hik] at b
    linarith
  · have s := S.sum3 hij hjk hik
    rw [S.q_eq k i, S.q_eq k j, show 1 - c i - c k = c j by linarith]
    linarith [mul_lt_mul_of_pos_left a3 (S.R0 k)]

/-- The pentagon view with one free number. -/
theorem view (S : Setting x q c R r D p F K g h) {s : ℝ} (s0 : 0 < s) (s1 : s * ent q c R i j ≤ 1) (s2 : ent q c R j k * D k < s) (s3 : r j - r k < s)
    (s4 : 1 / ent q c R k j - 1 / ent q c R j k < s) : segM (ent q c R i j) (ent q c R i k) (ent q c R j i) (ent q c R j k) (D j) (D k) s ≤ 0 := by
  by_contra hM
  push Not at hM
  have Ri := S.R0 i
  have Rj := S.R0 j
  have K0 := S.K0
  have x0 := S.ent_pos hij hjk hik
  have w0 := S.ent_pos hik hjk.symm hij
  have l0 := S.ent_pos hij.symm hik hjk
  have v0 := S.ent_pos hjk hik.symm hij.symm
  have y0 := S.ent_pos hjk.symm hij.symm hik.symm
  have ea := S.ent_sum hij hjk hik
  have sm := S.sum3 hij hjk hik
  obtain ⟨L, hL⟩ : ∃ L, L = R i / s := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have Ls : L * s = R i := by rw [hL]; exact div_mul_cancel₀ _ s0.ne'
  have Lx : R i * ent q c R i j ≤ L := by
    have := mul_le_mul_of_nonneg_left s1 L0.le
    linear_combination this - ent q c R i j * Ls
  have A : ∀ l, ![x 3, x 4, x 5] l - x 6 = q l i • p i + q l j • p j + q l k • p k := fun l => by
    rw [S.coord l, S.hp, SameFaces.sum_three hij hjk hik]
  have vec : (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + (L - R i * ent q c R i j) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) = L • (s • F + (p j - p k)) := by
    have e1 : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k = (![x 3, x 4, x 5] i - x 6) - p k := by rw [S.hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [e1, A, S.sub_eq, S.hF, SameFaces.sum_three hij hjk hik, smul_add, smul_smul, Ls, ← S.cR i, S.q_eq i j, S.q_eq i k]
    have e2 : R i * (ent q c R i k + c k) - 1 = R i * c k - R i * ent q c R i j := by linear_combination ea
    have e3 : R i * (ent q c R i k + c k) = 1 + R i * c k - R i * ent q c R i j := by linear_combination e2
    rw [e3]; module
  obtain ⟨V, hV⟩ : ∃ V, V = s • F + (p j - p k) := ⟨_, rfl⟩
  rw [← hV] at vec
  have Vm : ∀ m : ℝ³, ⟪m, V⟫ = s * ⟪m, F⟫ + (⟪m, p j⟫ - ⟪m, p k⟫) := fun m => by rw [hV, inner_add_right, real_inner_smul_right, inner_sub_right]
  have Vp : ∀ l, ⟪V, p l⟫ = s * K + (⟪p l, p j⟫ - ⟪p l, p k⟫) := fun l => by rw [real_inner_comm, Vm, S.Fp]
  have z : c i * (⟪p i, p j⟫ - ⟪p i, p k⟫) + c j * (⟪p j, p j⟫ - ⟪p j, p k⟫) + c k * (⟪p k, p j⟫ - ⟪p k, p k⟫) = 0 := by
    have a := S.inner_F hij hjk hik (p j)
    have b := S.inner_F hij hjk hik (p k)
    rw [S.Fp, real_inner_comm (p i) (p j)] at a
    rw [S.Fp, real_inner_comm (p i) (p k)] at b
    rw [real_inner_comm (p j) (p k)] at b ⊢
    linear_combination b - a
  have dk := S.corner_i hik.symm hij hjk.symm
  have dj := S.corner_i hij.symm hik hjk
  rw [real_inner_comm (p i) (p k)] at dk
  rw [real_inner_comm (p i) (p j)] at dj
  obtain ⟨v1, v2⟩ := view_heights (K := K) (s := s) (B := D j) (D := D k) sm z ea (S.ent_sum hij.symm hik hjk) (S.cR i).symm (S.q_eq i j) (S.q_eq i k) (S.q_eq j i) (S.cR j).symm (S.q_eq j k)
    (by linarith) (by linarith [real_inner_comm (p j) (p k)])
  have VA : ∀ l, ⟪V, ![x 3, x 4, x 5] l - x 6⟫ = q l i * (s * K + (⟪p i, p j⟫ - ⟪p i, p k⟫)) + q l j * (s * K + (⟪p j, p j⟫ - ⟪p j, p k⟫)) +
      q l k * (s * K + (⟪p k, p j⟫ - ⟪p k, p k⟫)) := fun l => by
    rw [A, TipPiercing.comb, Vp, Vp, Vp]
  refine S.nope (locallyByPentagonViewWithFreeNumber x q S.ten S.coord i k j hik hjk.symm hij (L - R i * ent q c R i j) (sub_nonneg.2 Lx)
    (by linarith [S.lt_one i k hik]) _ rfl g S.ng h S.nh ?_ ?_ ?_ (.inl ?_) (.inr ?_)) <;> rw [vec]
  · rw [real_inner_smul_right, Vm]
    refine mul_pos L0 ?_
    have G := S.g_pos hij hjk hik
    have e1 : 1 - ⟪g i, p j⟫ = ⟪g i, F⟫ * (1 / ent q c R k j) := by rw [← S.g_row hij hjk hik]; field_simp
    have e2 : 1 - ⟪g i, p k⟫ = ⟪g i, F⟫ * (1 / ent q c R j k) := by rw [← S.g_row hik hjk.symm hij]; field_simp
    linarith [mul_lt_mul_of_pos_left s4 G]
  · rw [real_inner_smul_right, Vm]
    refine mul_pos L0 ?_
    have G := S.h_pos hij hjk hik
    linarith [mul_lt_mul_of_pos_left s3 G, S.r_eq hij hjk hik j, S.r_eq hij hjk hik k]
  · rw [real_inner_smul_left]
    refine mul_pos L0 ?_
    have e : ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i = (![x 3, x 4, x 5] j - x 6) - p i := by rw [S.hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [e, inner_sub_right, VA, Vp, v1]
    exact mul_pos (mul_pos Rj K0) (sub_pos.2 s2)
  · rw [real_inner_smul_left]
    refine mul_neg_of_pos_of_neg L0 ?_
    have e : ![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i = (![x 3, x 4, x 5] j - x 6) - (![x 3, x 4, x 5] i - x 6) := (sub_sub_sub_cancel_right _ _ _).symm
    rw [e, inner_sub_right, VA, VA]
    have P := mul_pos K0 hM
    rw [← v2] at P
    have := pos_of_mul_pos_right P (by positivity)
    linarith
  · have e : ![x 0, x 1, x 2] j - x 6 = p j := by rw [S.hp]
    rw [real_inner_smul_left, e, Vp]
    refine mul_pos L0 ?_
    linarith [mul_pos s0 K0, S.obtuse j k hjk, real_inner_self_nonneg (x := p j)]

theorem r_pos (S : Setting x q c R r D p F K g h) (l : Fin 3) : 0 < r l := by
  rw [S.hr]; exact div_pos (sub_pos.2 (S.h_lt l)) (S.h_pos hij hjk hik)

theorem segment (S : Setting x q c R r D p F K g h) :
    SegNoView (ent q c R i j) (ent q c R i k) (ent q c R j i) (ent q c R j k) (ent q c R k j) (r j) (r k) (D j) (D k) := by
  have rk := S.r_pos hij hjk hik k
  refine segNoView_of (S.ent_pos hij hjk hik) (S.ent_pos hjk.symm hij.symm hik.symm) (S.ent_pos hjk hik.symm hij.symm) rk ?_
    (mul_pos (S.ent_pos hjk hik.symm hij.symm) (S.D0 hik.symm hij hjk.symm)) fun s s0 s1 s2 s3 s4 => S.view hij hjk hik s0 s1 s2 s3 s4
  linarith [S.r_row hij hjk hik, mul_pos (S.ent_pos hik hjk.symm hij) rk]

/-- The view along the altitude of the face with the edges `i` and `k`. -/
theorem altitude (S : Setting x q c R r D p F K g h) :
    c j * ent q c R i j * (D i * D j + D j * D k + D k * D i) ≤ D i + D k ∨ ent q c R j i * (ent q c R i j + c j) * (D i + D k) ≤ c j * D k * ent q c R i j := by
  have s1 := real_inner_comm (p i) (p k)
  have s2 := real_inner_comm (p j) (p k)
  obtain ⟨a1, a2⟩ := S.gram hik hjk.symm hij
  obtain ⟨b1, b2⟩ := S.gram hik.symm hij hjk.symm
  have a3 := (S.gram hij hjk hik).1
  have b3 := (S.gram hjk.symm hij.symm hik.symm).1
  have sm := S.sum3 hik hjk.symm hij
  rcases le_or_gt ((⟪p k, p k⟫ - ⟪p i, p k⟫) * ⟪g k, p i⟫ + (⟪p i, p i⟫ - ⟪p i, p k⟫)) 0 with G | G
  · refine .inr (guard_fails (Dk := D j) S.K0 (S.ent_pos hij hjk hik) (S.ent_pos hij.symm hik hjk) (S.c0 i) (S.c0 j) sm a1 a2 (by linarith) ?_ G)
    exact (S.sign hik.symm hij hjk.symm).1
  · refine .inl ?_
    obtain ⟨t, f, g', H, hg⟩ := (exists_solid_with (nine_of_ten S.ten) S.coord k (S.ng k)).2
    have gk : g' k = g k := by
      have d : ⟪g k, ![x 0, x 1, x 2] k - x 6⟫ = 1 := by have := S.nums.diag k; rw [S.hp] at this; exact this
      rw [hg, d, inv_one, one_smul]
    have A := (altitude_any H S.nh S.nope S.lt_one S.hp hik hjk.symm hij rfl rfl (by rw [gk]; exact G)).2
    exact altitude_cap (S.R0 i) S.K0 sm a1 (by linarith) (by linarith) a2 (by linarith) (S.cR i).symm (S.q3 hik hjk.symm hij i) (S.q_eq i j) A

/-- The view with three vertices at one height. -/
theorem level (S : Setting x q c R r D p F K g h) :
    c j * ent q c R i j * (D i * D j + D j * D k + D k * D i) ≤ D i + D k ∨
      ent q c R i j * (D i * D j + D j * D k + D k * D i) + (D i + D k) * (1 / ent q c R i j) ≤ D k * (1 / ent q c R j i) ∨
      ent q c R i j * (D i * D j + D j * D k + D k * D i) + (D i + D k) * (1 / ent q c R k j) ≤ D i * (1 / ent q c R j k) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, a2, a3⟩ := hcon
  have K0 := S.K0
  have Ri := S.R0 i
  have e : ∀ l m, q l m - c m * R l = R l * ent q c R l m := fun l m => by rw [S.q_eq l m]; ring
  have f : ∀ l m, R l / (q l m - c m * R l) = 1 / ent q c R l m := fun l m => by
    rw [e, div_mul_eq_div_div, div_self (S.R0 l).ne']
  have P : 0 < R i * K ^ 2 := by positivity
  have hdel := ThreeAtOneHeight.delta_perm D hij hjk hik
  refine S.nope (locallyForThreeVerticesAtOneHeightOverTheFoot x q R c (fun l => K * D l) F K (K ^ 2 * (D i * D j + D j * D k + D k * D i)) S.ten S.coord S.hR S.hc S.lt_one S.sum
    (by rw [S.hF, S.hp]) (fun l m => ?_) S.hK (fun i j k a b d => ?_) (by rw [← hdel]; ring) i k j hik hjk.symm hij ?_ ?_ ?_)
  · rw [S.sub_eq, inner_sub_right, real_inner_comm, S.Fp, real_inner_comm, S.Fp, sub_self]
  · rw [S.sub_eq, S.sub_eq]; exact S.hD i j k a b d
  · rw [e]; linarith [mul_lt_mul_of_pos_left a1 P]
  · rw [f, f, e]; linarith [mul_lt_mul_of_pos_left a2 P]
  · rw [f, f, e]; linarith [mul_lt_mul_of_pos_left a3 P]

theorem cap (S : Setting x q c R r D p F K g h) :
    c j * ent q c R i j * (D i * D j + D j * D k + D k * D i) ≤ D i + D k ∨
      ent q c R j i * (ent q c R i j * (D i * D j + D j * D k + D k * D i) + (D i + D k) / ent q c R i j) ≤ D k := by
  have l0 := S.ent_pos hij.symm hik hjk
  rcases S.level hij hjk hik with a | a | a
  · exact .inl a
  · refine .inr ?_
    have b := mul_le_mul_of_nonneg_left a l0.le
    have e : ent q c R j i * (D k * (1 / ent q c R j i)) = D k := by field_simp
    rw [e] at b
    rw [div_eq_mul_one_div]; exact b
  · rcases S.altitude hij hjk hik with b | b
    · exact .inl b
    refine .inl ?_
    by_contra hf
    push Not at hf
    exact second_guard (S.c0 j) (S.ent_pos hij hjk hik) l0 (S.ent_pos hjk hik.symm hij.symm) (S.ent_pos hjk.symm hij.symm hik.symm)
      (S.r_pos hij hjk hik i) (S.r_pos hij hjk hik j) (S.r_pos hij hjk hik k) (S.D0 hij hjk hik) (S.D0 hik.symm hij hjk.symm)
      (S.r_row hij hjk hik) (S.r_row hij.symm hik hjk) (S.r_row hik.symm hij hjk.symm) (S.ent_gt hik hjk.symm hij) (S.ent_gt hik.symm hij hjk.symm) hf b a

end Order

/-- The numbers of the solid satisfy all conditions. -/
theorem numbers (S : Setting x q c R r D p F K g h) : Numbers c r D (ent q c R) where
  sum _ _ _ a b d := S.sum3 a b d
  c_pos := S.c0
  r_pos l := S.r_pos (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) l
  D_pos l := by
    obtain ⟨m, n, a, b, d⟩ := RightAngledComparison.others l
    exact S.D0 a b d
  row _ _ _ a b d := S.r_row a b d
  entry _ _ _ a b d := S.ent_gt a b d
  pair _ _ _ a b d := S.pair a b d
  angle _ _ _ a b d := by rw [← (S.sign a b d).2]; exact S.angle a b d
  segment _ _ _ a b d := S.segment a b d
  edge _ _ _ a b d := S.edge a b d
  cap _ _ _ a b d := S.cap a b d

end Setting

/-! ## The statements for the solid -/

section Solid

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c R : Fin 3 → ℝ}

/-- **The numbers of a capped octahedron that is not locally Rupert.** -/
theorem exists_numbers
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hR : ∀ i, R i = ∑ j, q i j - 1) (hc : ∀ i, c i = q i i / R i) (hs : ∑ i, c i = 1) (hN : ¬ IsLocallyRupert (univ.image x)) :
    ∃ r D : Fin 3 → ℝ, Numbers c r D (fun i j => q i j / R i - c j) ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ‖∑ l, c l • (![x 0, x 1, x 2] l - x 6)‖ ^ 2 * D i = ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫ := by
  obtain ⟨r, D, p, F, K, g, h, S⟩ := exists_setting ten hq B hR hc hs hN
  refine ⟨r, D, S.numbers, fun i j k a b d => ?_⟩
  rw [S.sub_eq, S.sub_eq, ← S.hD i j k a b d, S.hK, S.hF, S.hp]

/-- The sign of the product of a normal and an edge, for the normal of any length. -/
theorem sign_of_normal (S : ∃ r D p F K g h, Setting x q c R r D p F K g h) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {m : ℝ³}
    (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m) (w : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) :
    1 - 1 / (ent q c R k j + c j + c k * ent q c R k j / ent q c R j k) ≤ 0 := by
  obtain ⟨r, D, p, F, K, g, h, S⟩ := S
  obtain ⟨m0, t, f, g', H, hg⟩ := exists_solid_with (nine_of_ten S.ten) S.coord i hm
  have N := H.nums
  have cR : ∀ l, c l * R l = q l l := S.cR
  -- the normal with the product one satisfies the same equations
  have S' : Setting x q c R r D p F K g' h :=
    { S with
      ng := fun l => by fin_cases l; exacts [H.g0, H.g1, H.g2]
      nums := by rw [S.hp]; exact N }
  rw [← (S'.sign hij hjk hik).2, hg, real_inner_smul_left, S.hp]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 m0.le) w

/-- **A wrong sign.** The solid is locally Rupert, if the conditions `Numbers` imply all six caps. -/
theorem locally_of_wrong_sign (caps : ∀ (c r D : Fin 3 → ℝ) (X : Fin 3 → Fin 3 → ℝ), Numbers c r D X → Caps c D X)
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hs : ∑ i, q i i / (∑ j, q i j - 1) = 1) {i j : Fin 3} (hij : i ≠ j) {m : ℝ³}
    (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m) (w : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
  have E := exists_setting ten hq B (fun _ => rfl) (fun _ => rfl) hs hN
  have W := sign_of_normal E hij hjk hik hm w
  obtain ⟨r, D, p, F, K, g, h, S⟩ := E
  exact S.numbers.false_of_caps (caps _ _ _ _ S.numbers) hij hjk hik W

/-- **A wrong sign and six caps.** With `F` the altitude of the tip and `D` the products of the sides at the corners of the base. -/
theorem locally_of_caps
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1)
    (hR : ∀ i, R i = ∑ j, q i j - 1) (hc : ∀ i, c i = q i i / R i) (hs : ∑ i, c i = 1) {F : ℝ³} (hF : F = ∑ l, c l • (![x 0, x 1, x 2] l - x 6)) {D : Fin 3 → ℝ}
    (hD : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → D i = ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫)
    (caps : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c j * (q i j - c j * R i) * (D i * D j + D j * D k + D k * D i) ≤ R i * ‖F‖ ^ 2 * (D i + D k))
    {i j : Fin 3} (hij : i ≠ j) {m : ℝ³}
    (hm : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m) (w : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ≤ 0) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨k, hjk, hik⟩ := RightAngledComparison.third hij
  have E := exists_setting ten hq B hR hc hs hN
  have W := sign_of_normal E hij hjk hik hm w
  obtain ⟨r, D', p, F', K, g, h, S⟩ := E
  have eF : F' = F := by rw [S.hF, hF, S.hp]
  have eD : ∀ l, D l = K * D' l := fun l => by
    obtain ⟨m, n, a, b, d⟩ := RightAngledComparison.others l
    rw [hD l m n a b d, S.hD l m n a b d, S.sub_eq, S.sub_eq]
  refine S.numbers.false_of_caps (fun i j k a b d => ?_) hij hjk hik W
  have P : 0 < R i * K ^ 2 := mul_pos (S.R0 i) (pow_pos S.K0 2)
  have C := caps i j k a b d
  rw [← eF, ← S.hK, eD, eD, eD, show q i j - c j * R i = R i * ent q c R i j by rw [S.q_eq i j]; ring] at C
  refine le_of_mul_le_mul_left ?_ P
  linarith

end Solid

end MinimalityExtra.CappedNumbers
