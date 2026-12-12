module

public import Minimality.TriView246
public import Minimality.ResidueRT246

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TriView146

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.T24.ViewCell
  Minimality.LexCell Minimality.TriView246 Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell Minimality.Frame
  Minimality.ResidueRT246

/-! ## TriView146: relabelled TriView246 for the plane through `x 1, x 4, x 6` -/

def offs146 : List (Fin 7) := [0, 2, 3, 5]
def mids146 : List (Fin 7) := [1, 4, 6]

/-- Extra level-0 rim atoms from pairs `(u, v)` meaning `z u < z v`. -/
def exAtoms (ex : List (Fin 7 × Fin 7)) : List (List RimAtom) := ex.map fun q => [(q.1, q.2, 0, .neg)]

def rfH146 (η : Fin 7 → Bool) (ex : List (Fin 7 × Fin 7)) : List (List RimAtom) :=
  (offs146.flatMap fun v => mids146.map fun m => if η v then [(m, v, 0, .neg)] else [(v, m, 0, .neg)]) ++
  (offs146.flatMap fun v => (offs146.filter fun w => !η v && η w).map fun w => [(v, w, 0, .neg)]) ++
  [[(1, 4, 0, .zero)], [(1, 6, 0, .zero)], [(4, 6, 0, .zero)]] ++ exAtoms ex

def rfOf146 (η : Fin 7 → Bool) (ex : List (Fin 7 × Fin 7)) (p : Fin 7 × Fin 7 × Fin 7) : List (List RimAtom) :=
  rfH146 η ex ++ [[(p.1, p.2.1, 1, .neg)], [(p.2.1, p.2.2, 1, .neg)], [(p.1, p.2.2, 1, .neg)]]

def perms146 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(1, 4, 6), (1, 6, 4), (4, 1, 6), (4, 6, 1), (6, 1, 4), (6, 4, 1)]

def t146OK (η : Fin 7 → Bool) (ex : List (Fin 7 × Fin 7)) (σ : Fin 9 → Bool) : Bool :=
  perms146.any fun p => cellsOK L246 [[ffOf σ]] (rfOf146 η ex p) [] []

variable {x : Fin 7 → ℝ³}

theorem cross146_ne (F : S0xFac 9 s0x_S24 x) : cross (x 4 - x 1) (x 6 - x 1) ≠ 0 := by
  intro hc
  have k := bc246 (F.N 0) (F.N 1) (x 4 - x 1) (x 6 - x 1)
  rw [hc, inner_zero_right] at k
  simp only [F.inner_sub] at k
  rw [F.zero 0 1 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at k
  nlinarith [mul_pos_of_neg_of_neg (F.neg 0 6 (by decide)) (F.neg 1 4 (by decide))]

theorem det146_ne (F : S0xFac 9 s0x_S24 x) {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (hb : b ≠ 0) : ⟪cross (x 4 - x 1) (x 6 - x 1), b⟫ ≠ 0 := by
  intro hD
  have hL := lagrP (x 4 - x 1) (x 6 - x 1) (x 4 - x 1) (x 6 - x 1) b b
  have hN := bc246 (x 4 - x 1) (x 6 - x 1) (x 4 - x 1) (x 6 - x 1)
  rw [hb4, hb6, hD, hN] at hL
  have h1 := real_inner_self_pos.2 (cross146_ne F)
  have h2 := real_inner_self_pos.2 hb
  nlinarith [mul_pos h1 h2]

theorem facFacts146 (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ : Fin 9 → Bool)
    (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) : FacFacts F L246 ![b, d, 0] (ffOf σ) :=
  facFacts246 F b d σ hσ

theorem rimFacts146 (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (η : Fin 7 → Bool) (ex : List (Fin 7 × Fin 7))
    (hη : ∀ v ∈ offs146, SgnRel (sg246 (η v)) ⟪x v - x 1, b⟫)
    (hex : ∀ q ∈ ex, ⟪x q.1, b⟫ < ⟪x q.2, b⟫)
    (z14 : ⟪x 1, b⟫ = ⟪x 4, b⟫) (z16 : ⟪x 1, b⟫ = ⟪x 6, b⟫) (a c e : Fin 7)
    (hac : ⟪x a, d⟫ < ⟪x c, d⟫) (hce : ⟪x c, d⟫ < ⟪x e, d⟫) :
    RimFacts F L246 ![b, d, 0] (rfOf146 η ex (a, c, e)) := by
  apply allP_of_forall
  intro cl hcl
  rcases List.mem_append.1 hcl with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
          have hz := hη v hv
          rw [inner_sub_left] at hz
          have hm' : ⟪x m, b⟫ = ⟪x 1, b⟫ := by
            simp only [mids146, List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> linarith
          cases hv' : η v <;> rw [hv'] at hz <;>
            simp only [sg246, SgnRel, Bool.false_eq_true, ↓reduceIte, AnyP, CmpRel, L246, Lev.vec,
              Matrix.cons_val_zero] at hz ⊢ <;> linarith
        · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
          obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
          obtain ⟨hw, hvw⟩ := List.mem_filter.1 hw
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvw
          have hzv := hη v hv
          have hzw := hη w hw
          rw [inner_sub_left] at hzv hzw
          rw [hvw.1] at hzv
          rw [hvw.2] at hzw
          simp only [sg246, SgnRel, Bool.false_eq_true, ↓reduceIte, AnyP, CmpRel, L246, Lev.vec,
            Matrix.cons_val_zero] at hzv hzw ⊢
          linarith
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        all_goals simp only [AnyP, CmpRel, L246, Lev.vec, Matrix.cons_val_zero]
        all_goals linarith
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      have := hex q hq
      simp only [AnyP, CmpRel, L246, Lev.vec, Matrix.cons_val_zero]
      exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals simp only [AnyP, CmpRel, L246, Lev.vec, Matrix.cons_val_one, Matrix.cons_val_zero]
    all_goals linarith

theorem lexAny_t146_of_d (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ : Fin 9 → Bool) (η : Fin 7 → Bool)
    (ex : List (Fin 7 × Fin 7))
    (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) (hη : ∀ v ∈ offs146, SgnRel (sg246 (η v)) ⟪x v - x 1, b⟫)
    (hex : ∀ q ∈ ex, ⟪x q.1, b⟫ < ⟪x q.2, b⟫)
    (z14 : ⟪x 1, b⟫ = ⟪x 4, b⟫) (z16 : ⟪x 1, b⟫ = ⟪x 6, b⟫)
    (a c e : Fin 7) (hac : ⟪x a, d⟫ < ⟪x c, d⟫) (hce : ⟪x c, d⟫ < ⟪x e, d⟫)
    (hcell : cellsOK L246 [[ffOf σ]] (rfOf146 η ex (a, c, e)) [] [] = true) : Gen.LexAny F :=
  lexAny_of_cells F L246 ![b, d, 0] [[ffOf σ]] (facFacts146 F b d σ hσ) (rfOf146 η ex (a, c, e))
    (rimFacts146 F b d η ex hη hex z14 z16 a c e hac hce) [] trivial [] trivial hcell

/-- **T146 view lemma** (general): `b ⟂ x 4 - x 1, x 6 - x 1`, heights `η` of `0, 2, 3, 5` over plane 146,
facet signs `σ` at `b`, extra level-0 depth inequalities `ex`, and `t146OK η ex σ` (by `decide`). -/
theorem lexAny_of_t146 (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 1, b⟫ = 0)
    (hb6 : ⟪x 6 - x 1, b⟫ = 0) (η : Fin 7 → Bool) (hη : ∀ v ∈ offs146, SgnRel (sg246 (η v)) ⟪x v - x 1, b⟫)
    (ex : List (Fin 7 × Fin 7)) (hex : ∀ q ∈ ex, ⟪x q.1, b⟫ < ⟪x q.2, b⟫)
    (σ : Fin 9 → Bool) (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) (hok : t146OK η ex σ = true) :
    Gen.LexAny F := by
  obtain ⟨p, hp, hcell⟩ := List.any_eq_true.1 hok
  have hb : b ≠ 0 := by
    rintro rfl
    have h0 := hη 0 (by decide)
    cases h : η 0 <;> rw [h] at h0 <;> simp [sg246, SgnRel] at h0
  have hD := det146_ne F hb4 hb6 hb
  have hD2 : 0 < ⟪cross (x 4 - x 1) (x 6 - x 1), b⟫ ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  have key : ∀ α β : ℝ, ⟪x 4, dv246 (x 4 - x 1) (x 6 - x 1) b α β⟫ =
      ⟪x 1, dv246 (x 4 - x 1) (x 6 - x 1) b α β⟫ + α * ⟪cross (x 4 - x 1) (x 6 - x 1), b⟫ ^ 2 ∧
      ⟪x 6, dv246 (x 4 - x 1) (x 6 - x 1) b α β⟫ =
      ⟪x 1, dv246 (x 4 - x 1) (x 6 - x 1) b α β⟫ + β * ⟪cross (x 4 - x 1) (x 6 - x 1), b⟫ ^ 2 := by
    intro α β
    have e4 := dv246_u (x 4 - x 1) (x 6 - x 1) b α β
    have e6 := dv246_v (x 4 - x 1) (x 6 - x 1) b α β
    rw [inner_sub_left] at e4 e6
    constructor <;> linarith
  rw [inner_sub_left] at hb4 hb6
  have z14 : ⟪x 1, b⟫ = ⟪x 4, b⟫ := by linarith
  have z16 : ⟪x 1, b⟫ = ⟪x 6, b⟫ := by linarith
  simp only [perms146, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e4, e6⟩ := key 1 2
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 1 4 6 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key 2 1
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 1 6 4 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-1) 1
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 4 1 6 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-2) (-1)
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 4 6 1 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key 1 (-1)
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 6 1 4 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-1) (-2)
    exact lexAny_t146_of_d F b _ σ η ex hσ hη hex z14 z16 6 4 1 (by linarith) (by linarith) hcell

/-- Heights over plane 146: `0` up, `2, 3, 5` down. -/
def eta146 : Fin 7 → Bool := ![true, false, false, false, false, false, false]

def sigOf146 (s0 s2 s3 s6 s8 : Bool) : Fin 9 → Bool := ![s0, true, s2, s3, true, false, s6, false, s8]

/-- **T146 on the s715 patterns.** -/
theorem t146_of_letters (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 1, b⟫ = 0)
    (hb6 : ⟪x 6 - x 1, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 1, b⟫) (h2 : ⟪x 2 - x 1, b⟫ < 0)
    (h3 : ⟪x 3 - x 1, b⟫ < 0) (h5 : ⟪x 5 - x 1, b⟫ < 0) (z52 : ⟪x 5, b⟫ < ⟪x 2, b⟫)
    (f1 : 0 < ⟪F.N 1, b⟫) (f4 : 0 < ⟪F.N 4, b⟫) (f5 : ⟪F.N 5, b⟫ < 0) (f7 : ⟪F.N 7, b⟫ < 0)
    (g0 : ⟪F.N 0, b⟫ ≠ 0) (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0)
    (g6 : ⟪F.N 6, b⟫ ≠ 0) (g8 : ⟪F.N 8, b⟫ ≠ 0)
    (hS : (0 < ⟪F.N 2, b⟫ ∧ 0 < ⟪F.N 3, b⟫) ∨
      (⟪F.N 6, b⟫ < 0 ∧ ⟪F.N 8, b⟫ < 0 ∧ (0 ≤ ⟪F.N 2, b⟫ ∨ ⟪F.N 3, b⟫ ≤ 0)) ∨
      (⟪F.N 0, b⟫ < 0 ∧ 0 < ⟪F.N 8, b⟫ ∧ ⟪F.N 6, b⟫ < 0 ∧ ⟪F.N 2, b⟫ < 0 ∧ ⟪F.N 3, b⟫ < 0)) :
    Gen.LexAny F := by
  obtain ⟨s0, f0⟩ := sgn246_of_ne g0
  obtain ⟨s2, f2⟩ := sgn246_of_ne g2
  obtain ⟨s3, f3⟩ := sgn246_of_ne g3
  obtain ⟨s6, f6⟩ := sgn246_of_ne g6
  obtain ⟨s8, f8⟩ := sgn246_of_ne g8
  have hη : ∀ v ∈ offs146, SgnRel (sg246 (eta146 v)) ⟪x v - x 1, b⟫ := by
    intro v hv
    simp only [offs146, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h2, h3, h5]
  have hex : ∀ q ∈ [((5 : Fin 7), (2 : Fin 7))], ⟪x q.1, b⟫ < ⟪x q.2, b⟫ := by
    intro q hq
    simp only [List.mem_singleton] at hq
    rw [hq]; exact z52
  have key : t146OK eta146 [(5, 2)] (sigOf146 s0 s2 s3 s6 s8) = true → Gen.LexAny F := fun hok =>
    lexAny_of_t146 F b hb4 hb6 eta146 hη _ hex (sigOf146 s0 s2 s3 s6 s8)
      (by intro t; fin_cases t <;> assumption) hok
  cases s0 <;> cases s2 <;> cases s3 <;> cases s6 <;> cases s8 <;>
    first
    | exact key (by decide)
    | (exfalso; simp only [sg246, SgnRel, Bool.false_eq_true, ↓reduceIte] at f0 f2 f3 f6 f8
       rcases hS with h | h | h
       · rcases h with ⟨_, _⟩; linarith
       · rcases h with ⟨_, _, h | h⟩ <;> linarith
       · rcases h with ⟨_, _, _, _, _⟩; linarith)

/-! ## L715c: `z5 < z2` over plane 146 -/

theorem h5_lt_h2_core {a B c d e f u0 u2 : ℝ} (hB : 0 < B) (hu0 : 0 < u0)
    (h4 : a * u0 + B * u2 = 0) (hbU : 0 < (a + c - 1) * (e - 1) - B * (d + f)) (hc : c < 1) (he : 1 < e)
    (hf : 0 < f) : d * u0 + e * u2 < u2 := by
  have k : B * (d * u0 + e * u2 - u2) = u0 * (B * d - a * (e - 1)) := by linear_combination (e - 1) * h4
  have hneg : B * d - a * (e - 1) < 0 := by
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 he), mul_pos hB hf]
  have : B * (d * u0 + e * u2 - u2) < 0 := by rw [k]; exact mul_neg_of_pos_of_neg hu0 hneg
  by_contra hh
  push Not at hh
  nlinarith [mul_nonneg hB.le (sub_nonneg.2 hh)]

/-- Frame coordinates of `x 4` along `e0 = x 0 - x 1`, `e2 = x 2 - x 1` are positive. -/
theorem yf4_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 0 ∧ 0 < Yf x 4 1 := by
  obtain ⟨a5p, a5q, a5u⟩ := ApexBlock.n5_facts F
  obtain ⟨a1u, a1q, a1p⟩ := ApexBlock.n1_facts F
  have y5 := inner_frame1 F (F.N 5) 4
  have y1 := inner_frame1 F (F.N 1) 4
  have c5 : ∀ v : ℝ³, ⟪v, F.N 5⟫ = ⟪F.N 5, v⟫ := fun v => real_inner_comm _ _
  have c1 : ∀ v : ℝ³, ⟪v, F.N 1⟫ = ⟪F.N 1, v⟫ := fun v => real_inner_comm _ _
  rw [c5, c5, c5, c5, a5p, a5q] at y5
  rw [c1, c1, c1, c1, a1u, a1q] at y1
  have g5 : ⟪F.N 5, x 4 - x 1⟫ = F.f 5 (x 4) - F.f 5 (x 1) := F.inner_sub 5 4 1
  have g1 : ⟪F.N 1, x 4 - x 1⟫ = F.f 1 (x 4) - F.f 1 (x 1) := F.inner_sub 1 4 1
  have n54 := F.neg 5 4 (by decide)
  have n14 := F.neg 1 4 (by decide)
  rw [F.zero 5 1 (by decide)] at g5
  rw [F.zero 1 1 (by decide)] at g1
  constructor
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h a5u.le]
  · by_contra h
    push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h a1p.le]

/-- **L715c** `z5 < z2` over plane 146 (heights relative to `x 1`). -/
theorem h5_lt_h2 (F : S0xFac 9 s0x_S24 x) {b : ℝ³} (hb4 : ⟪x 4 - x 1, b⟫ = 0)
    (hb6 : ⟪x 6 - x 1, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 1, b⟫)
    (hbU : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2))
    (hc : Yf x 4 2 < 1) (he : 1 < Yf x 5 1) (hf : 0 < Yf x 5 2) :
    ⟪x 5 - x 1, b⟫ < ⟪x 2 - x 1, b⟫ := by
  obtain ⟨-, hB⟩ := yf4_pos F
  have y4 := inner_frame1 F b 4
  have y5 := inner_frame1 F b 5
  rw [hb4, hb6] at y4
  rw [hb6] at y5
  have := h5_lt_h2_core (a := Yf x 4 0) (B := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0) (e := Yf x 5 1)
    (f := Yf x 5 2) (u0 := ⟪x 0 - x 1, b⟫) (u2 := ⟪x 2 - x 1, b⟫) hB h0 (by linarith) hbU hc he hf
  rw [y5]; linarith

/-! ## L715a: `126` faces at T146 when E1 <= 0 at T246 -/

theorem w0_expand (e0 e2 e6 b : ℝ³) :
    ⟪cross e0 e2, e6⟫ * ⟪b, cross e2 e6⟫ =
      ⟪e0, b⟫ * (⟪e2, e2⟫ * ⟪e6, e6⟫ - ⟪e2, e6⟫ ^ 2) +
      ⟪e2, b⟫ * (⟪e2, e6⟫ * ⟪e0, e6⟫ - ⟪e0, e2⟫ * ⟪e6, e6⟫) +
      ⟪e6, b⟫ * (⟪e0, e2⟫ * ⟪e2, e6⟫ - ⟪e2, e2⟫ * ⟪e0, e6⟫) := by
  have h := ApexBlock.cbin3 e2 e6 b e0 e2 e6
  rw [real_inner_comm e0 e2, real_inner_comm e0 e6, real_inner_comm e2 e6, real_inner_comm e0 b,
    real_inner_comm e2 b, real_inner_comm e6 b] at h
  rw [real_inner_comm (cross e2 e6) b]
  linear_combination h

theorem M00_pos (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ^ 2 := by
  have hD := Dapex_ne F
  have hc : cross (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    intro h
    apply hD
    unfold Dapex
    have : ⟪cross (x 0 - x 1) (x 2 - x 1), x 6 - x 1⟫ = ⟪x 0 - x 1, cross (x 2 - x 1) (x 6 - x 1)⟫ := by
      simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [this, h, inner_zero_right]
  have := real_inner_self_pos.2 hc
  have e := bc246 (x 2 - x 1) (x 6 - x 1) (x 2 - x 1) (x 6 - x 1)
  rw [real_inner_comm (x 2 - x 1) (x 6 - x 1)] at e
  nlinarith

theorem t146_core {a B c M00 M02 M06 u0 u2 v0 v2 : ℝ} (ha : 0 < a) (hB : 0 < B) (hc : c < 1)
    (hM0 : 0 < M00) (hM6 : 0 ≤ M06) (hu0 : 0 < u0) (h4 : a * u0 + B * u2 = 0)
    (hv2 : v2 < 0) (h4' : a * v0 + (B + c - 1) * v2 = 0)
    (hE : 0 ≤ v0 * M00 + v2 * M02 + v2 * M06) : 0 < u0 * M00 + u2 * M02 := by
  have k : a * (v0 * M00 + v2 * M02 + v2 * M06) =
      (-v2) * ((B + c - 1) * M00 - a * (M02 + M06)) := by linear_combination M00 * h4'
  have kT : 0 ≤ (B + c - 1) * M00 - a * (M02 + M06) := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg ha.le hE, mul_pos (neg_pos.2 hv2) (neg_pos.2 h)]
  have k2 : B * (u0 * M00 + u2 * M02) = u0 * (B * M00 - a * M02) := by linear_combination M02 * h4
  have : 0 < B * M00 - a * M02 := by
    nlinarith [mul_pos (sub_pos.2 hc) hM0, mul_nonneg ha.le hM6]
  have : 0 < B * (u0 * M00 + u2 * M02) := by rw [k2]; exact mul_pos hu0 this
  exact (mul_pos_iff_of_pos_left hB).1 this

theorem t146_n5_neg (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hc : Yf x 4 2 < 1) {b b' : ℝ³}
    (hb4 : ⟪x 4 - x 1, b⟫ = 0) (hb6 : ⟪x 6 - x 1, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 1, b⟫)
    (hb'4 : ⟪x 4 - x 2, b'⟫ = 0) (hb'6 : ⟪x 6 - x 2, b'⟫ = 0) (h1 : 0 < ⟪x 1 - x 2, b'⟫)
    (hE : ⟪F.N 5, b'⟫ ≤ 0) : ⟪F.N 5, b⟫ < 0 := by
  obtain ⟨h02, h06, h26⟩ := hO
  obtain ⟨ha, hB⟩ := yf4_pos F
  have hD2 := Dapex_sq_pos F
  have n50 := F.neg 5 0 (by decide)
  have k5 := frame_facing F b 5
  have k5' := frame_facing F b' 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at k5 k5'
  have y4 := inner_frame1 F b 4
  have y4' := inner_frame1 F b' 4
  rw [hb4, hb6] at y4
  have e0 := w0_expand (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) b
  have e0' := w0_expand (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) b'
  have M0 := M00_pos F
  have s22 := real_inner_self_nonneg (x := x 2 - x 1)
  rw [inner_sub_left] at hb'4 hb'6 h1
  have hv2 : ⟪x 2 - x 1, b'⟫ < 0 := by rw [inner_sub_left]; linarith
  have hv6 : ⟪x 6 - x 1, b'⟫ = ⟪x 2 - x 1, b'⟫ := by simp only [inner_sub_left]; linarith
  have h4' : Yf x 4 0 * ⟪x 0 - x 1, b'⟫ + (Yf x 4 1 + Yf x 4 2 - 1) * ⟪x 2 - x 1, b'⟫ = 0 := by
    rw [hv6] at y4'
    simp only [inner_sub_left] at y4' hv6 ⊢
    linarith
  have hw' : 0 ≤ wv0 x b' := by
    by_contra hh
    push Not at hh
    nlinarith [mul_pos_of_neg_of_neg hh n50, mul_nonneg hD2.le (neg_nonneg.2 hE)]
  have key := t146_core (a := Yf x 4 0) (B := Yf x 4 1) (c := Yf x 4 2)
    (M00 := ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ ^ 2)
    (M02 := ⟪x 2 - x 1, x 6 - x 1⟫ * ⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫)
    (M06 := ⟪x 0 - x 1, x 2 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 0 - x 1, x 6 - x 1⟫)
    (u0 := ⟪x 0 - x 1, b⟫) (u2 := ⟪x 2 - x 1, b⟫) (v0 := ⟪x 0 - x 1, b'⟫) (v2 := ⟪x 2 - x 1, b'⟫)
    ha hB hc M0 (by nlinarith [mul_nonneg_of_nonpos_of_nonpos h02 h26, mul_nonneg s22 (neg_nonneg.2 h06)])
    h0 (by linarith) hv2 h4' (by
      unfold wv0 Dapex at hw'
      rw [e0', hv6] at hw'; linarith)
  have hw : 0 < wv0 x b := by
    unfold wv0 Dapex; rw [e0, hb6]; linarith
  by_contra hh
  push Not at hh
  nlinarith [mul_neg_of_pos_of_neg hw (show (F.f 5 (x 0) - 0) < 0 by linarith), mul_nonneg hD2.le hh]

end Minimality.TriView146
