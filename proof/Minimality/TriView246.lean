module

public import Minimality.Type24ViewCell

@[expose] public section

/-!
# s692: the triangle-246 normal view `T246`

Level 0 is any vector `b` orthogonal to `x 4 - x 2` and `x 6 - x 2` (the Euclidean normal of plane 246, or a dual
view `G⁻¹ n`), with depths `0, 1` above the plane and `3, 5` below.  Level 1 is a free vector `dv246` that orders
`2, 4, 6` in any prescribed way (exists because `x 4 - x 2`, `x 6 - x 2`, `b` are independent; the independence of
`x 4 - x 2`, `x 6 - x 2` comes from facets `012`, `016`, `0345`).  The facet signs at `b` are a sign vector `σ`; the
cell and the rim are computed from `σ` (`lexAny_of_cells`), and `t246OK σ` (decidable) checks that some order of
`2, 4, 6` gives a valid robustly unimodal rim.  Corollary `t246_of_letters`: with `012, 016, 126` facing and
`236, 346` not, 11 of the 16 patterns of facets `025, 0345, 046, 235` close; the 5 others are the residual
`T246Bad` (all have `025` down).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.TriView246

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.T24.ViewCell
  Minimality.LexCell

/-! ## Combinatorial data -/

def L246 : Fin 3 → Lev := ![.free, .free, .free]

/-- `true` = facing (`0 < ⟪N t, b⟫`), `false` = not facing. -/
def sg246 (s : Bool) : SignType := if s then .pos else .neg

def ffOf (σ : Fin 9 → Bool) : List FacFact := (List.finRange 9).map fun t => (t, 0, sg246 (σ t))

/-- The off-plane vertices and the plane vertices of triangle 246. -/
def offs : List (Fin 7) := [0, 1, 3, 5]
def mids : List (Fin 7) := [2, 4, 6]

/-- Level-0 rim facts for the height signs `η` (`η v = true`: `v` above plane 246): each off-plane vertex against
`2, 4, 6`, each low against each high vertex, and the ties `2 = 4 = 6`. -/
def rfH (η : Fin 7 → Bool) : List (List RimAtom) :=
  (offs.flatMap fun v => mids.map fun m => if η v then [(m, v, 0, .neg)] else [(v, m, 0, .neg)]) ++
  (offs.flatMap fun v => (offs.filter fun w => !η v && η w).map fun w => [(v, w, 0, .neg)]) ++
  [[(2, 4, 0, .zero)], [(2, 6, 0, .zero)], [(4, 6, 0, .zero)]]

/-- Rim facts with the level-1 order `p.1 < p.2.1 < p.2.2` of `2, 4, 6`. -/
def rfOf (η : Fin 7 → Bool) (p : Fin 7 × Fin 7 × Fin 7) : List (List RimAtom) :=
  rfH η ++ [[(p.1, p.2.1, 1, .neg)], [(p.2.1, p.2.2, 1, .neg)], [(p.1, p.2.2, 1, .neg)]]

def perms246 : List (Fin 7 × Fin 7 × Fin 7) :=
  [(2, 4, 6), (2, 6, 4), (4, 2, 6), (4, 6, 2), (6, 2, 4), (6, 4, 2)]

/-- **The T246 check**: some order of `2, 4, 6` at level 1 passes the cell and rim check of the facet signs `σ`
and the height signs `η` (in effect: a rim of length >= 4 on which the high and the low vertices each form one arc). -/
def t246OK (η : Fin 7 → Bool) (σ : Fin 9 → Bool) : Bool :=
  perms246.any fun p => cellsOK L246 [[ffOf σ]] (rfOf η p) [] []

/-! ## Vector algebra in coordinates -/

theorem bc246 (a c u v : ℝ³) : ⟪a, u⟫ * ⟪c, v⟫ - ⟪a, v⟫ * ⟪c, u⟫ = ⟪cross a c, cross u v⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem lagrP (u v u' v' b c : ℝ³) :
    (⟪u, u'⟫ * ⟪v, v'⟫ - ⟪u, v'⟫ * ⟪v, u'⟫) * ⟪b, c⟫ - ⟪cross u v, c⟫ * ⟪cross u' v', b⟫ =
      ⟪u, b⟫ * ⟪u', c⟫ * ⟪v, v'⟫ - ⟪u, b⟫ * ⟪v', c⟫ * ⟪v, u'⟫ - ⟪v, b⟫ * ⟪u', c⟫ * ⟪u, v'⟫ +
        ⟪v, b⟫ * ⟪v', c⟫ * ⟪u, u'⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem tri1 (u v b : ℝ³) : ⟪u, cross v b⟫ = ⟪cross u v, b⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem tri2 (u v b : ℝ³) : ⟪v, cross b u⟫ = ⟪cross u v, b⟫ := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem tri3' (u b : ℝ³) : ⟪u, cross b u⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem tri4 (v b : ℝ³) : ⟪v, cross v b⟫ = 0 := by
  simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The free level 1: `⟪u, dv246⟫ = α D²`, `⟪v, dv246⟫ = β D²` with `D = ⟪u × v, b⟫`. -/
noncomputable def dv246 (u v b : ℝ³) (α β : ℝ) : ℝ³ := ⟪cross u v, b⟫ • (α • cross v b + β • cross b u)

theorem dv246_u (u v b : ℝ³) (α β : ℝ) : ⟪u, dv246 u v b α β⟫ = α * ⟪cross u v, b⟫ ^ 2 := by
  simp only [dv246, inner_smul_right, inner_add_right, tri3' u b, tri1 u v b]; ring

theorem dv246_v (u v b : ℝ³) (α β : ℝ) : ⟪v, dv246 u v b α β⟫ = β * ⟪cross u v, b⟫ ^ 2 := by
  simp only [dv246, inner_smul_right, inner_add_right, tri4 v b, tri2 u v b]; ring

variable {x : Fin 7 → ℝ³}

/-- `x 2, x 4, x 6` are not collinear (facets `012`, `016`, `0345` each contain exactly one of them). -/
theorem cross246_ne (F : S0xFac 9 s0x_S24 x) : cross (x 4 - x 2) (x 6 - x 2) ≠ 0 := by
  intro hc
  have k13 := bc246 (F.N 1) (F.N 3) (x 4 - x 2) (x 6 - x 2)
  have k03 := bc246 (F.N 0) (F.N 3) (x 4 - x 2) (x 6 - x 2)
  rw [hc, inner_zero_right] at k13 k03
  simp only [F.inner_sub] at k13 k03
  rw [F.zero 1 6 (by decide)] at k13
  rw [F.zero 3 4 (by decide)] at k13 k03
  rw [F.zero 0 2 (by decide)] at k03
  have hA := F.neg 1 2 (by decide)
  have hB := F.neg 1 4 (by decide)
  have hC := F.neg 3 2 (by decide)
  have hD := F.neg 3 6 (by decide)
  have hE := F.neg 0 4 (by decide)
  have hG := F.neg 0 6 (by decide)
  have hq : 0 < F.f 3 (x 6) - F.f 3 (x 2) := by
    by_contra hq
    push Not at hq
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hE.le hq, mul_pos_of_neg_of_neg hC hG]
  have hp : 0 < F.f 1 (x 4) - F.f 1 (x 2) := by
    by_contra hp
    push Not at hp
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hp hq.le, mul_pos_of_neg_of_neg hA hC]
  nlinarith [mul_lt_mul_of_pos_right (show F.f 1 (x 4) - F.f 1 (x 2) < -F.f 1 (x 2) by linarith) hq,
    mul_lt_mul_of_pos_left (show F.f 3 (x 6) - F.f 3 (x 2) < -F.f 3 (x 2) by linarith) (neg_pos.2 hA)]

/-- `D = ⟪(x 4 - x 2) × (x 6 - x 2), b⟫ ≠ 0` for every nonzero `b` orthogonal to the plane directions. -/
theorem det246_ne (F : S0xFac 9 s0x_S24 x) {b : ℝ³} (hb4 : ⟪x 4 - x 2, b⟫ = 0) (hb6 : ⟪x 6 - x 2, b⟫ = 0)
    (hb : b ≠ 0) : ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ≠ 0 := by
  intro hD
  have hL := lagrP (x 4 - x 2) (x 6 - x 2) (x 4 - x 2) (x 6 - x 2) b b
  have hN := bc246 (x 4 - x 2) (x 6 - x 2) (x 4 - x 2) (x 6 - x 2)
  rw [hb4, hb6, hD, hN] at hL
  have h1 := real_inner_self_pos.2 (cross246_ne F)
  have h2 := real_inner_self_pos.2 hb
  nlinarith [mul_pos h1 h2]

/-! ## Fact lists -/

theorem facFacts246 (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ : Fin 9 → Bool)
    (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) : FacFacts F L246 ![b, d, 0] (ffOf σ) := by
  apply allP_of_forall
  intro p hp
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp
  exact hσ t

theorem rimFacts246 (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (η : Fin 7 → Bool)
    (hη : ∀ v ∈ offs, SgnRel (sg246 (η v)) ⟪x v - x 2, b⟫)
    (z24 : ⟪x 2, b⟫ = ⟪x 4, b⟫) (z26 : ⟪x 2, b⟫ = ⟪x 6, b⟫) (a c e : Fin 7)
    (hac : ⟪x a, d⟫ < ⟪x c, d⟫) (hce : ⟪x c, d⟫ < ⟪x e, d⟫) :
    RimFacts F L246 ![b, d, 0] (rfOf η (a, c, e)) := by
  apply allP_of_forall
  intro cl hcl
  rcases List.mem_append.1 hcl with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
        have hz := hη v hv
        rw [inner_sub_left] at hz
        have hm' : ⟪x m, b⟫ = ⟪x 2, b⟫ := by
          simp only [mids, List.mem_cons, List.not_mem_nil, or_false] at hm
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
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    all_goals simp only [AnyP, CmpRel, L246, Lev.vec, Matrix.cons_val_one, Matrix.cons_val_zero]
    all_goals linarith

/-! ## The view lemma -/

theorem lexAny_t246_of_d (F : S0xFac 9 s0x_S24 x) (b d : ℝ³) (σ : Fin 9 → Bool) (η : Fin 7 → Bool)
    (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) (hη : ∀ v ∈ offs, SgnRel (sg246 (η v)) ⟪x v - x 2, b⟫)
    (z24 : ⟪x 2, b⟫ = ⟪x 4, b⟫) (z26 : ⟪x 2, b⟫ = ⟪x 6, b⟫)
    (a c e : Fin 7) (hac : ⟪x a, d⟫ < ⟪x c, d⟫) (hce : ⟪x c, d⟫ < ⟪x e, d⟫)
    (hcell : cellsOK L246 [[ffOf σ]] (rfOf η (a, c, e)) [] [] = true) : Gen.LexAny F :=
  lexAny_of_cells F L246 ![b, d, 0] [[ffOf σ]] (facFacts246 F b d σ hσ) (rfOf η (a, c, e))
    (rimFacts246 F b d η hη z24 z26 a c e hac hce) [] trivial [] trivial hcell

/-- **T246 view lemma** (general): `b ⟂ x 4 - x 2, x 6 - x 2`, height signs `η` of `0, 1, 3, 5` over plane 246
(all strict), facet signs `σ` at `b` (all strict), and `t246OK η σ` (by `decide`): `LexAny`. -/
theorem lexAny_of_t246 (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (η : Fin 7 → Bool) (hη : ∀ v ∈ offs, SgnRel (sg246 (η v)) ⟪x v - x 2, b⟫)
    (σ : Fin 9 → Bool) (hσ : ∀ t, SgnRel (sg246 (σ t)) ⟪F.N t, b⟫) (hok : t246OK η σ = true) :
    Gen.LexAny F := by
  obtain ⟨p, hp, hcell⟩ := List.any_eq_true.1 hok
  have hb : b ≠ 0 := by
    rintro rfl
    have h0 := hη 0 (by decide)
    cases h : η 0 <;> rw [h] at h0 <;> simp [sg246, SgnRel] at h0
  have hD := det246_ne F hb4 hb6 hb
  have hD2 : 0 < ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hD))
  have key : ∀ α β : ℝ, ⟪x 4, dv246 (x 4 - x 2) (x 6 - x 2) b α β⟫ =
      ⟪x 2, dv246 (x 4 - x 2) (x 6 - x 2) b α β⟫ + α * ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ^ 2 ∧
      ⟪x 6, dv246 (x 4 - x 2) (x 6 - x 2) b α β⟫ =
      ⟪x 2, dv246 (x 4 - x 2) (x 6 - x 2) b α β⟫ + β * ⟪cross (x 4 - x 2) (x 6 - x 2), b⟫ ^ 2 := by
    intro α β
    have e4 := dv246_u (x 4 - x 2) (x 6 - x 2) b α β
    have e6 := dv246_v (x 4 - x 2) (x 6 - x 2) b α β
    rw [inner_sub_left] at e4 e6
    constructor <;> linarith
  rw [inner_sub_left] at hb4 hb6
  have z24 : ⟪x 2, b⟫ = ⟪x 4, b⟫ := by linarith
  have z26 : ⟪x 2, b⟫ = ⟪x 6, b⟫ := by linarith
  simp only [perms246, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e4, e6⟩ := key 1 2
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 2 4 6 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key 2 1
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 2 6 4 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-1) 1
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 4 2 6 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-2) (-1)
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 4 6 2 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key 1 (-1)
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 6 2 4 (by linarith) (by linarith) hcell
  · obtain ⟨e4, e6⟩ := key (-1) (-2)
    exact lexAny_t246_of_d F b _ σ η hσ hη z24 z26 6 4 2 (by linarith) (by linarith) hcell

/-! ## The 16 patterns of REPORT686 -/

/-- Heights of the R0 piece: `0, 1` above plane 246, `3, 5` below. -/
def etaR0 : Fin 7 → Bool := ![true, true, false, false, false, false, false]

def sigOf (s2 s3 s4 s6 : Bool) : Fin 9 → Bool := ![true, true, s2, s3, s4, true, s6, false, false]

/-- The 5 patterns of facets `025, 0345, 046, 235` with no valid T246 rim (`025` down in all; rims `0 2 6` of
length 3 for `0345` up / down with `046, 235` down, and non-cycles otherwise). -/
def T246Bad (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  ⟪F.N 2, b⟫ < 0 ∧
    ((0 < ⟪F.N 3, b⟫ ∧ 0 < ⟪F.N 4, b⟫ ∧ 0 < ⟪F.N 6, b⟫) ∨
     (0 < ⟪F.N 3, b⟫ ∧ ⟪F.N 4, b⟫ < 0 ∧ ⟪F.N 6, b⟫ < 0) ∨
     (⟪F.N 3, b⟫ < 0 ∧ 0 < ⟪F.N 4, b⟫ ∧ 0 < ⟪F.N 6, b⟫) ∨
     (⟪F.N 3, b⟫ < 0 ∧ ⟪F.N 4, b⟫ < 0 ∧ 0 < ⟪F.N 6, b⟫) ∨
     (⟪F.N 3, b⟫ < 0 ∧ ⟪F.N 4, b⟫ < 0 ∧ ⟪F.N 6, b⟫ < 0))

theorem sgn246_of_ne {r : ℝ} (h : r ≠ 0) : ∃ s : Bool, SgnRel (sg246 s) r := by
  rcases h.lt_or_gt with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

/-- **T246 on the REPORT686 patterns**: `012, 016, 126` facing, `236, 346` not, facets `025, 0345, 046, 235` not
edge-on: `LexAny` (11 patterns) or the residual `T246Bad` (5 patterns). -/
theorem t246_of_letters (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ < 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫) (f7 : ⟪F.N 7, b⟫ < 0)
    (f8 : ⟪F.N 8, b⟫ < 0) (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0)
    (g6 : ⟪F.N 6, b⟫ ≠ 0) : Gen.LexAny F ∨ T246Bad F b := by
  obtain ⟨s2, f2⟩ := sgn246_of_ne g2
  obtain ⟨s3, f3⟩ := sgn246_of_ne g3
  obtain ⟨s4, f4⟩ := sgn246_of_ne g4
  obtain ⟨s6, f6⟩ := sgn246_of_ne g6
  have hη : ∀ v ∈ offs, SgnRel (sg246 (etaR0 v)) ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5]
  have key : t246OK etaR0 (sigOf s2 s3 s4 s6) = true → Gen.LexAny F := fun hok =>
    lexAny_of_t246 F b hb4 hb6 etaR0 hη (sigOf s2 s3 s4 s6)
      (by intro t; fin_cases t <;> assumption) hok
  cases s2 <;> cases s3 <;> cases s4 <;> cases s6 <;>
    first
    | exact Or.inl (key (by decide))
    | exact Or.inr (by simp only [sg246, SgnRel, T246Bad] at f2 f3 f4 f6 ⊢; tauto)

end Minimality.TriView246
