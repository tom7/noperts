module
public import Minimality.G10Core5
public import Minimality.TriView246
public import Minimality.G10T246


@[expose] public section

/-!
# t246p: the T246 view at the plane-256 normal (mirror of the t246.m closer)
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.T246M

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.TriView246 Minimality.G10T246
  Minimality.T24.ViewGen Minimality.T24.Sym

variable {x : Fin 7 → ℝ³}

/-- Height pattern: `0, 1` above, `3` below, `5` above iff `e5` (`2, 4, 6` on the plane). -/
def etaOf (e5 : Bool) : Fin 7 → Bool := ![true, true, false, false, false, e5, false]
/-- Facets `0, 1, 5` facing, `7, 8` not; `2, 3, 4, 6` free. -/
def sgOf (s2 s3 s4 s6 : Bool) : Fin 9 → Bool := ![true, true, s2, s3, s4, true, s6, false, false]

theorem t246ok_A : t246OK (etaOf false) (sgOf true false false true) = true := by decide
theorem t246ok_B : t246OK (etaOf false) (sgOf true true false true) = true := by decide
theorem t246ok_C : t246OK (etaOf true) (sgOf true true false true) = true := by decide
theorem t246ok_D : t246OK (etaOf false) (sgOf true true false false) = true := by decide
theorem t246ok_E : t246OK (etaOf false) (sgOf true false false false) = true := by decide
theorem t246ok_F : t246OK (etaOf true) (sgOf true false false true) = true := by decide
theorem t246ok_G : t246OK (etaOf false) (sgOf false false true false) = true := by decide

/-- The sign patterns `(N2, N3, N4, N6, x5 - x2)` (`+` = positive) NOT closed by `t246OK`: exactly 11 of 32. -/
def badSigns (s2 s3 s4 s6 e5 : Bool) : Bool :=
  [[false,false,false,false,false],[false,false,false,false,true],[false,false,false,true,false],
   [false,false,false,true,true],[false,false,true,true,false],[false,false,true,true,true],
   [false,true,false,false,false],[false,true,false,false,true],[false,true,true,true,false],
   [false,true,true,true,true],[true,true,false,false,true]].contains [s2,s3,s4,s6,e5]

theorem fail_iff (s2 s3 s4 s6 e5 : Bool) :
    t246OK (etaOf e5) (sgOf s2 s3 s4 s6) = false ↔ badSigns s2 s3 s4 s6 e5 = true := by
  cases s2 <;> cases s3 <;> cases s4 <;> cases s6 <;> cases e5 <;> decide

/-- The strict sign patterns of `(N2, N3, N4, N6, x5 - x2)` that `t246OK` does NOT close (the 11 of `badSigns`). -/
def T246mBad (F : S0xFac 9 s0x_S24 x) (b : ℝ³) : Prop :=
  ∃ s2 s3 s4 s6 e5 : Bool, badSigns s2 s3 s4 s6 e5 = true ∧ SgnRel (sg246 s2) ⟪F.N 2, b⟫ ∧
    SgnRel (sg246 s3) ⟪F.N 3, b⟫ ∧ SgnRel (sg246 s4) ⟪F.N 4, b⟫ ∧ SgnRel (sg246 s6) ⟪F.N 6, b⟫ ∧
    SgnRel (sg246 e5) ⟪x 5 - x 2, b⟫

theorem t246m_signs (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb4 : ⟪x 4 - x 2, b⟫ = 0)
    (hb6 : ⟪x 6 - x 2, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 2, b⟫) (h1 : 0 < ⟪x 1 - x 2, b⟫)
    (h3 : ⟪x 3 - x 2, b⟫ < 0) (h5 : ⟪x 5 - x 2, b⟫ ≠ 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫)
    (f7 : ⟪F.N 7, b⟫ < 0) (f8 : ⟪F.N 8, b⟫ < 0)
    (g2 : ⟪F.N 2, b⟫ ≠ 0) (g3 : ⟪F.N 3, b⟫ ≠ 0) (g4 : ⟪F.N 4, b⟫ ≠ 0) (g6 : ⟪F.N 6, b⟫ ≠ 0) :
    Gen.LexAny F ∨ T246mBad F b := by
  obtain ⟨s2, f2⟩ := sgn246_of_ne g2
  obtain ⟨s3, f3⟩ := sgn246_of_ne g3
  obtain ⟨s4, f4⟩ := sgn246_of_ne g4
  obtain ⟨s6, f6⟩ := sgn246_of_ne g6
  obtain ⟨e5, h5e⟩ := sgn246_of_ne h5
  have hη : ∀ v ∈ offs, SgnRel (sg246 (etaOf e5 v)) ⟪x v - x 2, b⟫ := by
    intro v hv
    simp only [offs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    exacts [h0, h1, h3, h5e]
  by_cases hok : t246OK (etaOf e5) (sgOf s2 s3 s4 s6) = true
  · exact Or.inl (lexAny_of_t246 F b hb4 hb6 (etaOf e5) hη (sgOf s2 s3 s4 s6)
      (by intro t; fin_cases t <;> assumption) hok)
  · exact Or.inr ⟨s2, s3, s4, s6, e5, (fail_iff _ _ _ _ _).1 (by simpa using hok), f2, f3, f4, f6, h5e⟩

/-- **t246.m lex view** at the mirror frame `(x ∘ pi24, sym24 F)`, hypotheses in the labels of `F`/`x`. -/
theorem t246m_lexAny (F : S0xFac 9 s0x_S24 x) (b : ℝ³) (hb5 : ⟪x 5 - x 6, b⟫ = 0)
    (hb2 : ⟪x 2 - x 6, b⟫ = 0) (h0 : 0 < ⟪x 0 - x 6, b⟫) (h1 : 0 < ⟪x 1 - x 6, b⟫)
    (h3 : ⟪x 3 - x 6, b⟫ < 0) (t4 : ⟪x 4 - x 6, b⟫ ≠ 0)
    (f0 : 0 < ⟪F.N 0, b⟫) (f1 : 0 < ⟪F.N 1, b⟫) (f5 : 0 < ⟪F.N 5, b⟫)
    (f6 : ⟪F.N 6, b⟫ < 0) (f7 : ⟪F.N 7, b⟫ < 0)
    (n2 : ⟪F.N 2, b⟫ ≠ 0) (n3 : ⟪F.N 3, b⟫ ≠ 0) (n4 : ⟪F.N 4, b⟫ ≠ 0) (n8 : ⟪F.N 8, b⟫ ≠ 0) :
    Gen.LexAny (sym24 F) ∨ T246mBad (sym24 F) b := by
  have := t246m_signs (x := x ∘ pi24) (sym24 F) b hb5 hb2 h0 h1 h3 t4 f1 f0 f5 f7 f6 n4 n3 n2 n8
  simpa using this


/-! ## A610: the real-algebra core of the facet signs at the dual normal `b = G⁻¹(e+f-1, -d, -d)`
(`B0 = -b_0`, `B1 = -b_1`, `B2 = -b_2`; `G = [[g,-i,-j],[-i,X,-k],[-j,-k,Y]]`). -/

theorem b1b2_pos {i j k X Y d B0 B1 B2 : ℝ}
    (hR1 : -i * B0 + X * B1 - k * B2 = d)
    (hR2 : -j * B0 - k * B1 + Y * B2 = d)
    (hd : 0 < d) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hdet : 0 < X * Y - k ^ 2)
    (hYk : 0 < Y + k) (hXk : 0 < X + k) (hB0 : 0 < B0) : 0 < B1 ∧ 0 < B2 := by
  have hX : 0 < X := by nlinarith [sq_nonneg k]
  have hY : 0 < Y := by nlinarith [sq_nonneg k]
  have e1 : (X * Y - k ^ 2) * B1 = (Y + k) * d + (i * Y + j * k) * B0 := by
    linear_combination Y * hR1 + k * hR2
  have e2 : (X * Y - k ^ 2) * B2 = (X + k) * d + (i * k + j * X) * B0 := by
    linear_combination k * hR1 + X * hR2
  have p1 : 0 < (X * Y - k ^ 2) * B1 := by
    rw [e1]; have := mul_pos hYk hd; have : 0 ≤ (i * Y + j * k) * B0 := by positivity
    linarith
  have p2 : 0 < (X * Y - k ^ 2) * B2 := by
    rw [e2]; have := mul_pos hXk hd; have : 0 ≤ (i * k + j * X) * B0 := by positivity
    linarith
  exact ⟨pos_of_mul_pos_right p1 hdet.le, pos_of_mul_pos_right p2 hdet.le⟩

/-- The `N7` identity (general `G`). -/
theorem n7_id {g i j k X d e f B0 B1 B2 o3 : ℝ}
    (hR0 : g * B0 - i * B1 - j * B2 = -(e + f - 1)) (hR1 : -i * B0 + X * B1 - k * B2 = d) :
    (X + i) * (B1 + B2 - o3 * B0) =
      (d + e + f - 1) + ((g + i) - o3 * (X + i)) * B0 + (X + i + k - j) * B2 := by
  linear_combination hR1 - hR0

/-- `<N7, b> < 0` (i.e. `B1 + B2 - o3 B0 > 0`) whenever `j <= X + i + k`. -/
theorem n7_neg {g i j k X d e f B0 B1 B2 o3 : ℝ}
    (hR0 : g * B0 - i * B1 - j * B2 = -(e + f - 1)) (hR1 : -i * B0 + X * B1 - k * B2 = d)
    (hXi : 0 < X + i) (hpos : 0 < d + e + f - 1) (hbox : o3 * (X + i) < g + i) (hB0 : 0 < B0)
    (hB2 : 0 < B2) (hj : j ≤ X + i + k) : 0 < B1 + B2 - o3 * B0 := by
  have := n7_id (o3 := o3) hR0 hR1
  have h1 : 0 < ((g + i) - o3 * (X + i)) * B0 := mul_pos (by linarith) hB0
  have h2 : 0 ≤ (X + i + k - j) * B2 := mul_nonneg (by linarith) hB2.le
  have : 0 < (X + i) * (B1 + B2 - o3 * B0) := by linarith
  exact pos_of_mul_pos_right this hXi.le

/-- The `N6` identity (`r = p o3 + 1 - q`). -/
theorem n6_id {p q r d e f o3 B0 B1 B2 : ℝ} (hr : r = p * o3 + (1 - q)) :
    (f * (q - 1) - r * (e - 1)) * B0 + (r * d - p * f) * B1 + (p * (e - 1) - d * (q - 1)) * B2 =
      (r * d - p * (e + f - 1)) * B1 + p * (e - 1) * (B1 + B2 - o3 * B0) +
        (1 - q) * (d * B2 - (e + f - 1) * B0) := by
  subst hr; ring

end Minimality.T246M
