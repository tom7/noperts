module

public import Minimality.CaseC09Tests
public import Minimality.HEndFinal
public import Minimality.Octahedron

@[expose] public section

/-!
# Type 09, acute case (c): the three crossing tests (`FEWER-FACES-PROOFS.md` §27, continued (2))

The bridge from frame coordinates to `isRupert_of_tilted_unimodal'`: a rim cycle of the seven
points, tilt tests in frame coordinates (`ST`), and an open depth condition
(`CaseC18.Frame7.rupert_rim`, `rupert_rim4`, `rupert_rim5`, `rupert_rim5p`, at the end).  Then, at the frame's own metric `diag(A, g)`:

* `Frame09.t32M` (27.32^M, `c+ > b-`): the rim `(m2+, xb, xa, m1+)`; needs `A12 < A22`.
* `Frame09.t31` (27.31 for type 09): the folded-plane rims `(v, m1-, xa, m2+)` (`t- < s-`,
  `a+ < c+`), `(v, m2-, xb, m2+)` (`s- < t-`, `a+ < c+`) and `(v, m2-, xb, m2+, m1+)`
  (`s- < t-`, `a+ > c+`); needs `A12 ≤ A11` and `A12 < A22`.
* `Frame09.amM` (27.29, row `A^M`): the tests `T1` (at `m2+ xb`) and `T2` (at `m2+ xa`), chosen by
  the sign of `⟨u₁, u₂⟩_G`; no acuteness needed.
* `Frame09.tests09 (hA : A12 < A22) : Tests09 F` and `rupert_or_27_48'`.

At a right angle `A12 = A22` (at `xb`) the rims of 27.32^M and of case I-B of 27.31 are *not*
unimodal for some `g` (the tie `φ(xa) = φ(xb)` is broken by the tilt in the wrong direction).
-/

namespace Minimality.CaseC09

open Finset Filter
open scoped RealInnerProductSpace Topology
namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

noncomputable def a11 (_F : Frame09 x) : ℝ := ⟪x 3 - x 0, x 3 - x 0⟫
noncomputable def a12 (_F : Frame09 x) : ℝ := ⟪x 3 - x 0, x 5 - x 0⟫
noncomputable def a22 (_F : Frame09 x) : ℝ := ⟪x 5 - x 0, x 5 - x 0⟫
noncomputable def gg : ℝ := ⟪F.e, F.e⟫

/-- The depth form of the frame. -/
noncomputable def GG (a b : C3) : ℝ := Gf F.a11 F.a12 F.a22 F.gg a b

/-- The depth form of the `Frame7` is that of the type-09 frame. -/
@[simp] lemma toFrame7_GG (a b : C3) : F.toFrame7.GG a b = F.GG a b := rfl

end Frame09

/-! ### The 4-cycle depth condition -/

/-- The open depth condition of a four-corner rim: the diagonal ranges overlap (the form of
`Overlap4`, without the distinctness, which injectivity supplies). -/
def Q4 (z : ZMod 4 → ℝ) : Prop :=
  (z 0 < z 1 ∨ z 0 < z 3 ∨ z 2 < z 1 ∨ z 2 < z 3) ∧
    (z 1 < z 0 ∨ z 3 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2)

private theorem Q4_open : IsOpen {z : ZMod 4 → ℝ | Q4 z} := by
  have hlt : ∀ i j : ZMod 4, IsOpen {z : ZMod 4 → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  simp only [Q4, Set.ofPred_and, Set.ofPred_or]
  exact (((hlt 0 1).union ((hlt 0 3).union ((hlt 2 1).union (hlt 2 3)))).inter
    (((hlt 1 0).union ((hlt 3 0).union ((hlt 1 2).union (hlt 3 2))))))

private theorem Q4_smul {z : ZMod 4 → ℝ} {a : ℝ} (ha : 0 < a) (h : Q4 z) : Q4 fun i => a * z i := by
  have key : ∀ {p q : ℝ}, p < q → a * p < a * q := fun h => mul_lt_mul_of_pos_left h ha
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    exacts [Or.inl (key h), Or.inr (Or.inl (key h)), Or.inr (Or.inr (Or.inl (key h))),
      Or.inr (Or.inr (Or.inr (key h)))]
  · rcases h2 with h | h | h | h
    exacts [Or.inl (key h), Or.inr (Or.inl (key h)), Or.inr (Or.inr (Or.inl (key h))),
      Or.inr (Or.inr (Or.inr (key h)))]

private theorem Q4_shift {z : ZMod 4 → ℝ} (a : ℝ) (h : Q4 z) : Q4 fun i => z i + a := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h | h | h
    exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)),
      Or.inr (Or.inr (Or.inl (by linarith))), Or.inr (Or.inr (Or.inr (by linarith)))]
  · rcases h2 with h | h | h | h
    exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)),
      Or.inr (Or.inr (Or.inl (by linarith))), Or.inr (Or.inr (Or.inr (by linarith)))]

private theorem Q4_unimodal {z : ZMod 4 → ℝ} (hinj : Function.Injective z) (h : Q4 z) :
    IsCyclicUnimodal z := by
  obtain ⟨h1, h2⟩ := h
  refine isCyclicUnimodal_four hinj ⟨h1, h2, ?_, ?_⟩
  · intro e; have := hinj e; revert this; decide
  · intro e; have := hinj e; revert this; decide

/-! ### 27.31, case II: `t- < s-`, `a+ < c+` (apex `xa`): the rim `(v, m1-, xa, m2+)` -/

section T31
variable {tp hp tm hm sp kp sm km : ℝ}

end T31

/-! ### 27.31, case I-A: `s- < t-`, `a+ < c+` (apex `xb`): the rim `(v, m2-, xb, m2+)` -/

section T31A
variable {tp hp tm hm sp kp sm km : ℝ}

end T31A

/-! ### 27.31, case I-B: `s- < t-`, `a+ > c+` (apex `xb`): the rim `(v, m2-, xb, m2+, m1+)` -/

section T31B
variable {tp hp tm hm sp kp sm km : ℝ}

end T31B

/-! ### Corollary 27.29, row `A^M`: the pair at `m2+` -/

section AM
variable {tp hp tm hm sp kp sm km : ℝ}

end AM

/-! ### Eventual depth comparisons -/

/-- A depth comparison at the view, broken by the tilt: eventually `a + s a' < b + s b'`. -/
theorem ev_lt {a b a' b' : ℝ} (h : a < b ∨ (a = b ∧ a' < b')) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), a + s * a' < b + s * b' := by
  have := eventually_pos_affine (A := b - a) (B := b' - a') (by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩)
  filter_upwards [this] with s hs
  linarith

/-- `Q4` holds eventually at the tilted depths if its two disjunctions hold lexicographically. -/
theorem Q4_eventually {z w : ZMod 4 → ℝ}
    (hA : (z 0 < z 1 ∨ (z 0 = z 1 ∧ w 0 < w 1)) ∨ (z 0 < z 3 ∨ (z 0 = z 3 ∧ w 0 < w 3)) ∨
      (z 2 < z 1 ∨ (z 2 = z 1 ∧ w 2 < w 1)) ∨ (z 2 < z 3 ∨ (z 2 = z 3 ∧ w 2 < w 3)))
    (hB : (z 1 < z 0 ∨ (z 1 = z 0 ∧ w 1 < w 0)) ∨ (z 3 < z 0 ∨ (z 3 = z 0 ∧ w 3 < w 0)) ∨
      (z 1 < z 2 ∨ (z 1 = z 2 ∧ w 1 < w 2)) ∨ (z 3 < z 2 ∨ (z 3 = z 2 ∧ w 3 < w 2))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Q4 fun i => z i + s * w i := by
  have eA : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z 0 + s * w 0 < z 1 + s * w 1 ∨
      z 0 + s * w 0 < z 3 + s * w 3 ∨ z 2 + s * w 2 < z 1 + s * w 1 ∨
      z 2 + s * w 2 < z 3 + s * w 3) := by
    rcases hA with h | h | h | h
    · exact (ev_lt h).mono fun s hs => Or.inl hs
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inl hs)
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inl hs))
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inr hs))
  have eB : ∀ᶠ s in 𝓝[>] (0 : ℝ), (z 1 + s * w 1 < z 0 + s * w 0 ∨
      z 3 + s * w 3 < z 0 + s * w 0 ∨ z 1 + s * w 1 < z 2 + s * w 2 ∨
      z 3 + s * w 3 < z 2 + s * w 2) := by
    rcases hB with h | h | h | h
    · exact (ev_lt h).mono fun s hs => Or.inl hs
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inl hs)
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inl hs))
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inr hs))
  filter_upwards [eA, eB] with s a b
  exact ⟨a, b⟩

/-! ### The 5-cycle depth condition -/

/-- The open depth condition of the five-corner rim `(a, b, c, d, e)` of case I-B: the chain
`b < a`, `c < b`, `c < d`, `d < e`, `a < e` (so `e` is the unique top). -/
def Q5c (z : ZMod 5 → ℝ) : Prop :=
  z 1 < z 0 ∧ z 2 < z 1 ∧ z 2 < z 3 ∧ z 3 < z 4 ∧ z 0 < z 4

private theorem Q5c_open : IsOpen {z : ZMod 5 → ℝ | Q5c z} := by
  have hlt : ∀ i j : ZMod 5, IsOpen {z : ZMod 5 → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  simp only [Q5c, Set.ofPred_and]
  exact (hlt 1 0).inter ((hlt 2 1).inter ((hlt 2 3).inter ((hlt 3 4).inter (hlt 0 4))))

private theorem Q5c_smul {z : ZMod 5 → ℝ} {a : ℝ} (ha : 0 < a) (h : Q5c z) : Q5c fun i => a * z i := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨mul_lt_mul_of_pos_left h1 ha, mul_lt_mul_of_pos_left h2 ha,
    mul_lt_mul_of_pos_left h3 ha, mul_lt_mul_of_pos_left h4 ha, mul_lt_mul_of_pos_left h5 ha⟩

private theorem Q5c_shift {z : ZMod 5 → ℝ} (a : ℝ) (h : Q5c z) : Q5c fun i => z i + a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem Q5c_unimodal {z : ZMod 5 → ℝ} (hinj : Function.Injective z) (h : Q5c z) :
    IsCyclicUnimodal z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  refine isCyclicUnimodal_of_top (by norm_num) hinj 4 ?_
  intro i hi
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
  · left; rw [b0]; exact h5
  · left; rw [b1]; exact h1
  · left; rw [b2]; exact h2
  · right; rw [a3]; exact h4
  · exact absurd rfl hi

theorem Q5c_eventually {z w : ZMod 5 → ℝ}
    (h1 : z 1 < z 0 ∨ (z 1 = z 0 ∧ w 1 < w 0)) (h2 : z 2 < z 1 ∨ (z 2 = z 1 ∧ w 2 < w 1))
    (h3 : z 2 < z 3 ∨ (z 2 = z 3 ∧ w 2 < w 3)) (h4 : z 3 < z 4 ∨ (z 3 = z 4 ∧ w 3 < w 4))
    (h5 : z 0 < z 4 ∨ (z 0 = z 4 ∧ w 0 < w 4)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Q5c fun i => z i + s * w i := by
  filter_upwards [ev_lt h1, ev_lt h2, ev_lt h3, ev_lt h4, ev_lt h5] with s a b c d e
  exact ⟨a, b, c, d, e⟩

theorem lex_wrap {a b c d e f g h a' b' c' d' e' f' g' h' : ℝ}
    (hh : a < b ∨ c < d ∨ e < f ∨ g < h) :
    (a < b ∨ (a = b ∧ a' < b')) ∨ (c < d ∨ (c = d ∧ c' < d')) ∨ (e < f ∨ (e = f ∧ e' < f')) ∨
      (g < h ∨ (g = h ∧ g' < h')) := by
  rcases hh with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-! ### The five-pairs depth condition of a five-corner rim -/

/-- The open depth condition "no two non-adjacent corners are both local maxima": for each of
the five non-adjacent pairs, one of the two has a strictly larger neighbour. -/
def Q5p (z : ZMod 5 → ℝ) : Prop :=
  (z 0 < z 4 ∨ z 0 < z 1 ∨ z 2 < z 1 ∨ z 2 < z 3) ∧
  (z 1 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2 ∨ z 3 < z 4) ∧
  (z 2 < z 1 ∨ z 2 < z 3 ∨ z 4 < z 3 ∨ z 4 < z 0) ∧
  (z 3 < z 2 ∨ z 3 < z 4 ∨ z 0 < z 4 ∨ z 0 < z 1) ∧
  (z 4 < z 3 ∨ z 4 < z 0 ∨ z 1 < z 0 ∨ z 1 < z 2)

private theorem Q5p_open : IsOpen {z : ZMod 5 → ℝ | Q5p z} := by
  have hlt : ∀ i j : ZMod 5, IsOpen {z : ZMod 5 → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  have h4 : ∀ a b c d e f g h : ZMod 5, IsOpen {z : ZMod 5 → ℝ |
      z a < z b ∨ z c < z d ∨ z e < z f ∨ z g < z h} := fun a b c d e f g h =>
    (hlt a b).union ((hlt c d).union ((hlt e f).union (hlt g h)))
  simp only [Q5p, Set.ofPred_and]
  exact (h4 0 4 0 1 2 1 2 3).inter ((h4 1 0 1 2 3 2 3 4).inter ((h4 2 1 2 3 4 3 4 0).inter
    ((h4 3 2 3 4 0 4 0 1).inter (h4 4 3 4 0 1 0 1 2))))

private theorem Q5p_smul {z : ZMod 5 → ℝ} {a : ℝ} (ha : 0 < a) (h : Q5p z) : Q5p fun i => a * z i := by
  have key : ∀ {p q : ℝ}, p < q → a * p < a * q := fun h => mul_lt_mul_of_pos_left h ha
  obtain ⟨q0, q1, q2, q3, q4⟩ := h
  have m : ∀ {i1 j1 i2 j2 i3 j3 i4 j4 : ZMod 5},
      (z i1 < z j1 ∨ z i2 < z j2 ∨ z i3 < z j3 ∨ z i4 < z j4) →
      (a * z i1 < a * z j1 ∨ a * z i2 < a * z j2 ∨ a * z i3 < a * z j3 ∨ a * z i4 < a * z j4) := by
    intro i1 j1 i2 j2 i3 j3 i4 j4 h
    rcases h with h | h | h | h
    exacts [Or.inl (key h), Or.inr (Or.inl (key h)), Or.inr (Or.inr (Or.inl (key h))),
      Or.inr (Or.inr (Or.inr (key h)))]
  exact ⟨m q0, m q1, m q2, m q3, m q4⟩

private theorem Q5p_shift {z : ZMod 5 → ℝ} (a : ℝ) (h : Q5p z) : Q5p fun i => z i + a := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := h
  have m : ∀ {i1 j1 i2 j2 i3 j3 i4 j4 : ZMod 5},
      (z i1 < z j1 ∨ z i2 < z j2 ∨ z i3 < z j3 ∨ z i4 < z j4) →
      (z i1 + a < z j1 + a ∨ z i2 + a < z j2 + a ∨ z i3 + a < z j3 + a ∨ z i4 + a < z j4 + a) := by
    intro i1 j1 i2 j2 i3 j3 i4 j4 h
    rcases h with h | h | h | h
    exacts [Or.inl (by linarith), Or.inr (Or.inl (by linarith)),
      Or.inr (Or.inr (Or.inl (by linarith))), Or.inr (Or.inr (Or.inr (by linarith)))]
  exact ⟨m q0, m q1, m q2, m q3, m q4⟩

private theorem Q5p_unimodal {z : ZMod 5 → ℝ} (hinj : Function.Injective z) (h : Q5p z) :
    IsCyclicUnimodal z := by
  obtain ⟨q0, q1, q2, q3, q4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  obtain ⟨b0, b1, b2, b3, b4⟩ := zmod5_sub_one
  refine isCyclicUnimodal_of_atMostOne (by norm_num) hinj fun i j hi hj => ?_
  rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, b0, b1, b2, b3, b4] at hi hj <;>
    first
    | rfl
    | (exfalso; linarith [hi.1, hi.2, hj.1, hj.2])
    | (exfalso; rcases q0 with h | h | h | h <;> linarith [hi.1, hi.2, hj.1, hj.2])
    | (exfalso; rcases q1 with h | h | h | h <;> linarith [hi.1, hi.2, hj.1, hj.2])
    | (exfalso; rcases q2 with h | h | h | h <;> linarith [hi.1, hi.2, hj.1, hj.2])
    | (exfalso; rcases q3 with h | h | h | h <;> linarith [hi.1, hi.2, hj.1, hj.2])
    | (exfalso; rcases q4 with h | h | h | h <;> linarith [hi.1, hi.2, hj.1, hj.2])

theorem Q5p_eventually {z w : ZMod 5 → ℝ}
    (h0 : (z 0 < z 4 ∨ (z 0 = z 4 ∧ w 0 < w 4)) ∨ (z 0 < z 1 ∨ (z 0 = z 1 ∧ w 0 < w 1)) ∨
      (z 2 < z 1 ∨ (z 2 = z 1 ∧ w 2 < w 1)) ∨ (z 2 < z 3 ∨ (z 2 = z 3 ∧ w 2 < w 3)))
    (h1 : (z 1 < z 0 ∨ (z 1 = z 0 ∧ w 1 < w 0)) ∨ (z 1 < z 2 ∨ (z 1 = z 2 ∧ w 1 < w 2)) ∨
      (z 3 < z 2 ∨ (z 3 = z 2 ∧ w 3 < w 2)) ∨ (z 3 < z 4 ∨ (z 3 = z 4 ∧ w 3 < w 4)))
    (h2 : (z 2 < z 1 ∨ (z 2 = z 1 ∧ w 2 < w 1)) ∨ (z 2 < z 3 ∨ (z 2 = z 3 ∧ w 2 < w 3)) ∨
      (z 4 < z 3 ∨ (z 4 = z 3 ∧ w 4 < w 3)) ∨ (z 4 < z 0 ∨ (z 4 = z 0 ∧ w 4 < w 0)))
    (h3 : (z 3 < z 2 ∨ (z 3 = z 2 ∧ w 3 < w 2)) ∨ (z 3 < z 4 ∨ (z 3 = z 4 ∧ w 3 < w 4)) ∨
      (z 0 < z 4 ∨ (z 0 = z 4 ∧ w 0 < w 4)) ∨ (z 0 < z 1 ∨ (z 0 = z 1 ∧ w 0 < w 1)))
    (h4 : (z 4 < z 3 ∨ (z 4 = z 3 ∧ w 4 < w 3)) ∨ (z 4 < z 0 ∨ (z 4 = z 0 ∧ w 4 < w 0)) ∨
      (z 1 < z 0 ∨ (z 1 = z 0 ∧ w 1 < w 0)) ∨ (z 1 < z 2 ∨ (z 1 = z 2 ∧ w 1 < w 2))) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Q5p fun i => z i + s * w i := by
  have m : ∀ {i1 j1 i2 j2 i3 j3 i4 j4 : ZMod 5},
      ((z i1 < z j1 ∨ (z i1 = z j1 ∧ w i1 < w j1)) ∨ (z i2 < z j2 ∨ (z i2 = z j2 ∧ w i2 < w j2)) ∨
        (z i3 < z j3 ∨ (z i3 = z j3 ∧ w i3 < w j3)) ∨ (z i4 < z j4 ∨ (z i4 = z j4 ∧ w i4 < w j4))) →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), (z i1 + s * w i1 < z j1 + s * w j1 ∨
        z i2 + s * w i2 < z j2 + s * w j2 ∨ z i3 + s * w i3 < z j3 + s * w j3 ∨
        z i4 + s * w i4 < z j4 + s * w j4) := by
    intro i1 j1 i2 j2 i3 j3 i4 j4 h
    rcases h with h | h | h | h
    · exact (ev_lt h).mono fun s hs => Or.inl hs
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inl hs)
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inl hs))
    · exact (ev_lt h).mono fun s hs => Or.inr (Or.inr (Or.inr hs))
  filter_upwards [m h0, m h1, m h2, m h3, m h4] with s a b c d e
  exact ⟨a, b, c, d, e⟩

/-! ### 27.32^M: the edge crossing at `m2+ v` (apex `m2+`) -/

section T32
variable {tp hp tm hm sp kp sm km : ℝ}

end T32

private theorem B_of_neg {p q r z0 z1 z2 z3 : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p * z1 + (q + r) * z3 - (q + p) * z0 - r * z2 < 0) :
    z1 < z0 ∨ z3 < z0 ∨ z1 < z2 ∨ z3 < z2 := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  linarith [mul_nonneg hp.le (sub_nonneg.2 c1), mul_nonneg hq.le (sub_nonneg.2 c2),
    mul_nonneg hr.le (sub_nonneg.2 c4)]

theorem B_lex {z w : ZMod 4 → ℝ} {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p * z 1 + (q + r) * z 3 - (q + p) * z 0 - r * z 2 < 0) :
    (z 1 < z 0 ∨ (z 1 = z 0 ∧ w 1 < w 0)) ∨ (z 3 < z 0 ∨ (z 3 = z 0 ∧ w 3 < w 0)) ∨
      (z 1 < z 2 ∨ (z 1 = z 2 ∧ w 1 < w 2)) ∨ (z 3 < z 2 ∨ (z 3 = z 2 ∧ w 3 < w 2)) := by
  rcases B_of_neg hp hq hr h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

end Minimality.CaseC09

/-! ### The rim bridges, for any frame -/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

/-- **The bridge.**  A cycle `c` of the seven points, the view `u` and the tilt `v` in frame
coordinates, the determinant tests `ST` for the cycle and for the remaining points, and an open,
positively homogeneous, shift-invariant depth condition `Q` holding eventually at the tilted
depths and forcing unimodality. -/
theorem rupert_rim {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (σ : ℝ)
    (u v : C3) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      ST σ u v ((F.ptC (c (i + 1))).sub (F.ptC (c i))) ((F.ptC (c j)).sub (F.ptC (c i))))
    (hrest : ∀ j' : Fin 7, (∀ jj, j' ≠ c jj) → ∀ i : ZMod k,
      ST σ u v ((F.ptC (c (i + 1))).sub (F.ptC (c i))) ((F.ptC j').sub (F.ptC (c i))))
    (Q : (ZMod k → ℝ) → Prop) (hQo : IsOpen {z | Q z})
    (hQs : ∀ z : ZMod k → ℝ, ∀ a : ℝ, 0 < a → Q z → Q fun i => a * z i)
    (hQsh : ∀ z : ZMod k → ℝ, ∀ a : ℝ, Q z → Q fun i => z i + a)
    (hQe : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q fun i => F.GG (F.ptC (c i)) u + s * F.GG (F.ptC (c i)) v)
    (hQu : ∀ z, Function.Injective z → Q z → IsCyclicUnimodal z) :
    IsRupert (Finset.univ.image x) := by
  classical
  set u0 : ℝ³ := F.fvC u with hu0def
  set w : ℝ³ := F.fvC v with hwdef
  have hκ := F.kap_ne
  set t := σ * F.kap with ht
  set ε : ℝ := if 0 < t then 1 else -1 with hε
  have hεs : ε = 1 ∨ ε = -1 := sgn_cases t
  have hεε : ε * ε = 1 := sgn_sq t
  have hconv : ∀ a b : C3, ST σ u v a b →
      TiltSign (F.fvC a) (F.fvC b) (ε • u0) (ε • w) := by
    intro a b h
    have hk2 : 0 < F.kap ^ 2 := by positivity
    rcases h with h | ⟨h0, h1⟩
    · left
      rw [det3_smul_right, hu0def, F.det3_fvC]
      refine sgn_pos t _ ?_
      have := mul_pos hk2 h
      calc 0 < F.kap ^ 2 * (σ * Dc a b u) := this
        _ = t * (F.kap * Dc a b u) := by rw [ht]; ring
    · right
      refine ⟨by rw [det3_smul_right, hu0def, F.det3_fvC, h0, mul_zero, mul_zero], ?_⟩
      rw [det3_smul_right, hwdef, F.det3_fvC]
      refine sgn_pos t _ ?_
      have := mul_pos hk2 h1
      calc 0 < F.kap ^ 2 * (σ * Dc a b v) := this
        _ = t * (F.kap * Dc a b v) := by rw [ht]; ring
  have hu0 : u0 ≠ 0 := by
    intro h0
    have := F.coord_zero (a := u.x) (b := u.y) (c := u.z) (by exact h0)
    rcases hu with h | h | h
    · exact h this.1
    · exact h this.2.1
    · exact h this.2.2
  have hu' : ε • u0 ≠ 0 := by
    intro h0
    rcases hεs with h | h <;> rw [h] at h0 <;> simp at h0 <;> exact hu0 h0
  refine isRupert_of_tilted_unimodal' (Finset.univ.image x) (ε • u0) (ε • w) hu' (k := k) hk
    (fun i => x (c i)) (fun i => Finset.mem_image_of_mem x (Finset.mem_univ _))
    (fun i j hi hj => ?_) (fun y hy hyx i => ?_)
    (fun z => Q fun i => ε * z i) ?_ ?_ ?_ ?_
  · show TiltSign (x (c (i + 1)) - x (c i)) (x (c j) - x (c i)) (ε • u0) (ε • w)
    rw [F.x_sub, F.x_sub]
    exact hconv _ _ (hcyc i j hi hj)
  · obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hy
    show TiltSign (x (c (i + 1)) - x (c i)) (x j' - x (c i)) (ε • u0) (ε • w)
    rw [F.x_sub, F.x_sub]
    exact hconv _ _ (hrest j' (fun jj h => hyx jj (by simp [h])) i)
  · have : {z : ZMod k → ℝ | Q fun i => ε * z i} =
        (fun z : ZMod k → ℝ => fun i => ε * z i) ⁻¹' {z | Q z} := rfl
    rw [this]
    exact hQo.preimage (by fun_prop)
  · intro z a ha hQ
    have := hQs _ a ha hQ
    convert this using 2 with i
    ring
  · have hdep : ∀ (s : ℝ) (i : ZMod k), ε * ⟪x (c i), ε • u0 + s • (ε • w)⟫ =
        (⟪F.base, u0⟫ + s * ⟪F.base, w⟫) +
          (F.GG (F.ptC (c i)) u + s * F.GG (F.ptC (c i)) v) := by
      intro s i
      have h1 : ⟪x (c i), ε • u0 + s • (ε • w)⟫ = ε * (⟪x (c i), u0⟫ + s * ⟪x (c i), w⟫) := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right]; ring
      rw [h1, ← mul_assoc, hεε, one_mul, hu0def, hwdef, F.inner_x_fvC (c i) u, F.inner_x_fvC (c i) v]
      ring
    filter_upwards [hQe] with s hs
    have := hQsh _ (⟪F.base, u0⟫ + s * ⟪F.base, w⟫) hs
    show Q fun i => ε * ⟪x (c i), ε • u0 + s • (ε • w)⟫
    convert this using 2 with i
    rw [hdep s i]; ring
  · intro z hinj hQ
    have h1 : IsCyclicUnimodal (fun i => ε * z i) :=
      hQu _ (fun i j hij => hinj (by
        rcases hεs with h | h <;> rw [h] at hij <;> simpa using hij)) hQ
    have h2 := h1.affine_sign (by omega) hεs 0
    convert h2 using 2 with i
    simp only [add_zero]
    rw [← mul_assoc, hεε, one_mul]

/-- The bridge for four-corner rims. -/
theorem rupert_rim4 (c0 c1 c2 c3 : Fin 7) (P0 P1 P2 P3 : C3)
    (e0 : F.ptC c0 = P0) (e1 : F.ptC c1 = P1) (e2 : F.ptC c2 = P2) (e3 : F.ptC c3 = P3)
    (σ : ℝ) (u v : C3) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (hcyc : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 →
      ST σ u v ((quad P0 P1 P2 P3 (i + 1)).sub (quad P0 P1 P2 P3 i))
        ((quad P0 P1 P2 P3 j).sub (quad P0 P1 P2 P3 i)))
    (hrest : ∀ j' : Fin 7, j' ≠ c0 → j' ≠ c1 → j' ≠ c2 → j' ≠ c3 → ∀ i : ZMod 4,
      ST σ u v ((quad P0 P1 P2 P3 (i + 1)).sub (quad P0 P1 P2 P3 i))
        ((F.ptC j').sub (quad P0 P1 P2 P3 i)))
    (hQe : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q4 fun i => F.GG (quad P0 P1 P2 P3 i) u +
      s * F.GG (quad P0 P1 P2 P3 i) v) :
    IsRupert (Finset.univ.image x) := by
  have hc : ∀ i, F.ptC (quad c0 c1 c2 c3 i) = quad P0 P1 P2 P3 i := by
    intro i
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      simp [quad_0, quad_1, quad_2, quad_3, e0, e1, e2, e3]
  refine F.rupert_rim (k := 4) (by norm_num) (quad c0 c1 c2 c3) σ u v hu ?_ ?_ Q4 Q4_open
    (fun z a ha => Q4_smul ha) (fun z a => Q4_shift a) ?_ (fun z hz hq => Q4_unimodal hz hq)
  · intro i j h1 h2
    simp only [hc]
    exact hcyc i j h1 h2
  · intro j' hj' i
    simp only [hc]
    refine hrest j' ?_ ?_ ?_ ?_ i
    · exact fun h => hj' 0 (by simp [quad_0, h])
    · exact fun h => hj' 1 (by simp [quad_1, h])
    · exact fun h => hj' 2 (by simp [quad_2, h])
    · exact fun h => hj' 3 (by simp [quad_3, h])
  · simpa only [hc] using hQe

/-- The bridge for five-corner rims. -/
theorem rupert_rim5 (c0 c1 c2 c3 c4 : Fin 7) (P0 P1 P2 P3 P4 : C3)
    (e0 : F.ptC c0 = P0) (e1 : F.ptC c1 = P1) (e2 : F.ptC c2 = P2) (e3 : F.ptC c3 = P3)
    (e4 : F.ptC c4 = P4)
    (σ : ℝ) (u v : C3) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (hcyc : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      ST σ u v ((quint P0 P1 P2 P3 P4 (i + 1)).sub (quint P0 P1 P2 P3 P4 i))
        ((quint P0 P1 P2 P3 P4 j).sub (quint P0 P1 P2 P3 P4 i)))
    (hrest : ∀ j' : Fin 7, j' ≠ c0 → j' ≠ c1 → j' ≠ c2 → j' ≠ c3 → j' ≠ c4 → ∀ i : ZMod 5,
      ST σ u v ((quint P0 P1 P2 P3 P4 (i + 1)).sub (quint P0 P1 P2 P3 P4 i))
        ((F.ptC j').sub (quint P0 P1 P2 P3 P4 i)))
    (hQe : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q5c fun i => F.GG (quint P0 P1 P2 P3 P4 i) u +
      s * F.GG (quint P0 P1 P2 P3 P4 i) v) :
    IsRupert (Finset.univ.image x) := by
  have hc : ∀ i, F.ptC (quint c0 c1 c2 c3 c4 i) = quint P0 P1 P2 P3 P4 i := by
    intro i
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp [quint_0, quint_1, quint_2, quint_3, quint_4, e0, e1, e2, e3, e4]
  refine F.rupert_rim (k := 5) (by norm_num) (quint c0 c1 c2 c3 c4) σ u v hu ?_ ?_ Q5c
    Q5c_open (fun z a ha => Q5c_smul ha) (fun z a => Q5c_shift a) ?_
    (fun z hz hq => Q5c_unimodal hz hq)
  · intro i j h1 h2
    simp only [hc]
    exact hcyc i j h1 h2
  · intro j' hj' i
    simp only [hc]
    refine hrest j' ?_ ?_ ?_ ?_ ?_ i
    · exact fun h => hj' 0 (by simp [quint_0, h])
    · exact fun h => hj' 1 (by simp [quint_1, h])
    · exact fun h => hj' 2 (by simp [quint_2, h])
    · exact fun h => hj' 3 (by simp [quint_3, h])
    · exact fun h => hj' 4 (by simp [quint_4, h])
  · simpa only [hc] using hQe

/-- The bridge for five-corner rims, with the five-pairs condition `Q5p`. -/
theorem rupert_rim5p (c0 c1 c2 c3 c4 : Fin 7) (P0 P1 P2 P3 P4 : C3)
    (e0 : F.ptC c0 = P0) (e1 : F.ptC c1 = P1) (e2 : F.ptC c2 = P2) (e3 : F.ptC c3 = P3)
    (e4 : F.ptC c4 = P4)
    (σ : ℝ) (u v : C3) (hu : u.x ≠ 0 ∨ u.y ≠ 0 ∨ u.z ≠ 0)
    (hcyc : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
      ST σ u v ((quint P0 P1 P2 P3 P4 (i + 1)).sub (quint P0 P1 P2 P3 P4 i))
        ((quint P0 P1 P2 P3 P4 j).sub (quint P0 P1 P2 P3 P4 i)))
    (hrest : ∀ j' : Fin 7, j' ≠ c0 → j' ≠ c1 → j' ≠ c2 → j' ≠ c3 → j' ≠ c4 → ∀ i : ZMod 5,
      ST σ u v ((quint P0 P1 P2 P3 P4 (i + 1)).sub (quint P0 P1 P2 P3 P4 i))
        ((F.ptC j').sub (quint P0 P1 P2 P3 P4 i)))
    (hQe : ∀ᶠ s in 𝓝[>] (0 : ℝ), Q5p fun i => F.GG (quint P0 P1 P2 P3 P4 i) u +
      s * F.GG (quint P0 P1 P2 P3 P4 i) v) :
    IsRupert (Finset.univ.image x) := by
  have hc : ∀ i, F.ptC (quint c0 c1 c2 c3 c4 i) = quint P0 P1 P2 P3 P4 i := by
    intro i
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      simp [quint_0, quint_1, quint_2, quint_3, quint_4, e0, e1, e2, e3, e4]
  refine F.rupert_rim (k := 5) (by norm_num) (quint c0 c1 c2 c3 c4) σ u v hu ?_ ?_ Q5p
    Q5p_open (fun z a ha => Q5p_smul ha) (fun z a => Q5p_shift a) ?_
    (fun z hz hq => Q5p_unimodal hz hq)
  · intro i j h1 h2
    simp only [hc]
    exact hcyc i j h1 h2
  · intro j' hj' i
    simp only [hc]
    refine hrest j' ?_ ?_ ?_ ?_ ?_ i
    · exact fun h => hj' 0 (by simp [quint_0, h])
    · exact fun h => hj' 1 (by simp [quint_1, h])
    · exact fun h => hj' 2 (by simp [quint_2, h])
    · exact fun h => hj' 3 (by simp [quint_3, h])
    · exact fun h => hj' 4 (by simp [quint_4, h])
  · simpa only [hc] using hQe

end Frame7

end Minimality.CaseC18

namespace Minimality.CaseC09

open Finset Filter
open scoped RealInnerProductSpace Topology

/-! ### The frame-level statements -/

namespace Frame09
variable {x : Fin 7 → ℝ³} (F : Frame09 x)

end Frame09

end Minimality.CaseC09

end
