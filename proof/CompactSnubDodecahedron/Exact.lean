module

public import Compact.Icosahedral
public import Pipeline.WikipediaSnub

@[expose] public section

/-!
# Exact coordinates for the snub dodecahedron and its dual

The vertices have coordinates in `ℤ[φ, ξ]`, where `φ` is the golden ratio and `ξ ^ 3 + 2 ξ ^ 2 = φ ^ 2`. A `Num` is such a number, and a `Vec` is a point.

The checker works with several lists of integer vertices. With the right weights, which are also in `ℤ[φ, ξ]`, a combination of the lists is the true solid (`Solid.exact`). The kernel
computes its vertices from the lists and checks the symmetries exactly (`Solid.IsExact`).
-/

namespace Compact

open Noperts.Pipeline Noperts.Pipeline.WikipediaSnub
open scoped Matrix

/-! ### Numbers -/

/-- The number `a + b φ + (c + d φ) ξ + (e + f φ) ξ ^ 2`. -/
structure Num where
  (a b c d e f : ℤ)
deriving DecidableEq

namespace Num

/-- The real number. -/
noncomputable def val (x : Num) : ℝ := x.a + x.b * golden + (x.c + x.d * golden) * snubXiW + (x.e + x.f * golden) * snubXiW ^ 2

def add (x y : Num) : Num := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f⟩
def smul (x : Num) (k : ℤ) : Num := ⟨k * x.a, k * x.b, k * x.c, k * x.d, k * x.e, k * x.f⟩
def div (x : Num) (k : ℤ) : Num := ⟨x.a / k, x.b / k, x.c / k, x.d / k, x.e / k, x.f / k⟩
/-- `x φ` -/
def mulPhi (x : Num) : Num := ⟨x.b, x.a + x.b, x.d, x.c + x.d, x.f, x.e + x.f⟩
/-- `x ξ` -/
def mulXi (x : Num) : Num := ⟨x.e + x.f, x.e + 2 * x.f, x.a, x.b, x.c - 2 * x.e, x.d - 2 * x.f⟩
def mul (x y : Num) : Num :=
  let line (a b : ℤ) (x : Num) : Num := (x.smul a).add (x.mulPhi.smul b)
  (line y.a y.b x).add ((line y.c y.d x.mulXi).add (line y.e y.f x.mulXi.mulXi))

theorem golden_eq : golden = goldenPhi := rfl

theorem xi_cubic : snubXiW ^ 3 = golden + 1 - 2 * snubXiW ^ 2 := by
  have h := snubXiW_cubic
  rw [← golden_eq, golden_sq] at h
  linarith

theorem val_add (x y : Num) : (x.add y).val = x.val + y.val := by simp only [val, add]; push_cast; ring
theorem val_smul (x : Num) (k : ℤ) : (x.smul k).val = k * x.val := by simp only [val, smul]; push_cast; ring
theorem val_mulPhi (x : Num) : x.mulPhi.val = x.val * golden := by
  simp only [val, mulPhi]; push_cast
  linear_combination -(x.b + x.d * snubXiW + x.f * snubXiW ^ 2) * golden_sq
theorem val_mulXi (x : Num) : x.mulXi.val = x.val * snubXiW := by
  simp only [val, mulXi]; push_cast
  linear_combination -(x.e + x.f * golden) * xi_cubic - x.f * golden_sq
theorem val_mul (x y : Num) : (x.mul y).val = x.val * y.val := by
  simp only [mul, val_add, val_smul, val_mulPhi, val_mulXi]
  simp only [val]; ring

/-! The sign of a number is that of an integer. -/

/-- A lower bound for `c x`, if `x` is between `l` and `l + 1`. -/
def low (c l : ℤ) : ℤ := if 0 ≤ c then c * l else c * (l + 1)

/-- A lower bound for `10 ^ 12` times the number. -/
def lower (x : Num) : ℤ :=
  x.a * 10 ^ 12 + low x.b 1618033988749 + low x.c 943151259243 + low x.d 1526050793988 + low x.e 889534297813 + low x.f 1439296728020

theorem low_le {l : ℤ} {x : ℝ} (h1 : (l : ℝ) / 10 ^ 12 ≤ x) (h2 : x ≤ (l + 1) / 10 ^ 12) (c : ℤ) : (low c l : ℝ) ≤ 10 ^ 12 * (c * x) := by
  rw [div_le_iff₀ (by norm_num)] at h1
  rw [le_div_iff₀ (by norm_num)] at h2
  unfold low
  split_ifs with h
  · have : (0 : ℝ) ≤ c := by exact_mod_cast h
    push_cast; nlinarith
  · have : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    push_cast; nlinarith

theorem val_pos {x : Num} (h : 0 < x.lower) : 0 < x.val := by
  have g1 : 1.61803398874989 ≤ golden := by nlinarith [golden_sq, golden_one_lt]
  have g2 : golden ≤ 1.61803398874990 := by nlinarith [golden_sq, golden_one_lt]
  have x1 : 0.94315125924388 ≤ snubXiW := le_trans (by norm_num [xiWLo, xiWLoNum]) snubXiW_bounds.1
  have x2 : snubXiW ≤ 0.94315125924389 := snubXiW_bounds.2.trans (by norm_num [xiWHi, xiWLoNum])
  have y1 : 0.889534297813 ≤ snubXiW ^ 2 := by nlinarith
  have y2 : snubXiW ^ 2 ≤ 0.8895342978139 := by nlinarith
  have hb := low_le (l := 1618033988749) (x := golden) (by norm_num; linarith) (by norm_num; linarith) x.b
  have hc := low_le (l := 943151259243) (x := snubXiW) (by norm_num; linarith) (by norm_num; linarith) x.c
  have hd := low_le (l := 1526050793988) (x := golden * snubXiW) (by norm_num; nlinarith) (by norm_num; nlinarith) x.d
  have he := low_le (l := 889534297813) (x := snubXiW ^ 2) (by norm_num; linarith) (by norm_num; linarith) x.e
  have hf := low_le (l := 1439296728020) (x := golden * snubXiW ^ 2) (by norm_num; nlinarith) (by norm_num; nlinarith) x.f
  have h' : (0 : ℝ) < x.lower := by exact_mod_cast h
  unfold lower at h'
  push_cast at h'
  unfold val
  linarith

end Num

/-! ### Points -/

/-- A point with exact coordinates. -/
abbrev Vec := Num × Num × Num

namespace Vec

/-- The real point. -/
noncomputable def val (v : Vec) : Fin 3 → ℝ := ![v.1.val, v.2.1.val, v.2.2.val]

def add (v w : Vec) : Vec := (v.1.add w.1, v.2.1.add w.2.1, v.2.2.add w.2.2)
def smul (k : ℤ) (v : Vec) : Vec := (v.1.smul k, v.2.1.smul k, v.2.2.smul k)
def dot (v w : Vec) : Num := (v.1.mul w.1).add ((v.2.1.mul w.2.1).add (v.2.2.mul w.2.2))

theorem val_add (v w : Vec) : (v.add w).val = v.val + w.val := by
  funext i; fin_cases i <;> exact Num.val_add _ _
theorem val_smul (k : ℤ) (v : Vec) : (smul k v).val = (k : ℝ) • v.val := by
  funext i; fin_cases i <;> exact Num.val_smul _ _
theorem val_dot (v w : Vec) : (v.dot w).val = v.val ⬝ᵥ w.val := by
  simp only [dot, Num.val_add, Num.val_mul, val, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring

/-- `20 g v`, where `g` is the rotation with the number `n` (`wiki`). The entries of `20 g` are `a + b √5`, with integers `a` and `b`. -/
def turn (n : ℕ) (v : Vec) : Vec :=
  let m := wikiEntry n
  let t (z : IcoZ) (x : Num) : Num := (x.smul (z.a - z.b)).add (x.mulPhi.smul (2 * z.b))
  let row (x y z : IcoZ) : Num := (t x v.1).add ((t y v.2.1).add (t z v.2.2))
  (row (m.entry 0 0) (m.entry 0 1) (m.entry 0 2), row (m.entry 1 0) (m.entry 1 1) (m.entry 1 2), row (m.entry 2 0) (m.entry 2 1) (m.entry 2 2))

theorem val_turn {n : ℕ} (hn : n < 60) (v : Vec) : (v.turn n).val = (20 : ℝ) • (wiki n *ᵥ v.val) := by
  have h0 : ∀ n < 60, ∀ i j, ((wikiEntry n).entry i j).c = 0 ∧ ((wikiEntry n).entry i j).d = 0 := by decide +kernel
  have t : ∀ (i j : Fin 3) (x : Num), ((x.smul (((wikiEntry n).entry i j).a - ((wikiEntry n).entry i j).b)).add (x.mulPhi.smul (2 * ((wikiEntry n).entry i j).b))).val =
      20 * (wiki n i j * x.val) := fun i j x => by
    have e : wiki n i j = 1 / 20 * ((wikiEntry n).entry i j).val := rfl
    have g : 2 * golden = 1 + IcoZ.sqrt5 := by rw [Num.golden_eq, goldenPhi]; ring
    rw [e, IcoZ.val, (h0 n hn i j).1, (h0 n hn i j).2, Num.val_add, Num.val_smul, Num.val_smul, Num.val_mulPhi]
    push_cast
    linear_combination ((wikiEntry n).entry i j).b * x.val * g
  funext i
  fin_cases i <;> simp only [turn, val, Num.val_add, t, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

end Vec

theorem wiki_one : wiki 1 = fifthTurn := by
  rw [fifthTurn_eq, Num.golden_eq, goldenPhi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [wiki, M3.toMatrix, M3.entry, wikiEntry, IcoZ.val] <;> ring

theorem wiki_two : wiki 2 = thirdTurn := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wiki, M3.toMatrix, M3.entry, wikiEntry, IcoZ.val, thirdTurn]

/-- The form in which the kernel checks that a rotation maps a point to another. -/
theorem Vec.turn_eq {n : ℕ} (hn : n < 60) {v v' : Vec} (h : v.turn n = v'.smul 20) : wiki n *ᵥ v.val = v'.val := by
  have e := congrArg Vec.val h
  rw [Vec.val_turn hn, Vec.val_smul] at e
  exact smul_right_injective _ (show (20 : ℝ) ≠ 0 by norm_num) (by simpa using e)

/-! ### The solid between the lists -/

/-- The combination of the lists in `L` with the weights in `W`: the vertex number `j`. -/
def combine : List Num → List (List Pt) → ℕ → Vec
  | w :: W, l :: L, j => Vec.add (w.smul (pick l j).1, w.smul (pick l j).2.1, w.smul (pick l j).2.2) (combine W L j)
  | _, _, _ => (⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩)

theorem val_combine : ∀ (W : List Num) (L : List (List Pt)) (h : W.length = L.length) (j : ℕ),
    (combine W L j).val = ∑ k : Fin L.length, (W[k]'(by rw [h]; exact k.2)).val • vec (pick L[k] j)
  | [], [], _, _ => by funext i; fin_cases i <;> simp [combine, Vec.val, Num.val]
  | w :: W, l :: L, h, j => by
    rw [combine, Vec.val_add, val_combine W L (Nat.succ.inj h) j]
    refine .trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    funext i; fin_cases i <;> simp [Vec.val, Num.val_smul, vec, mul_comm]

/-- The vertices of the true solid: the combination of the lists of `P`, divided by `h`. -/
def Solid.exact (P : Solid) (W : List Num) (h : ℤ) : List Vec :=
  (List.range P.pts.length).map fun j => let v := combine W P.lists j; (v.1.div h, v.2.1.div h, v.2.2.div h)

/-- What the kernel checks: the weights are positive, `h` divides the combination, and the solid has the two rotations that generate the group. The first vertex isn't on the axis of the
second rotation or in the plane orthogonal to it. -/
structure Solid.IsExact (P : Solid) (W : List Num) (h : ℤ) : Prop where
  length : W.length = P.lists.length
  weights : ∀ w ∈ W, 0 < w.lower
  factor : 0 < h
  divides : ∀ j : Fin (P.exact W h).length, combine W P.lists j = (P.exact W h)[j].smul h
  fifth : ∀ v ∈ P.exact W h, ∃ v' ∈ P.exact W h, v.turn 1 = v'.smul 20
  third : ∀ v ∈ P.exact W h, ∃ v' ∈ P.exact W h, v.turn 2 = v'.smul 20
  first : ∃ v ∈ P.exact W h, 0 < (v.1.add (v.2.1.add v.2.2)).lower ∧ 0 < (v.2.1.add (v.1.smul (-1))).lower

namespace Solid.IsExact
variable {P : Solid} {W : List Num} {h : ℤ}

/-- The vertices of the true solid as real points. -/
noncomputable def _root_.Compact.Solid.realVert (P : Solid) (W : List Num) (h : ℤ) (j : Fin P.pts.length) : Fin 3 → ℝ :=
  ((P.exact W h)[j]'(by simp [Solid.exact])).val

theorem between (E : P.IsExact W h) : P.Between (P.realVert W h) := by
  have hh : (0 : ℝ) < h := by exact_mod_cast E.factor
  have hw : ∀ k : Fin P.lists.length, 0 < (W[k]'(by rw [E.length]; exact k.2)).val := fun k => Num.val_pos (E.weights _ (List.getElem_mem _))
  have : Nonempty (Fin P.lists.length) := ⟨⟨0, Nat.succ_pos _⟩⟩
  refine ⟨fun k => (W[k]'(by rw [E.length]; exact k.2)).val / h, fun k => (div_pos (hw k) hh).le, Finset.sum_pos (fun k _ => div_pos (hw k) hh) Finset.univ_nonempty, fun j => ?_⟩
  have e := congrArg Vec.val (E.divides (j.cast (by simp [Solid.exact])))
  rw [Fin.val_cast, val_combine W _ E.length, Vec.val_smul] at e
  simp only [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
  rw [e, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rfl

theorem _root_.Compact.Solid.mem_realVert {v : Fin 3 → ℝ} : (∃ j, P.realVert W h j = v) ↔ ∃ x ∈ P.exact W h, x.val = v := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, by simpa [Solid.exact] using hj⟩, rfl⟩

theorem maps {n : ℕ} (hn : n < 60) (H : ∀ v ∈ P.exact W h, ∃ v' ∈ P.exact W h, v.turn n = v'.smul 20) (j : Fin P.pts.length) :
    ∃ j', wiki n *ᵥ P.realVert W h j = P.realVert W h j' := by
  obtain ⟨x, hx, e⟩ := Solid.mem_realVert.mp ⟨j, rfl⟩
  obtain ⟨x', hx', e'⟩ := H x hx
  obtain ⟨j', h'⟩ := Solid.mem_realVert.mpr ⟨x', hx', rfl⟩
  exact ⟨j', by rw [h', ← e, Vec.turn_eq hn e']⟩

/-- **A solid with these symmetries is a nopert**, if its root box is covered. -/
theorem isNopert (E : P.IsExact W h) (H : Covered (P.realVert W h) .icosa [] 0 Symmetry.icosa.root) : IsNopert (Compact.verts (P.realVert W h)) := by
  obtain ⟨v, hv, h1, h2⟩ := E.first
  obtain ⟨j, hj⟩ := Solid.mem_realVert.mpr ⟨v, hv, rfl⟩
  have h1 := Num.val_pos h1
  have h2 := Num.val_pos h2
  simp only [Num.val_add, Num.val_smul] at h1 h2
  push_cast at h2
  refine isNopert_of_covered_icosa (j := j) (wiki_one ▸ maps (by norm_num) E.fifth) (wiki_two ▸ maps (by norm_num) E.third) ?_ ?_ H <;> rw [hj]
  · exact (h1.trans_eq (add_assoc _ _ _).symm).ne'
  · exact fun e => by change v.1.val = v.2.1.val at e; linarith

end Solid.IsExact

end Compact

end
