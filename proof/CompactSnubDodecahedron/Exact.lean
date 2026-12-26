module

public import Compact.Icosahedral
public import Pipeline.Similar
public import Pipeline.WikipediaSnub

@[expose] public section

/-!
# Exact coordinates for the snub dodecahedron and its dual

The vertices have coordinates in `ℤ[φ, ξ]`, where `φ` is the golden ratio and `ξ ^ 3 + 2 ξ ^ 2 = φ ^ 2`. A `Num` is such a number, and a `Vec` is a point.

The checker works with several lists of integer vertices. With the right weights, which are also in `ℤ[φ, ξ]`, a combination of the lists is the true solid (`Solid.exact`). The kernel
computes its vertices from the lists and checks the symmetries exactly (`Solid.IsExact`).

None of this uses the equation of `ξ`. So it is also true if three real numbers `t 0`, `t 1`, `t 2` take the place of `1`, `ξ`, `ξ ^ 2` (`Num.eval`). All these solids have the
symmetries of the icosahedron, and near the true numbers their weights are positive too, so they are noperts (`Solid.IsExact.isNopert_near`).
-/

namespace Compact

open Noperts.Pipeline Noperts.Pipeline.WikipediaSnub
open scoped Matrix Topology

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

/-- The number with other values in place of `1`, `ξ` and `ξ ^ 2`. -/
noncomputable def eval (t : Fin 3 → ℝ) (x : Num) : ℝ := (x.a + x.b * golden) * t 0 + (x.c + x.d * golden) * t 1 + (x.e + x.f * golden) * t 2

/-- The true values. -/
noncomputable def powers : Fin 3 → ℝ := ![1, snubXiW, snubXiW ^ 2]

theorem eval_powers (x : Num) : x.eval powers = x.val := by simp [eval, powers, val]

theorem golden_eq : golden = goldenPhi := rfl

theorem xi_cubic : snubXiW ^ 3 = golden + 1 - 2 * snubXiW ^ 2 := by
  have h := snubXiW_cubic
  rw [← golden_eq, golden_sq] at h
  linarith

theorem eval_add (t : Fin 3 → ℝ) (x y : Num) : (x.add y).eval t = x.eval t + y.eval t := by simp only [eval, add]; push_cast; ring
theorem eval_smul (t : Fin 3 → ℝ) (x : Num) (k : ℤ) : (x.smul k).eval t = k * x.eval t := by simp only [eval, smul]; push_cast; ring
theorem eval_mulPhi (t : Fin 3 → ℝ) (x : Num) : x.mulPhi.eval t = x.eval t * golden := by
  simp only [eval, mulPhi]; push_cast
  linear_combination -(x.b * t 0 + x.d * t 1 + x.f * t 2) * golden_sq
/-- The value is linear in `t`. -/
theorem eval_line (t d : Fin 3 → ℝ) (s : ℝ) (x : Num) : x.eval (t + s • d) = x.eval t + s * x.eval d := by simp [eval]; ring

theorem val_add (x y : Num) : (x.add y).val = x.val + y.val := by simp only [← eval_powers, eval_add]
theorem val_smul (x : Num) (k : ℤ) : (x.smul k).val = k * x.val := by simp only [← eval_powers, eval_smul]
theorem val_mulPhi (x : Num) : x.mulPhi.val = x.val * golden := by simp only [← eval_powers, eval_mulPhi]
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

theorem lower_le (x : Num) : (x.lower : ℝ) ≤ 10 ^ 12 * x.val := by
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
  unfold lower val
  push_cast
  linarith

theorem val_pos {x : Num} (h : 0 < x.lower) : 0 < x.val := by
  have h : (0 : ℝ) < x.lower := by exact_mod_cast h
  linarith [x.lower_le]

/-- A bound for the change of the value, if `t` changes by 1. -/
def size (x : Num) : ℤ := |x.a| + 2 * |x.b| + |x.c| + 2 * |x.d| + |x.e| + 2 * |x.f|

theorem abs_eval_le (t : Fin 3 → ℝ) {δ : ℝ} (ht : ∀ i, |t i| ≤ δ) (x : Num) : |x.eval t| ≤ x.size * δ := by
  have g1 := golden_one_lt
  have g2 : golden ≤ 2 := by nlinarith [golden_sq, golden_one_lt]
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (ht 0)
  have h : ∀ (a b : ℤ) (i : Fin 3), |(a + b * golden) * t i| ≤ (|(a : ℝ)| + 2 * |(b : ℝ)|) * δ := fun a b i => by
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans ?_) (ht i) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < golden)]
    nlinarith [abs_nonneg (b : ℝ)]
  refine (abs_add_three _ _ _).trans ((add_le_add_three (h _ _ 0) (h _ _ 1) (h _ _ 2)).trans_eq ?_)
  unfold size
  push_cast
  ring

/-- **A positive number stays positive near the true values.** The kernel checks the condition. -/
theorem eval_pos {x : Num} {n : ℕ} (h : 10 ^ 12 * x.size < n * x.lower) {t : Fin 3 → ℝ} (ht : ∀ i, |t i - powers i| ≤ 1 / n) : 0 < x.eval t := by
  have hn : (0 : ℝ) < n := by
    refine Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)
    rintro rfl
    have : 0 ≤ x.size := by unfold size; positivity
    simp at h; omega
  have h : (10 : ℝ) ^ 12 * x.size < n * x.lower := by exact_mod_cast h
  have e : x.eval t = x.val + x.eval (t - powers) := by
    have := eval_line powers (t - powers) 1 x
    rwa [one_smul, add_sub_cancel, one_mul, eval_powers] at this
  have h1 := (abs_le.mp (abs_eval_le (t - powers) ht x)).1
  have h2 := x.lower_le
  have h3 : (x.size : ℝ) * (1 / n) * 10 ^ 12 < x.lower := by
    rw [mul_one_div, div_mul_eq_mul_div, div_lt_iff₀ hn]; linarith
  rw [e]; linarith

end Num

/-! ### Points -/

/-- A point with exact coordinates. -/
abbrev Vec := Num × Num × Num

namespace Vec

/-- The real point. -/
noncomputable def val (v : Vec) : Fin 3 → ℝ := ![v.1.val, v.2.1.val, v.2.2.val]
/-- The point with other values in place of `1`, `ξ` and `ξ ^ 2`. -/
noncomputable def eval (t : Fin 3 → ℝ) (v : Vec) : Fin 3 → ℝ := ![v.1.eval t, v.2.1.eval t, v.2.2.eval t]

theorem eval_powers (v : Vec) : v.eval Num.powers = v.val := by simp only [eval, val, Num.eval_powers]
theorem eval_line (t d : Fin 3 → ℝ) (s : ℝ) (v : Vec) : v.eval (t + s • d) = v.eval t + s • v.eval d := by
  funext i; fin_cases i <;> exact Num.eval_line _ _ _ _

def add (v w : Vec) : Vec := (v.1.add w.1, v.2.1.add w.2.1, v.2.2.add w.2.2)
def smul (k : ℤ) (v : Vec) : Vec := (v.1.smul k, v.2.1.smul k, v.2.2.smul k)
def dot (v w : Vec) : Num := (v.1.mul w.1).add ((v.2.1.mul w.2.1).add (v.2.2.mul w.2.2))

theorem eval_add (t : Fin 3 → ℝ) (v w : Vec) : (v.add w).eval t = v.eval t + w.eval t := by
  funext i; fin_cases i <;> exact Num.eval_add _ _ _
theorem eval_smul (t : Fin 3 → ℝ) (k : ℤ) (v : Vec) : (smul k v).eval t = (k : ℝ) • v.eval t := by
  funext i; fin_cases i <;> exact Num.eval_smul _ _ _
theorem val_smul (k : ℤ) (v : Vec) : (smul k v).val = (k : ℝ) • v.val := by simp only [← eval_powers, eval_smul]
theorem val_dot (v w : Vec) : (v.dot w).val = v.val ⬝ᵥ w.val := by
  simp only [dot, Num.val_add, Num.val_mul, val, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring

/-- `20 g v`, where `g` is the rotation with the number `n` (`wiki`). The entries of `20 g` are `a + b √5`, with integers `a` and `b`. -/
def turn (n : ℕ) (v : Vec) : Vec :=
  let m := wikiEntry n
  let t (z : IcoZ) (x : Num) : Num := (x.smul (z.a - z.b)).add (x.mulPhi.smul (2 * z.b))
  let row (x y z : IcoZ) : Num := (t x v.1).add ((t y v.2.1).add (t z v.2.2))
  (row (m.entry 0 0) (m.entry 0 1) (m.entry 0 2), row (m.entry 1 0) (m.entry 1 1) (m.entry 1 2), row (m.entry 2 0) (m.entry 2 1) (m.entry 2 2))

theorem eval_turn (s : Fin 3 → ℝ) {n : ℕ} (hn : n < 60) (v : Vec) : (v.turn n).eval s = (20 : ℝ) • (wiki n *ᵥ v.eval s) := by
  have h0 : ∀ n < 60, ∀ i j, ((wikiEntry n).entry i j).c = 0 ∧ ((wikiEntry n).entry i j).d = 0 := by decide +kernel
  have t : ∀ (i j : Fin 3) (x : Num), ((x.smul (((wikiEntry n).entry i j).a - ((wikiEntry n).entry i j).b)).add (x.mulPhi.smul (2 * ((wikiEntry n).entry i j).b))).eval s =
      20 * (wiki n i j * x.eval s) := fun i j x => by
    have e : wiki n i j = 1 / 20 * ((wikiEntry n).entry i j).val := rfl
    have g : 2 * golden = 1 + IcoZ.sqrt5 := by rw [Num.golden_eq, goldenPhi]; ring
    rw [e, IcoZ.val, (h0 n hn i j).1, (h0 n hn i j).2, Num.eval_add, Num.eval_smul, Num.eval_smul, Num.eval_mulPhi]
    push_cast
    linear_combination ((wikiEntry n).entry i j).b * x.eval s * g
  funext i
  fin_cases i <;> simp only [turn, eval, Num.eval_add, t, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

theorem val_turn {n : ℕ} (hn : n < 60) (v : Vec) : (v.turn n).val = (20 : ℝ) • (wiki n *ᵥ v.val) := by simp only [← eval_powers, eval_turn _ hn]

end Vec

theorem wiki_one : wiki 1 = fifthTurn := by
  rw [fifthTurn_eq, Num.golden_eq, goldenPhi]
  ext i j; fin_cases i <;> fin_cases j <;> simp [wiki, M3.toMatrix, M3.entry, wikiEntry, IcoZ.val] <;> ring

theorem wiki_two : wiki 2 = thirdTurn := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wiki, M3.toMatrix, M3.entry, wikiEntry, IcoZ.val, thirdTurn]

/-- The form in which the kernel checks that a rotation maps a point to another. -/
theorem Vec.turn_eq_eval (t : Fin 3 → ℝ) {n : ℕ} (hn : n < 60) {v v' : Vec} (h : v.turn n = v'.smul 20) : wiki n *ᵥ v.eval t = v'.eval t := by
  have e := congrArg (Vec.eval t) h
  rw [Vec.eval_turn t hn, Vec.eval_smul] at e
  exact smul_right_injective _ (show (20 : ℝ) ≠ 0 by norm_num) (by simpa using e)

theorem Vec.turn_eq {n : ℕ} (hn : n < 60) {v v' : Vec} (h : v.turn n = v'.smul 20) : wiki n *ᵥ v.val = v'.val := by
  simpa only [Vec.eval_powers] using Vec.turn_eq_eval Num.powers hn h

/-! ### The solid between the lists -/

/-- The combination of the lists in `L` with the weights in `W`: the vertex number `j`. -/
def combine : List Num → List (List Pt) → ℕ → Vec
  | w :: W, l :: L, j => Vec.add (w.smul (pick l j).1, w.smul (pick l j).2.1, w.smul (pick l j).2.2) (combine W L j)
  | _, _, _ => (⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩)

theorem eval_combine (t : Fin 3 → ℝ) : ∀ (W : List Num) (L : List (List Pt)) (h : W.length = L.length) (j : ℕ),
    (combine W L j).eval t = ∑ k : Fin L.length, (W[k]'(by rw [h]; exact k.2)).eval t • vec (pick L[k] j)
  | [], [], _, _ => by funext i; fin_cases i <;> simp [combine, Vec.eval, Num.eval]
  | w :: W, l :: L, h, j => by
    rw [combine, Vec.eval_add, eval_combine t W L (Nat.succ.inj h) j]
    refine .trans ?_ (Fin.sum_univ_succ _).symm
    congr 1
    funext i; fin_cases i <;> simp [Vec.eval, Num.eval_smul, vec, mul_comm]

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

/-- The vertices with other values in place of `1`, `ξ` and `ξ ^ 2`. -/
noncomputable def _root_.Compact.Solid.evalVert (P : Solid) (W : List Num) (h : ℤ) (t : Fin 3 → ℝ) (j : Fin P.pts.length) : Fin 3 → ℝ :=
  ((P.exact W h)[j]'(by simp [Solid.exact])).eval t

/-- The vertices of the true solid as real points. -/
noncomputable def _root_.Compact.Solid.realVert (P : Solid) (W : List Num) (h : ℤ) : Fin P.pts.length → Fin 3 → ℝ := P.evalVert W h Num.powers

theorem between_eval (E : P.IsExact W h) {t : Fin 3 → ℝ} (ht : ∀ w ∈ W, 0 < w.eval t) : P.Between (P.evalVert W h t) := by
  have hh : (0 : ℝ) < h := by exact_mod_cast E.factor
  have hw : ∀ k : Fin P.lists.length, 0 < (W[k]'(by rw [E.length]; exact k.2)).eval t := fun k => ht _ (List.getElem_mem _)
  have : Nonempty (Fin P.lists.length) := ⟨⟨0, Nat.succ_pos _⟩⟩
  refine ⟨fun k => (W[k]'(by rw [E.length]; exact k.2)).eval t / h, fun k => (div_pos (hw k) hh).le, Finset.sum_pos (fun k _ => div_pos (hw k) hh) Finset.univ_nonempty, fun j => ?_⟩
  have e := congrArg (Vec.eval t) (E.divides (j.cast (by simp [Solid.exact])))
  rw [Fin.val_cast, eval_combine t W _ E.length, Vec.eval_smul] at e
  simp only [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum]
  rw [e, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rfl

theorem between (E : P.IsExact W h) : P.Between (P.realVert W h) :=
  E.between_eval fun w hw => w.eval_powers ▸ Num.val_pos (E.weights w hw)

theorem _root_.Compact.Solid.mem_evalVert {t v : Fin 3 → ℝ} : (∃ j, P.evalVert W h t j = v) ↔ ∃ x ∈ P.exact W h, x.eval t = v := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, by simpa [Solid.exact] using hj⟩, rfl⟩

theorem _root_.Compact.Solid.mem_realVert {v : Fin 3 → ℝ} : (∃ j, P.realVert W h j = v) ↔ ∃ x ∈ P.exact W h, x.val = v := by
  simp only [Solid.realVert, Solid.mem_evalVert, Vec.eval_powers]

theorem maps (t : Fin 3 → ℝ) {n : ℕ} (hn : n < 60) (H : ∀ v ∈ P.exact W h, ∃ v' ∈ P.exact W h, v.turn n = v'.smul 20) (j : Fin P.pts.length) :
    ∃ j', wiki n *ᵥ P.evalVert W h t j = P.evalVert W h t j' := by
  obtain ⟨x, hx, e⟩ := Solid.mem_evalVert.mp ⟨j, rfl⟩
  obtain ⟨x', hx', e'⟩ := H x hx
  obtain ⟨j', h'⟩ := Solid.mem_evalVert.mpr ⟨x', hx', rfl⟩
  exact ⟨j', by rw [h', ← e, Vec.turn_eq_eval t hn e']⟩

/-- **A solid with these symmetries is a nopert**, if its root box is covered, also with other values in place of `1`, `ξ` and `ξ ^ 2`. -/
theorem isNopert_eval (E : P.IsExact W h) {t : Fin 3 → ℝ} (F : ∃ v ∈ P.exact W h, 0 < (v.1.add (v.2.1.add v.2.2)).eval t ∧ 0 < (v.2.1.add (v.1.smul (-1))).eval t)
    (H : Covered (P.evalVert W h t) .icosa [] 0 Symmetry.icosa.root) : IsNopert (Compact.verts (P.evalVert W h t)) := by
  obtain ⟨v, hv, h1, h2⟩ := F
  obtain ⟨j, hj⟩ := Solid.mem_evalVert.mpr ⟨v, hv, rfl⟩
  simp only [Num.eval_add, Num.eval_smul] at h1 h2
  push_cast at h2
  refine isNopert_of_covered_icosa (j := j) (wiki_one ▸ maps t (by norm_num) E.fifth) (wiki_two ▸ maps t (by norm_num) E.third) ?_ ?_ H <;> rw [hj]
  · exact (h1.trans_eq (add_assoc _ _ _).symm).ne'
  · exact fun e => by change v.1.eval t = v.2.1.eval t at e; linarith

/-- **The true solid is a nopert**, if its root box is covered. -/
theorem isNopert (E : P.IsExact W h) (H : Covered (P.realVert W h) .icosa [] 0 Symmetry.icosa.root) : IsNopert (Compact.verts (P.realVert W h)) := by
  obtain ⟨v, hv, h1, h2⟩ := E.first
  exact E.isNopert_eval ⟨v, hv, Num.eval_powers _ ▸ Num.val_pos h1, Num.eval_powers _ ▸ Num.val_pos h2⟩ H

/-! ### The solids near the true one -/

/-- What the kernel checks for the solids near the true one: what is positive in `IsExact` stays positive, if `1`, `ξ` and `ξ ^ 2` change by at most `1 / n`. -/
structure _root_.Compact.Solid.IsNear (P : Solid) (W : List Num) (h : ℤ) (n : ℕ) : Prop where
  weights : ∀ w ∈ W, 10 ^ 12 * w.size < n * w.lower
  first : ∃ v ∈ P.exact W h, 10 ^ 12 * (v.1.add (v.2.1.add v.2.2)).size < n * (v.1.add (v.2.1.add v.2.2)).lower ∧
    10 ^ 12 * (v.2.1.add (v.1.smul (-1))).size < n * (v.2.1.add (v.1.smul (-1))).lower

/-- **The solids near the true one are noperts**, if the root box is covered for all solids between the lists. -/
theorem isNopert_near (E : P.IsExact W h) {n : ℕ} (N : P.IsNear W h n) (H : ∀ {V}, P.Between V → Covered V .icosa [] 0 Symmetry.icosa.root) {t : Fin 3 → ℝ}
    (ht : ∀ i, |t i - Num.powers i| ≤ 1 / n) : IsNopert (Compact.verts (P.evalVert W h t)) := by
  obtain ⟨v, hv, h1, h2⟩ := N.first
  exact E.isNopert_eval ⟨v, hv, Num.eval_pos h1 ht, Num.eval_pos h2 ht⟩ (H (E.between_eval fun w hw => Num.eval_pos (N.weights w hw) ht))

/-! ### The true solid is not isolated -/

/-- If the values change by a multiple of `d`, this is the change of the number: `a + b φ` for the pair `(a, b)`. -/
def _root_.Compact.Num.along (d : Fin 3 → ℤ) (x : Num) : ℤ × ℤ := (x.a * d 0 + x.c * d 1 + x.e * d 2, x.b * d 0 + x.d * d 1 + x.f * d 2)

theorem _root_.Compact.Num.eval_along (d : Fin 3 → ℤ) (x : Num) : x.eval (fun i => d i) = (x.along d).1 + (x.along d).2 * golden := by
  simp only [Num.eval, Num.along]; push_cast; ring

/-- What the kernel checks: a change by `d` keeps the difference of the vertices `k` and `m`, which are different points, and it changes that of `i` and `j`. -/
structure _root_.Compact.Solid.Changes (P : Solid) (W : List Num) (h : ℤ) (d : Fin 3 → ℤ) (i j k m : Fin (P.exact W h).length) : Prop where
  different : 0 < ((P.exact W h)[k].1.add ((P.exact W h)[m].1.smul (-1))).lower
  keeps : (P.exact W h)[k].1.along d = (P.exact W h)[m].1.along d ∧ (P.exact W h)[k].2.1.along d = (P.exact W h)[m].2.1.along d ∧
    (P.exact W h)[k].2.2.along d = (P.exact W h)[m].2.2.along d
  changes : 0 < (((P.exact W h)[i].1.add ((P.exact W h)[j].1.smul (-1))).along d).1 ∧ 0 ≤ (((P.exact W h)[i].1.add ((P.exact W h)[j].1.smul (-1))).along d).2

/-- **The true solid is not an isolated nopert.** Within every `ε` there are noperts that are not similar to it. -/
theorem exists_nopert_not_similar (E : P.IsExact W h) {n : ℕ} (N : P.IsNear W h n) (hn : 0 < n) (H : ∀ {V}, P.Between V → Covered V .icosa [] 0 Symmetry.icosa.root)
    {d : Fin 3 → ℤ} {i j k m : Fin (P.exact W h).length} (D : P.Changes W h d i j k m) {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : Fin P.pts.length → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ a, dist (v' a) (WithLp.toLp 2 (P.realVert W h a)) < ε) ∧
      ¬ Noperts.Similar (Finset.univ.image v') (Compact.verts (P.realVert W h)) := by
  have hl : (P.exact W h).length = P.pts.length := by simp [Solid.exact]
  have hφ := golden_one_lt
  have cast : ∀ (t : Fin 3 → ℝ) (a : Fin (P.exact W h).length), P.evalVert W h t (a.cast hl) = (P.exact W h)[a].eval t := fun _ _ => rfl
  refine Noperts.exists_nopert_not_similar_near (fun a => WithLp.toLp 2 (P.realVert W h a)) (fun a => WithLp.toLp 2 (P.evalVert W h (fun i => d i) a))
    (i.cast hl) (j.cast hl) (k.cast hl) (m.cast hl) (fun e => ?_) ?_ (fun e => ?_) (E.isNopert (H E.between)).1 ?_ hε
  · have h1 := Num.val_pos D.different
    have h2 : (P.exact W h)[k].1.eval Num.powers = (P.exact W h)[m].1.eval Num.powers := congrFun (congrArg WithLp.ofLp e) 0
    rw [Num.val_add, Num.val_smul, ← Num.eval_powers, ← Num.eval_powers, h2] at h1
    push_cast at h1
    linarith
  · obtain ⟨h1, h2, h3⟩ := D.keeps
    simp only [cast, Vec.eval, Num.eval_along, h1, h2, h3]
  · obtain ⟨h1, h2⟩ := D.changes
    have h3 : (P.exact W h)[i].1.eval (fun i => d i) = (P.exact W h)[j].1.eval (fun i => d i) := congrFun (congrArg WithLp.ofLp e) 0
    have h4 := Num.eval_along d ((P.exact W h)[i].1.add ((P.exact W h)[j].1.smul (-1)))
    rw [Num.eval_add, Num.eval_smul, h3] at h4
    push_cast at h4
    have h1 : (0 : ℝ) < _ := Int.cast_pos.mpr h1
    have h2 : (0 : ℝ) ≤ _ := Int.cast_nonneg h2
    nlinarith
  · have hc : ∀ i, ∀ᶠ s : ℝ in 𝓝[>] 0, |(Num.powers + s • fun i => (d i : ℝ)) i - Num.powers i| ≤ 1 / n := fun i => by
      refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_le_const (show (0 : ℝ) < 1 / n by positivity) ?_)
      have : Continuous fun s : ℝ => |(Num.powers + s • fun i => (d i : ℝ)) i - Num.powers i| := by
        simp only [Pi.add_apply, Pi.smul_apply]; fun_prop
      simpa using this.tendsto 0
    filter_upwards [Filter.eventually_all.mpr hc] with s hs
    have hR := (E.isNopert_near N H hs).2
    have e : (Compact.verts (P.evalVert W h (Num.powers + s • fun i => (d i : ℝ)))) =
        Finset.univ.image fun a => WithLp.toLp 2 (P.realVert W h a) + s • WithLp.toLp 2 (P.evalVert W h (fun i => d i) a) := by
      refine Finset.image_congr fun a _ => ?_
      simp only [Solid.realVert, Solid.evalVert, Vec.eval_line]
      rfl
    exact e ▸ hR

end Solid.IsExact

end Compact

end
