module

public import Compact.FieldForm
public import Compact.IcosahedralFull

@[expose] public section

/-!
# The deltoidal hexecontahedron near its ties: the form of the charts

The coordinates of the vertices are `a + b φ`, with the golden ratio `φ`. There are two kinds of poses near which the inequalities have no room, and each kind has a basis of the space:

* the view `b₁` with the rotation 1, where two pairs of edges are pinned (`tie`);
* the view `(1, 0, 0)` with the rotation 1 (`axis`).

A pose has the view `N b₁ + W₁ b₂ + W₂ b₃` and the quaternion `1 + a₁ e₁ + a₂ e₂ + a₃ e₃`. All coordinates of a chart are polynomials: `Frame.chart` gives `W₁`, `W₂`, `a₁`, `a₂`, `a₃`
for `N = 1`. In `Tube.chart` the quaternion is a product `(1 + d₁ e₁ + d₂ e₂ + d₃ e₃) (1 + W₁ e₃ + W₂ e₂)`.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field Compact.Local
open scoped Matrix

local notation "φ" => Compact.golden

/-- The vertices. The numbers `a b` stand for `a + b φ`. -/
def points : List Field.Pt :=
  let p := fun a b c d e f => ((a, b, 0), (c, d, 0), (e, f, 0))
  [p 0 0 0 0 30 (-12), p 30 (-12) 0 0 0 0, p 0 0 30 (-12) 0 0, p 0 0 0 0 (-30) 12, p (-30) 12 0 0 0 0, p 0 0 (-30) 12 0 0,
   p (-6) 6 0 0 0 6, p 0 6 (-6) 6 0 0, p 0 0 0 6 (-6) 6, p 6 (-6) 0 0 0 6, p 0 6 6 (-6) 0 0, p 0 0 0 6 6 (-6),
   p (-6) 6 0 0 0 (-6), p 0 (-6) (-6) 6 0 0, p 0 0 0 (-6) (-6) 6, p 6 (-6) 0 0 0 (-6), p 0 (-6) 6 (-6) 0 0, p 0 0 0 (-6) 6 (-6),
   p 0 0 (-4) 6 6 2, p 6 2 0 0 (-4) 6, p (-4) 6 6 2 0 0, p 0 0 4 (-6) 6 2, p 6 2 0 0 4 (-6), p 4 (-6) 6 2 0 0,
   p 0 0 (-4) 6 (-6) (-2), p (-6) (-2) 0 0 (-4) 6, p (-4) 6 (-6) (-2) 0 0, p 0 0 4 (-6) (-6) (-2), p (-6) (-2) 0 0 4 (-6), p 4 (-6) (-6) (-2) 0 0,
   p 15 (-6) (-21) 15 (-6) 9, p (-6) 9 15 (-6) (-21) 15, p (-21) 15 (-6) 9 15 (-6), p 15 (-6) 21 (-15) (-6) 9, p (-6) 9 15 (-6) 21 (-15), p 21 (-15) (-6) 9 15 (-6),
   p (-15) 6 (-21) 15 (-6) 9, p (-6) 9 (-15) 6 (-21) 15, p (-21) 15 (-6) 9 (-15) 6, p (-15) 6 21 (-15) (-6) 9, p (-6) 9 (-15) 6 21 (-15), p 21 (-15) (-6) 9 (-15) 6,
   p 15 (-6) (-21) 15 6 (-9), p 6 (-9) 15 (-6) (-21) 15, p (-21) 15 6 (-9) 15 (-6), p 15 (-6) 21 (-15) 6 (-9), p 6 (-9) 15 (-6) 21 (-15), p 21 (-15) 6 (-9) 15 (-6),
   p (-15) 6 (-21) 15 6 (-9), p 6 (-9) (-15) 6 (-21) 15, p (-21) 15 6 (-9) (-15) 6, p (-15) 6 21 (-15) 6 (-9), p 6 (-9) (-15) 6 21 (-15), p 21 (-15) 6 (-9) (-15) 6,
   p 6 0 6 0 6 0, p 6 0 (-6) 0 6 0, p 6 0 6 0 (-6) 0, p (-6) 0 6 0 6 0, p (-6) 0 (-6) 0 6 0, p 6 0 (-6) 0 (-6) 0,
   p (-6) 0 6 0 (-6) 0, p (-6) 0 (-6) 0 (-6) 0]

/-- The vertices as real vectors. -/
noncomputable def vert (j : Fin points.length) : Fin 3 → ℝ := Pt.val φ points[j]

instance : Nonempty (Fin points.length) := ⟨⟨0, by decide⟩⟩

/-! ### Polynomials -/

/-- A sum of monomials, times an element of the field. -/
def scale (l : List Mono) (a : Elt) : List FTerm := l.map fun m => ⟨m.e, (m.c * a.1, m.c * a.2.1, m.c * a.2.2)⟩
/-- A product. -/
def mul (l l' : List Mono) : List Mono := l.flatMap fun m => l'.map fun m' => ⟨m.c * m'.c, m.e.add m'.e⟩
def mulF (l : List Mono) (l' : List FTerm) : List FTerm := l.flatMap fun m => l'.map fun t => ⟨m.e.add t.e, (m.c * t.a.1, m.c * t.a.2.1, m.c * t.a.2.2)⟩
/-- An integer. -/
def int (k : ℤ) : List Mono := [⟨k, ⟨0, 0, 0, 0, 0⟩⟩]

/-- A coordinate of a sum of vectors. -/
def comb (i : ℕ) (l : List (List Mono × Field.Pt)) : List FTerm := l.flatMap fun x => scale x.1 (match i with | 0 => x.2.1 | 1 => x.2.2.1 | _ => x.2.2.2)

section
variable {θ : ℝ} {x : V5 ℝ}

theorem mon_add (d e : Deg) : mon x (d.add e) = mon x d * mon x e := by
  simp only [mon, Deg.add, Nat.add_eq, pow_add]; ring

theorem evR_scale (l : List Mono) (a : Elt) : evR θ x (scale l a) = sumR l x * a.val θ := by
  induction l with
  | nil => simp [scale, evR, sumR]
  | cons m l ih =>
    simp only [scale, sumR, List.map_cons, evR, List.sum_cons] at ih ⊢
    rw [ih]; simp only [Mono.val, Elt.val]; push_cast; ring

theorem evR_mulF (l : List Mono) (l' : List FTerm) : evR θ x (mulF l l') = sumR l x * evR θ x l' := by
  have h (m : Mono) (l' : List FTerm) : evR θ x (l'.map fun t => ⟨m.e.add t.e, (m.c * t.a.1, m.c * t.a.2.1, m.c * t.a.2.2)⟩) = m.val x * evR θ x l' := by
    induction l' with
    | nil => simp [evR]
    | cons t l' ih => simp only [List.map_cons, evR, ih, mon_add, Mono.val, Elt.val]; push_cast; ring
  induction l with
  | nil => simp [mulF, evR, sumR]
  | cons m l ih =>
    simp only [mulF, List.flatMap_cons, evR_append, h, sumR, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem sumR_mul (l l' : List Mono) : sumR (mul l l') x = sumR l x * sumR l' x := by
  have h (m : Mono) (l' : List Mono) : sumR (l'.map fun m' => (⟨m.c * m'.c, m.e.add m'.e⟩ : Mono)) x = m.val x * sumR l' x := by
    induction l' with
    | nil => simp [sumR]
    | cons t l' ih =>
      simp only [sumR, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; simp only [mon_add, Mono.val]; push_cast; ring
  have a (l l' : List Mono) : sumR (l ++ l') x = sumR l x + sumR l' x := by simp [sumR]
  induction l with
  | nil => simp [mul, sumR]
  | cons m l ih =>
    simp only [mul, List.flatMap_cons, a, h] at ih ⊢
    rw [ih]; simp only [sumR, List.map_cons, List.sum_cons]; ring

theorem sumR_int (k : ℤ) : sumR (int k) x = k := by simp [int, sumR, Mono.val, mon]

/-- The sum of vectors, as a real vector. -/
noncomputable def combR (θ : ℝ) (x : V5 ℝ) (l : List (List Mono × Field.Pt)) : Fin 3 → ℝ := (l.map fun y => sumR y.1 x • Pt.val θ y.2).sum

theorem evR_comb (l : List (List Mono × Field.Pt)) : ![evR θ x (comb 0 l), evR θ x (comb 1 l), evR θ x (comb 2 l)] = combR θ x l := by
  induction l with
  | nil => funext i; fin_cases i <;> simp [comb, combR, evR]
  | cons y l ih =>
    have h := fun i => congrFun ih i
    simp only [comb, combR, List.flatMap_cons, evR_append, evR_scale, List.map_cons, List.sum_cons] at h ⊢
    funext i
    have := h i
    fin_cases i <;> simp [Pt.val] at this ⊢ <;> rw [this]
end

/-! ### The two bases -/

/-- The vectors are multiples of those in the text, with coordinates in `ℤ[φ]`. -/
structure Frame where
  /-- The factor for the view. -/
  kn : ℕ
  (b1 b2 b3 : Field.Pt)
  /-- The factor for the quaternion. -/
  ku : ℕ
  (e1 e2 e3 : Field.Pt)

def tie : Frame where
  kn := 2
  b1 := ((17, -9, 0), (12, -7, 0), (-19, 12, 0))
  b2 := ((0, 0, 0), (-28, 20, 0), (-20, 8, 0))
  b3 := ((-17, 9, 0), (8, -1, 0), (-9, 8, 0))
  ku := 2
  e1 := ((17, -9, 0), (12, -7, 0), (-19, 12, 0))
  e2 := ((0, 0, 0), (0, -2, 0), (2, 2, 0))
  e3 := ((-2, 0, 0), (2, 2, 0), (0, 2, 0))

def axis : Frame where
  kn := 5
  b1 := ((5, 0, 0), (0, 0, 0), (0, 0, 0))
  b2 := ((0, 0, 0), (0, 0, 0), (5, 0, 0))
  b3 := ((0, 0, 0), (-2, -1, 0), (0, 0, 0))
  ku := 1
  e1 := ((1, 0, 0), (0, 0, 0), (0, 0, 0))
  e2 := ((0, 0, 0), (0, 0, 0), (1, 0, 0))
  e3 := ((0, 0, 0), (-1, 0, 0), (0, 0, 0))

namespace Frame
variable (f : Frame)

/-- The view with the coordinates `N`, `W₁`, `W₂`. -/
noncomputable def view (N W1 W2 : ℝ) : Fin 3 → ℝ := (f.kn : ℝ)⁻¹ • (N • Pt.val φ f.b1 + W1 • Pt.val φ f.b2 + W2 • Pt.val φ f.b3)
/-- The vector part of the quaternion with the coordinates `a₁`, `a₂`, `a₃`. -/
noncomputable def rot (a1 a2 a3 : ℝ) : Fin 3 → ℝ := (f.ku : ℝ)⁻¹ • (a1 • Pt.val φ f.e1 + a2 • Pt.val φ f.e2 + a3 • Pt.val φ f.e3)

/-- The pose isn't a passage. -/
def NoPassage (N W1 W2 q a1 a2 a3 : ℝ) : Prop := ¬ Passage vert (f.view N W1 W2) q (f.rot a1 a2 a3)
end Frame

/-! ### The constants

`e₂ × e₃ = k₁ e₁`, `e₃ × e₁ = k₂ e₂`, `e₁ × e₂ = k₃ e₃`, and `E₂`, `E₃` are the squared lengths of `e₂`, `e₃`, for the basis `tie`. -/

noncomputable def k1 : ℝ := -(24 + 38 * φ) / 11
noncomputable def k2 : ℝ := -24 + 14 * φ
noncomputable def k3 : ℝ := (-17 + 9 * φ) / 2
noncomputable def E2 : ℝ := 3 + 4 * φ
noncomputable def E3 : ℝ := 4 + 4 * φ

theorem k1_k2 : k1 * k2 = E3 := by unfold k1 k2 E3; linear_combination (-532 / 11) * golden_sq
theorem k1_k3 : k1 * k3 = E2 := by unfold k1 k3 E2; linear_combination (-171 / 11) * golden_sq

/-! ### The charts -/

/-- The larger degrees. -/
def max (d e : Deg) : Deg := ⟨Nat.max d.x0 e.x0, Nat.max d.x1 e.x1, Nat.max d.x2 e.x2, Nat.max d.x3 e.x3, Nat.max d.x4 e.x4⟩

/-- A chart with a given quaternion. The lists are `v₀ W₁` and `v₀ W₂`. -/
def base (f : Frame) (v0 : ℕ) (w1 w2 : List Mono) (q : List FTerm) (u : List (List Mono × Field.Pt)) (S : Dims) (regs : List (List (List FTerm)) := []) (mir : Option Field.Pt := none)
    (dv : Deg := ⟨0, 0, 0, 0, 0⟩) : Field.Chart where
  F := Field.golden
  vs := points
  vm := 72
  b0 := f.b1
  b1 := f.b2
  b2 := f.b3
  n0 := comb 0 [(int v0, f.b1), (w1, f.b2), (w2, f.b3)]
  n1 := comb 1 [(int v0, f.b1), (w1, f.b2), (w2, f.b3)]
  n2 := comb 2 [(int v0, f.b1), (w1, f.b2), (w2, f.b3)]
  q := q
  u0 := comb 0 u
  u1 := comb 1 u
  u2 := comb 2 u
  dn := S.dn
  du := S.du
  dr := S.dr
  regs := regs
  br := S.br
  den := S.den
  B := S.B
  d := match mir with
    | none => (S.dn.add (S.du.add S.du)).add (Deg.s S.E)
    | some _ => max ((S.dn.add (S.du.add S.du)).add (Deg.s S.E)) (dv.add ((S.du.add S.dn).add (S.du.add S.dn)))
  E := S.E
  mir := mir
  dv := dv

/-- A chart. The lists are `v₀ W₁`, `v₀ W₂`, `r₀ a₁`, `r₀ a₂` and `r₀ a₃`. -/
def Frame.chart (f : Frame) (v0 r0 : ℕ) (w1 w2 a1 a2 a3 : List Mono) (S : Dims) (regs : List (List (List FTerm)) := []) (mir : Option Field.Pt := none)
    (dv : Deg := ⟨0, 0, 0, 0, 0⟩) : Field.Chart :=
  base f v0 w1 w2 (scale (int (f.ku * r0)) (1, 0, 0)) [(a1, f.e1), (a2, f.e2), (a3, f.e3)] S regs mir dv

/-- The inequalities of the tube, for a pose with `N = 1`: `0 ≤ 3 / 8 W₁ - W₂`, `|D₁| ≤ 16 W₁² D₀`, `|D₂| ≤ 5 / 16 W₁ D₀` and `|D₃| ≤ 5 / 16 W₁ D₀`, times integers. -/
def tubeRegion (v0 r0 : ℕ) (w1 w2 a1 a2 a3 : List Mono) : List (List FTerm) :=
  let D0 := scale (int (v0 * r0)) (1, 0, 0) ++ scale (mul w2 a2) (3, 4, 0) ++ scale (mul w1 a3) (4, 4, 0)
  let D1 := scale (mul (int v0) a1) (11, 0, 0) ++ scale (mul w1 a2) (24, 38, 0) ++ scale (mul w2 a3) (-24, -38, 0)
  let D2 := scale (mul (int v0) a2) (1, 0, 0) ++ scale (mul (int r0) w2) (-1, 0, 0) ++ scale (mul w1 a1) (-24, 14, 0)
  let D3 := scale (mul (int v0) a3) (2, 0, 0) ++ scale (mul (int r0) w1) (-2, 0, 0) ++ scale (mul w2 a1) (17, -9, 0)
  [scale w1 (3, 0, 0) ++ scale w2 (-8, 0, 0),
   mulF (mul (int 176) (mul w1 w1)) D0 ++ mulF (int (-(v0 * v0))) D1, mulF (mul (int 176) (mul w1 w1)) D0 ++ mulF (int (v0 * v0)) D1,
   mulF (mul (int 5) w1) D0 ++ mulF (int (-(16 * v0))) D2, mulF (mul (int 5) w1) D0 ++ mulF (int (16 * v0)) D2,
   mulF (mul (int 5) w1) D0 ++ mulF (int (-(8 * v0))) D3, mulF (mul (int 5) w1) D0 ++ mulF (int (8 * v0)) D3]

/-- The charts for the view `b₁` and the rotation 1. With `tie`, boxes in the tube can be left out. -/
def Cap.chart (v0 r0 : ℕ) (w1 w2 a1 a2 a3 : List Mono) (S : Dims) (tie : Bool := false) : Field.Chart :=
  Frame.chart CompactDeltoidalHexecontahedron.tie v0 r0 w1 w2 a1 a2 a3 S (if tie then [tubeRegion v0 r0 w1 w2 a1 a2 a3] else [])

/-- The charts for the view `(1, 0, 0)` and the rotation 1. They use the condition of the cell for the mirror with the same normal. -/
def M.chart (v0 r0 : ℕ) (w1 w2 a1 a2 a3 : List Mono) (S : Dims) : Field.Chart :=
  axis.chart v0 r0 w1 w2 a1 a2 a3 S [] (some ((1, 0, 0), (0, 0, 0), (0, 0, 0))) ⟨0, 0, 1, 0, 0⟩

/-- The charts for the poses with the quaternion `(1 + d₁ e₁ + d₂ e₂ + d₃ e₃) (1 + W₁ e₃ + W₂ e₂)`. The lists are `v₀ W₁`, `v₀ W₂`, `r₀ d₁`, `r₀ d₂` and `r₀ d₃`. -/
def Tube.chart (v0 r0 : ℕ) (w1 w2 d1 d2 d3 : List Mono) (S : Dims) : Field.Chart :=
  base tie v0 w1 w2 (scale (int (2 * v0 * r0)) (1, 0, 0) ++ scale (mul w2 d2) (-6, -8, 0) ++ scale (mul w1 d3) (-8, -8, 0))
    [(mul (int v0) d1, tie.e1), (mul (int v0) d2, tie.e2), (mul (int v0) d3, tie.e3), (mul (int r0) w2, tie.e2), (mul (int r0) w1, tie.e3),
     (mul (mul (int (-1)) w2) d1, tie.b3), (mul (mul (int (-1)) w1) d1, tie.b2), (mul w1 d2, ((-6, -8, 0), (-2, -2, 0), (0, -2, 0))), (mul w2 d3, ((6, 8, 0), (2, 2, 0), (0, 2, 0)))] S

/-! ### The statements -/

section
variable {x : V5 ℝ} {S : Dims} {lo hi : V5 ℤ} {v0 r0 : ℕ} {w1 w2 a1 a2 a3 : List Mono}

theorem golden_is' : Field.golden.Is φ := golden_is golden_sq golden_pos

theorem base_nR {f : Frame} (hf : 0 < f.kn) (hv : 0 < v0) {q u regs mir dv} : (base f v0 w1 w2 q u S regs mir dv).nR φ x = ((f.kn : ℝ) * v0) • f.view 1 (sumR w1 x / v0) (sumR w2 x / v0) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hf' : (f.kn : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  refine (evR_comb _).trans ?_
  simp only [combR, Frame.view, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumR_int]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast; field_simp; ring

theorem base_uR {f : Frame} {q u regs mir dv} : (base f v0 w1 w2 q u S regs mir dv).uR φ x = combR φ x u := evR_comb _

theorem gR_smul (m n u : Fin 3 → ℝ) (α q c : ℝ) : Field.gR m (α • n) (c * q) (c • u) = (c * α) ^ 2 * Field.gR m n q u := by
  simp only [Field.gR, dotProduct_smul, smul_dotProduct, map_smul, smul_eq_mul]; ring

/-- **The charts.** The pose isn't a passage, or it is in a region that is treated elsewhere. -/
theorem Frame.chart_noPassage {f : Frame} {regs : List (List (List FTerm))} {mir : Option Field.Pt} {dv : Deg} (h : (f.chart v0 r0 w1 w2 a1 a2 a3 S regs mir dv).Ok lo hi)
    (hf : 0 < f.kn ∧ 0 < f.ku) (hv : 0 < v0) (hr : 0 < r0) (hx : In S.den lo hi x) (h0 : lo.x0 < S.den.x0 * x.x0) (hs : 0 < x.x0)
    (hcell : ∀ m ∈ mir, 0 ≤ mon x dv ∧ 0 ≤ gR (Pt.val φ m) (f.view 1 (sumR w1 x / v0) (sumR w2 x / v0)) 1 (f.rot (sumR a1 x / r0) (sumR a2 x / r0) (sumR a3 x / r0))) :
    (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ evR φ x p) ∨ f.NoPassage 1 (sumR w1 x / v0) (sumR w2 x / v0) 1 (sumR a1 x / r0) (sumR a2 x / r0) (sumR a3 x / r0) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hr' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk : (f.kn : ℝ) ≠ 0 := by exact_mod_cast hf.1.ne'
  have hk' : (f.ku : ℝ) ≠ 0 := by exact_mod_cast hf.2.ne'
  have hn : (f.chart v0 r0 w1 w2 a1 a2 a3 S regs mir dv).nR φ x = ((f.kn : ℝ) * v0) • f.view 1 (sumR w1 x / v0) (sumR w2 x / v0) := base_nR hf.1 hv
  have hq : (f.chart v0 r0 w1 w2 a1 a2 a3 S regs mir dv).qR φ x = ((f.ku : ℝ) * r0) * 1 := (evR_scale _ _).trans (by rw [sumR_int]; simp [Elt.val])
  have hu : (f.chart v0 r0 w1 w2 a1 a2 a3 S regs mir dv).uR φ x = ((f.ku : ℝ) * r0) • f.rot (sumR a1 x / r0) (sumR a2 x / r0) (sumR a3 x / r0) := by
    refine base_uR.trans ?_
    simp only [combR, rot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp; ring
  refine (Field.Chart.noPassage_of_test golden_is' h hx h0 hs fun m hm => ?_).imp id fun h hp => h ?_
  · obtain ⟨g, g'⟩ := hcell m hm
    refine ⟨g, ?_⟩
    rw [hn, hq, hu, gR_smul]
    exact mul_nonneg (sq_nonneg _) g'
  · rw [hn, hq, hu]
    exact passage_scale (mul_ne_zero hk hv') (mul_ne_zero hk' hr') hp

/-- The same, with names for the values of the lists. -/
theorem Frame.chart_use {f : Frame} {regs : List (List (List FTerm))} {mir : Option Field.Pt} {dv : Deg} (h : (f.chart v0 r0 w1 w2 a1 a2 a3 S regs mir dv).Ok lo hi) (x : V5 ℝ)
    (hf : 0 < f.kn ∧ 0 < f.ku) (hv : 0 < v0) (hr : 0 < r0) (hx : In S.den lo hi x) (h0 : lo.x0 < S.den.x0 * x.x0) (hs : 0 < x.x0) {W1 W2 b1 b2 b3 : ℝ}
    (e : sumR w1 x / v0 = W1 ∧ sumR w2 x / v0 = W2 ∧ sumR a1 x / r0 = b1 ∧ sumR a2 x / r0 = b2 ∧ sumR a3 x / r0 = b3)
    (hcell : ∀ m ∈ mir, 0 ≤ mon x dv ∧ 0 ≤ gR (Pt.val φ m) (f.view 1 W1 W2) 1 (f.rot b1 b2 b3)) :
    (∃ R ∈ regs, ∀ p ∈ R, 0 ≤ evR φ x p) ∨ f.NoPassage 1 W1 W2 1 b1 b2 b3 := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact Frame.chart_noPassage h hf hv hr hx h0 hs hcell

theorem Tube.chart_noPassage (h : (Tube.chart v0 r0 w1 w2 a1 a2 a3 S).Ok lo hi) (hv : 0 < v0) (hr : 0 < r0) (hx : In S.den lo hi x) (h0 : lo.x0 < S.den.x0 * x.x0) (hs : 0 < x.x0)
    {W1 W2 d1 d2 d3 : ℝ} (e1 : sumR w1 x / v0 = W1) (e2 : sumR w2 x / v0 = W2) (e3 : sumR a1 x / r0 = d1) (e4 : sumR a2 x / r0 = d2) (e5 : sumR a3 x / r0 = d3) :
    tie.NoPassage 1 W1 W2 (1 - E2 * (W2 * d2) - E3 * (W1 * d3)) (d1 + k1 * (W1 * d2 - W2 * d3)) (d2 + W2 - k2 * (W1 * d1)) (d3 + W1 + k3 * (W2 * d1)) := by
  have hv' : (v0 : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hr' : (r0 : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : (Tube.chart v0 r0 w1 w2 a1 a2 a3 S).nR φ x = (((2 : ℕ) : ℝ) * v0) • tie.view 1 W1 W2 := by rw [← e1, ← e2]; exact base_nR (f := tie) (by decide) hv
  rw [div_eq_iff hv'] at e1 e2
  rw [div_eq_iff hr'] at e3 e4 e5
  have hq : (Tube.chart v0 r0 w1 w2 a1 a2 a3 S).qR φ x = (2 * v0 * r0) * (1 - E2 * (W2 * d2) - E3 * (W1 * d3)) := by
    show evR φ x (_ ++ _ ++ _) = _
    simp only [evR_append, evR_scale, sumR_int, sumR_mul, Elt.val, e1, e2, e4, e5, E2, E3]
    push_cast; ring
  have hu : (Tube.chart v0 r0 w1 w2 a1 a2 a3 S).uR φ x =
      (2 * v0 * r0 : ℝ) • tie.rot (d1 + k1 * (W1 * d2 - W2 * d3)) (d2 + W2 - k2 * (W1 * d1)) (d3 + W1 + k3 * (W2 * d1)) := by
    refine base_uR.trans ?_
    simp only [combR, Frame.rot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sumR_mul, sumR_int, e1, e2, e3, e4, e5]
    have s := golden_sq
    funext i
    fin_cases i <;> simp [tie, Pt.val, Elt.val, k1, k2, k3]
    · linear_combination (-342 / 11 * v0 * r0 * (W1 * d2 - W2 * d3)) * s
    · linear_combination (v0 * r0 * (-266 / 11 * (W1 * d2 - W2 * d3) - 28 * W1 * d1 - 9 * W2 * d1)) * s
    · linear_combination (v0 * r0 * (456 / 11 * (W1 * d2 - W2 * d3) + 28 * W1 * d1 - 9 * W2 * d1)) * s
  refine ((Field.Chart.noPassage_of_test golden_is' h hx h0 hs fun m hm => absurd hm (by simp [Tube.chart, base])).resolve_left (by simp [Tube.chart, base])).imp fun hp => ?_
  rw [hn, hq, hu]
  exact passage_scale (by positivity) (by positivity) hp
end

end CompactDeltoidalHexecontahedron

end
