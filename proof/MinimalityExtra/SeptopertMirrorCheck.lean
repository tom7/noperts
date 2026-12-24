module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SeptopertOdd

/-!
# A checker for covers of the mirror-odd displacements of a solid

`P` are the integer coordinates of seven points with the symmetry of the Septopert (`famZ`).
A mirror-odd displacement (after subtraction of a rigid motion) is given by `a`, `b` in `ℝ³`, that is by six
real numbers.  `F6` is a linear form in these numbers with integer coefficients.  A `Tree` cuts the space of
all `(a, b)` along hyperplanes into cones.  At a leaf one view and one motion that depends linearly on
`(a, b)` open the solid for all displacements of the cone.  This means that some linear forms, the rows, are
positive on the cone; for each row the leaf has nonnegative multipliers that write it as a combination of the
inequalities of the cone.  `check` tests all this in integers, and `served_of_check` is its soundness.

The displacement served at `(a, b)` is `-oddD a b`.  `Tree.mirror` is the image of the tree under the mirror:
it serves the opposite displacements, so a tree for a half space and its mirror image are enough.
-/

@[expose] public section

namespace NearSept
open Minimality SymOpen SymReq

/-- An integer vector. -/
structure I3 where
  (x y z : ℤ)

/-- An integer linear form on `ℝ³ × ℝ³`. -/
structure F6 where
  (a b c d e f : ℤ)

namespace F6
def zero : F6 := ⟨0, 0, 0, 0, 0, 0⟩
def add (u v : F6) : F6 := ⟨u.a + v.a, u.b + v.b, u.c + v.c, u.d + v.d, u.e + v.e, u.f + v.f⟩
def smul (n : ℤ) (u : F6) : F6 := ⟨n * u.a, n * u.b, n * u.c, n * u.d, n * u.e, n * u.f⟩
def neg (u : F6) : F6 := ⟨-u.a, -u.b, -u.c, -u.d, -u.e, -u.f⟩
def eqb (u v : F6) : Bool :=
  decide (u.a = v.a) && decide (u.b = v.b) && decide (u.c = v.c) && decide (u.d = v.d) &&
    decide (u.e = v.e) && decide (u.f = v.f)

/-- The value of the form. -/
def ev (u : F6) (a b : ℝ³) : ℝ :=
  u.a * a 0 + u.b * a 1 + u.c * a 2 + u.d * b 0 + u.e * b 1 + u.f * b 2

variable (u v : F6) (n : ℤ) (a b : ℝ³)

theorem ev_zero : ev zero a b = 0 := by simp [ev, zero]
theorem ev_add : ev (add u v) a b = ev u a b + ev v a b := by simp only [ev, add]; push_cast; ring
theorem ev_smul : ev (smul n u) a b = n * ev u a b := by simp only [ev, smul]; push_cast; ring
theorem ev_neg : ev (neg u) a b = -ev u a b := by simp only [ev, neg]; push_cast; ring
theorem ev_neg_neg : ev u (-a) (-b) = -ev u a b := by simp only [ev, PiLp.neg_apply]; ring
theorem eq_of_eqb {u v : F6} (h : eqb u v = true) : u = v := by
  cases u; cases v
  simp only [eqb, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [mk.injEq]
  tauto
end F6

/-- The inequalities of a cone: `(u, true)` is `0 < u`, `(u, false)` is `0 ≤ u`. -/
abbrev Cone := List (F6 × Bool)

/-- `(a, b)` lies in the cone. -/
def Holds (a b : ℝ³) (K : Cone) : Prop :=
  ∀ k ∈ K, 0 ≤ k.1.ev a b ∧ (k.2 = true → 0 < k.1.ev a b)

/-- The combination of the forms of the cone with coefficients `l` (missing ones are 0). -/
def comb : List ℤ → Cone → F6
  | n :: l, k :: K => (k.1.smul n).add (comb l K)
  | _, _ => F6.zero

/-- No coefficient is negative. -/
def nonneg : List ℤ → Bool
  | [] => true
  | n :: l => decide (0 ≤ n) && nonneg l

/-- Some strict inequality has a positive coefficient. -/
def strict : List ℤ → Cone → Bool
  | n :: l, k :: K => (k.2 && decide (0 < n)) || strict l K
  | _, _ => false

theorem comb_nonneg {a b : ℝ³} : ∀ {l : List ℤ} {K : Cone}, Holds a b K → nonneg l = true →
    0 ≤ (comb l K).ev a b
  | [], _, _, _ => by simp [comb, F6.ev_zero]
  | _ :: _, [], _, _ => by simp [comb, F6.ev_zero]
  | n :: l, k :: K, hK, hl => by
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [comb, F6.ev_add, F6.ev_smul]
    have h1 := comb_nonneg (l := l) (K := K) (fun q hq => hK q (List.mem_cons_of_mem _ hq)) hl.2
    have h2 := (hK k List.mem_cons_self).1
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast hl.1
    positivity

theorem comb_pos {a b : ℝ³} : ∀ {l : List ℤ} {K : Cone}, Holds a b K → nonneg l = true →
    strict l K = true → 0 < (comb l K).ev a b
  | [], _, _, _, h => by simp [strict] at h
  | _ :: _, [], _, _, h => by simp [strict] at h
  | n :: l, k :: K, hK, hl, h => by
    simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [strict, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [comb, F6.ev_add, F6.ev_smul]
    have hK' : Holds a b K := fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have h2 := hK k List.mem_cons_self
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast hl.1
    rcases h with ⟨hs, hn⟩ | h
    · have h4 : (0 : ℝ) < n := by exact_mod_cast hn
      exact add_pos_of_pos_of_nonneg (mul_pos h4 (h2.2 hs)) (comb_nonneg hK' hl.2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h3 h2.1) (comb_pos hK' hl.2 h)

/-- The multipliers `ρ :: l` show that the row `r` is positive on the cone: `ρ r = Σ l k`. -/
def rowOK (K : Cone) (r : F6) : List ℤ → Bool
  | [] => false
  | ρ :: l => decide (0 < ρ) && nonneg l && strict l K && (r.smul ρ).eqb (comb l K)

theorem rowOK.pos {a b : ℝ³} {K : Cone} (hK : Holds a b K) {r : F6} : ∀ {l : List ℤ},
    rowOK K r l = true → 0 < r.ev a b
  | [], h => by simp [rowOK] at h
  | ρ :: l, h => by
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have h5 := comb_pos hK h2 h3
    rw [← F6.eq_of_eqb h4, F6.ev_smul] at h5
    exact pos_of_mul_pos_right h5 (by exact_mod_cast h1.le)

/-- How a vertex is caught: inside the triangle `a b c`, or it is the corner of the triangle with the other
corners `a`, `b`, with the multipliers for the two sides that end there. -/
inductive Catch
  | inner (a b c : Fin 7)
  | corner (a b : Fin 7) (l l' : List ℤ)

/-- The triangle that catches the vertex `c`. -/
def Catch.tri (c : Fin 7) : Catch → Fin 3 → Fin 7
  | inner a b d => ![a, b, d]
  | corner a b _ _ => ![c, a, b]

/-- A decomposition of a cone.
* `cut u s t`: `s` for the part `u ≤ 0`, `t` for the part `0 < u`.
* `empty l`: the cone is empty.
* `pos D B t`: all inequalities of the cone have the sum `S`; the rows of `B` write `D` times each coordinate
  as a combination of the inequalities, so `0 < S` except at 0; `t` may use this.
* `leaf w q o₀ o₁ o₂ t₀ t₁ t₂ C`: the view `w`, the motion with angular velocity `(o₀, o₁, o₂) / q` and
  velocity `(t₀, t₁, t₂) / q`, and for every vertex how it is caught. -/
inductive Tree
  | cut (u : F6) (s t : Tree)
  | empty (l : List ℤ)
  | pos (D : ℤ) (B : List (List ℤ)) (t : Tree)
  | leaf (w : I3) (q : ℤ) (o₀ o₁ o₂ t₀ t₁ t₂ : F6) (C : List Catch)

/-- The sum of the forms of a cone. -/
def total : Cone → F6
  | [] => F6.zero
  | k :: K => k.1.add (total K)

/-- The coordinates of `-oddD a b` at the vertex `c`, as linear forms. -/
def dispF : Fin 7 → Fin 3 → F6 :=
  ![![.zero, .zero, .zero],
    ![⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0, 0⟩],
    ![⟨-1, 0, 0, 0, 0, 0⟩, ⟨0, 0, -1, 0, 0, 0⟩, ⟨0, -1, 0, 0, 0, 0⟩],
    ![.zero, .zero, .zero],
    ![⟨0, 0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 0, 1, 0⟩, ⟨0, 0, 0, 0, 0, 1⟩],
    ![⟨0, 0, 0, -1, 0, 0⟩, ⟨0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 0, 0, -1, 0⟩],
    ![.zero, .zero, .zero]]

/-- Seven points with integer coordinates and the symmetry of the Septopert. -/
def famZ (a b c d h : ℤ) : Fin 7 → Fin 3 → ℤ :=
  ![![a, b, b], ![b, a, b], ![b, b, a], ![c, d, d], ![d, c, d], ![d, d, c], ![h, h, h]]

/-- `q d_c + ω × x_c + τ`, as linear forms. -/
def velF (P : Fin 7 → Fin 3 → ℤ) (q : ℤ) (o₀ o₁ o₂ t₀ t₁ t₂ : F6) (c : Fin 7) : Fin 3 → F6 :=
  ![((dispF c 0).smul q).add (((o₁.smul (P c 2)).add (o₂.smul (-P c 1))).add t₀),
    ((dispF c 1).smul q).add (((o₂.smul (P c 0)).add (o₀.smul (-P c 2))).add t₁),
    ((dispF c 2).smul q).add (((o₀.smul (P c 1)).add (o₁.smul (-P c 0))).add t₂)]

def I3.fn (w : I3) : Fin 3 → ℤ := ![w.x, w.y, w.z]

/-- The triple product of the side from `x_a` to `x_b`, a velocity, and the view, as a linear form. -/
def rowF (P : Fin 7 → Fin 3 → ℤ) (w : I3) (a b : Fin 7) (v : Fin 3 → F6) : F6 :=
  let n := icross w.fn (P b - P a)
  ((v 0).smul (n 0)).add (((v 1).smul (n 1)).add ((v 2).smul (n 2)))

/-- `c` lies strictly left of the side from `a` to `b`. -/
def left (P : Fin 7 → Fin 3 → ℤ) (w : I3) (c a b : Fin 7) : Bool :=
  decide (0 < idet (P b - P a) (P c - P a) w.fn)

def Catch.ok (P : Fin 7 → Fin 3 → ℤ) (K : Cone) (w : I3) (c : Fin 7) (v : Fin 3 → F6) : Catch → Bool
  | inner a b d => left P w d a b && left P w c a b && left P w c b d && left P w c d a
  | corner a b l l' => left P w b c a && rowOK K (rowF P w c a v) l && rowOK K (rowF P w b c v) l'

/-- All vertices `c`, `c + 1`, ... are caught. -/
def allOK (P : Fin 7 → Fin 3 → ℤ) (K : Cone) (w : I3) (v : Fin 7 → Fin 3 → F6) (C : List Catch) : Bool :=
  (List.finRange 7).all fun c => match C[c.val]? with
    | none => false
    | some k => k.ok P K w c (v c)

/-- `D` times the coordinate `i` is a combination of the inequalities. -/
def coordOK (K : Cone) (D : ℤ) (B : List (List ℤ)) : Bool :=
  (comb (B.getD 0 []) K).eqb ⟨D, 0, 0, 0, 0, 0⟩ && (comb (B.getD 1 []) K).eqb ⟨0, D, 0, 0, 0, 0⟩ &&
  (comb (B.getD 2 []) K).eqb ⟨0, 0, D, 0, 0, 0⟩ && (comb (B.getD 3 []) K).eqb ⟨0, 0, 0, D, 0, 0⟩ &&
  (comb (B.getD 4 []) K).eqb ⟨0, 0, 0, 0, D, 0⟩ && (comb (B.getD 5 []) K).eqb ⟨0, 0, 0, 0, 0, D⟩

/-- The test of a tree on a cone. -/
def check (P : Fin 7 → Fin 3 → ℤ) : Tree → Cone → Bool
  | .cut u s t, K => check P s ((u.neg, false) :: K) && check P t ((u, true) :: K)
  | .empty l, K => nonneg l && strict l K && (comb l K).eqb F6.zero
  | .pos D B t, K => !decide (D = 0) && coordOK K D B && check P t ((total K, true) :: K)
  | .leaf w q o₀ o₁ o₂ t₀ t₁ t₂ C, K => decide (0 < q) && !(decide (w.x = 0) && decide (w.y = 0) && decide (w.z = 0)) &&
      allOK P K w (velF P q o₀ o₁ o₂ t₀ t₁ t₂) C

/-! ## Soundness -/

variable {P : Fin 7 → Fin 3 → ℤ}

theorem comb_eq_zero {a b : ℝ³} : ∀ {l : List ℤ} {K : Cone}, (∀ k ∈ K, k.1.ev a b = 0) →
    (comb l K).ev a b = 0
  | [], _, _ => by simp [comb, F6.ev_zero]
  | _ :: _, [], _ => by simp [comb, F6.ev_zero]
  | n :: l, k :: K, hK => by
    rw [comb, F6.ev_add, F6.ev_smul, hK k List.mem_cons_self,
      comb_eq_zero fun q hq => hK q (List.mem_cons_of_mem _ hq)]
    simp

theorem total_nonneg {a b : ℝ³} : ∀ {K : Cone}, Holds a b K → 0 ≤ (total K).ev a b ∧
    ((total K).ev a b = 0 → ∀ k ∈ K, k.1.ev a b = 0)
  | [], _ => by simp [total, F6.ev_zero]
  | k :: K, hK => by
    obtain ⟨h1, h2⟩ := total_nonneg (K := K) fun q hq => hK q (List.mem_cons_of_mem _ hq)
    have h3 := (hK k List.mem_cons_self).1
    rw [total, F6.ev_add]
    refine ⟨add_nonneg h3 h1, fun h0 q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · linarith
    · exact h2 (by linarith) q hq

theorem total_pos {a b : ℝ³} (h0 : a ≠ 0 ∨ b ≠ 0) {K : Cone} (hK : Holds a b K) {D : ℤ} (hD : D ≠ 0)
    {B : List (List ℤ)} (h : coordOK K D B = true) : 0 < (total K).ev a b := by
  obtain ⟨h1, h2⟩ := total_nonneg hK
  refine lt_of_le_of_ne h1 fun e => ?_
  have hz := h2 e.symm
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  simp only [coordOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩ := h
  have key : ∀ {l : List ℤ} {u : F6}, (comb l K).eqb u = true → u.ev a b = 0 := fun hu => by
    rw [← F6.eq_of_eqb hu]; exact comb_eq_zero hz
  have k0 := key c0
  have k1 := key c1
  have k2 := key c2
  have k3 := key c3
  have k4 := key c4
  have k5 := key c5
  simp [F6.ev, hD'] at k0 k1 k2 k3 k4 k5
  rcases h0 with h0 | h0
  · exact h0 (by ext k; fin_cases k <;> simp [k0, k1, k2])
  · exact h0 (by ext k; fin_cases k <;> simp [k3, k4, k5])

/-- Three forms as a vector that depends on `(a, b)`. -/
noncomputable def vec (f₀ f₁ f₂ : F6) (a b : ℝ³) : ℝ³ := !₂[f₀.ev a b, f₁.ev a b, f₂.ev a b]

theorem row_ev (w : I3) (p r : Fin 7) (v : Fin 3 → F6) (a b : ℝ³) :
    (rowF P w p r v).ev a b =
      det3 (pts P r - pts P p) (vec (v 0) (v 1) (v 2) a b) (toR w.fn) := by
  unfold pts
  rw [toR_sub]
  simp only [rowF, F6.ev_add, F6.ev_smul]
  simp [det3, cross, toR, icross, vec, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem left_pos {w : I3} {c p r : Fin 7} (h : left P w c p r = true) :
    0 < det3 (pts P r - pts P p) (pts P c - pts P p) (toR w.fn) := by
  unfold pts
  rw [toR_sub, toR_sub, det3_toR]
  exact_mod_cast of_decide_eq_true h

/-- The velocity for the displacement `-(q / 2) oddD a b` is given by the forms `velF`. -/
theorem vel_ev (hP : ∃ p r s u h, P = famZ p r s u h) (q : ℤ) (o₀ o₁ o₂ t₀ t₁ t₂ : F6) (a b : ℝ³) (j : Fin 7) :
    openVel (permMat ps12) ss12 (pts P) ((-(q / 2 : ℝ)) • oddD a b) (vec o₀ o₁ o₂ a b)
      (vec t₀ t₁ t₂ a b) j =
    vec (velF P q o₀ o₁ o₂ t₀ t₁ t₂ (ss12 j) 0) (velF P q o₀ o₁ o₂ t₀ t₁ t₂ (ss12 j) 1)
      (velF P q o₀ o₁ o₂ t₀ t₁ t₂ (ss12 j) 2) a b := by
  obtain ⟨p, r, s, u, h, rfl⟩ := hP
  ext k
  rw [openVel, PiLp.sub_apply, PiLp.add_apply, PiLp.add_apply, permMat_apply]
  fin_cases j <;> fin_cases k <;>
    simp [velF, vec, F6.ev_add, F6.ev_smul, F6.ev_zero, dispF, oddD, ss12, ps12, pts, toR, famZ,
      cross] <;>
    simp [F6.ev] <;> ring

theorem Catch.ok.opening {K : Cone} {w : I3} {c : Fin 7} {v : Fin 3 → F6} {a b : ℝ³} (hK : Holds a b K) :
    ∀ {C : Catch}, C.ok P K w c v = true →
    0 < det3 (pts P (C.tri c 1) - pts P (C.tri c 0))
      (pts P (C.tri c 2) - pts P (C.tri c 0)) (toR w.fn) ∧
    LeftOf (pts P) (toR w.fn) (vec (v 0) (v 1) (v 2) a b) c (C.tri c 0) (C.tri c 1) ∧
    LeftOf (pts P) (toR w.fn) (vec (v 0) (v 1) (v 2) a b) c (C.tri c 1) (C.tri c 2) ∧
    LeftOf (pts P) (toR w.fn) (vec (v 0) (v 1) (v 2) a b) c (C.tri c 2) (C.tri c 0)
  | .inner p r s, h => by
    simp only [Catch.ok, Bool.and_eq_true] at h
    exact ⟨left_pos h.1.1.1, .inl (left_pos h.1.1.2), .inl (left_pos h.1.2), .inl (left_pos h.2)⟩
  | .corner p r l l', h => by
    simp only [Catch.ok, Bool.and_eq_true] at h
    have h0 := left_pos h.1.1
    refine ⟨h0, .inr ⟨.inl rfl, ?_⟩, .inl ?_, .inr ⟨.inr rfl, ?_⟩⟩
    · exact (row_ev w c p v a b) ▸ rowOK.pos hK h.1.2
    · have e : ∀ x y z u : ℝ³, det3 (z - y) (x - y) u = det3 (y - x) (z - x) u := by
        intro x y z u
        simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
      exact (e _ _ _ _).symm ▸ h0
    · exact (row_ev w r c v a b) ▸ rowOK.pos hK h.2

theorem leaf_served (hP : ∃ p r s u h, P = famZ p r s u h) {K : Cone} {w : I3} {q : ℤ} {o₀ o₁ o₂ t₀ t₁ t₂ : F6} {C : List Catch}
    (h : check P (.leaf w q o₀ o₁ o₂ t₀ t₁ t₂ C) K = true) {a b : ℝ³} (hK : Holds a b K) :
    Served (pts P) (-oddD a b) := by
  simp only [check, allOK, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨hq, hw⟩, hC⟩ := h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let T : Fin 7 → Fin 3 → Fin 7 := fun c => ((C[c.val]?).getD (.inner 0 0 0)).tri c
  have ho : Opening (permMat ps12) ss12 (toR w.fn) (fun j => T (ss12 j)) (pts P)
      ((-(q / 2 : ℝ)) • oddD a b) (vec o₀ o₁ o₂ a b) (vec t₀ t₁ t₂ a b) := by
    intro j
    rw [vel_ev hP]
    have h1 := hC (ss12 j) (List.mem_finRange _)
    rcases hs : C[(ss12 j).val]? with _ | k
    · simp [hs] at h1
    · simp only [hs] at h1
      have h2 := Catch.ok.opening hK h1
      simpa only [T, hs, Option.getD_some] using h2
  have h2 := ho.combo (α := 2 / q) (β := 0) (by positivity) le_rfl (by positivity) ho
  have e : (2 / q : ℝ) • ((-(q / 2 : ℝ)) • oddD a b) + (0 : ℝ) • ((-(q / 2 : ℝ)) • oddD a b) =
      -oddD a b := by
    rw [zero_smul, add_zero, smul_smul, ← neg_one_smul ℝ (oddD a b)]
    congr 1
    field_simp
  rw [e] at h2
  refine ⟨toR w.fn, _, _, _, fun h0 => hw ?_, h2⟩
  have e : ∀ k, toR w.fn k = 0 := fun k => by rw [h0]; rfl
  exact ⟨⟨by simpa [toR, I3.fn] using e 0, by simpa [toR, I3.fn] using e 1⟩,
    by simpa [toR, I3.fn] using e 2⟩

/-- **Soundness.**  If the test succeeds, then `-oddD a b` opens the solid for all `(a, b)` of the cone. -/
theorem served_of_check (hP : ∃ p r s u h, P = famZ p r s u h) {a b : ℝ³} (h0 : a ≠ 0 ∨ b ≠ 0) : ∀ {t : Tree} {K : Cone}, check P t K = true →
    Holds a b K → Served (pts P) (-oddD a b)
  | .cut u s t, K, h, hK => by
    simp only [check, Bool.and_eq_true] at h
    rcases le_or_gt (u.ev a b) 0 with hu | hu
    · refine served_of_check hP h0 h.1 fun k hk => ?_
      rcases List.mem_cons.mp hk with rfl | hk
      · simpa [F6.ev_neg] using hu
      · exact hK k hk
    · refine served_of_check hP h0 h.2 fun k hk => ?_
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨hu.le, fun _ => hu⟩
      · exact hK k hk
  | .empty l, K, h, hK => by
    simp only [check, Bool.and_eq_true] at h
    have h1 := comb_pos hK h.1.1 h.1.2
    rw [F6.eq_of_eqb h.2, F6.ev_zero] at h1
    exact absurd h1 (lt_irrefl _)
  | .pos D B t, K, h, hK => by
    simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    refine served_of_check hP h0 h.2 fun k hk => ?_
    rcases List.mem_cons.mp hk with rfl | hk
    · have := total_pos h0 hK h.1.1 h.1.2
      exact ⟨this.le, fun _ => this⟩
    · exact hK k hk
  | .leaf .., _, h, hK => leaf_served hP h hK

/-! ## The mirror image of a tree -/

/-- The triangle seen in the mirror: vertices exchanged, orientation reversed. -/
def Catch.mirror : Catch → Catch
  | inner a b c => inner (ss12 c) (ss12 b) (ss12 a)
  | corner a b l l' => corner (ss12 b) (ss12 a) l' l

/-- The mirror image of a tree, for the opposite displacements.  (Nothing has to be proved about it: `check`
is run on the result.) -/
def Tree.mirror : Tree → Tree
  | cut u s t => cut u.neg s.mirror t.mirror
  | empty l => empty l
  | pos D B t => pos (-D) B t.mirror
  | leaf w q o₀ o₁ o₂ t₀ t₁ t₂ C => leaf ⟨w.x, w.z, w.y⟩ q o₀ o₂ o₁ t₀.neg t₂.neg t₁.neg
      ([0, 2, 1, 3, 5, 4, 6].map fun i => ((C[i]?).getD (.inner 0 0 0)).mirror)

/-- A tree for the half space `0 ≤ u`, together with its mirror image, serves all odd displacements. -/
theorem oddServed_of_check (hP : ∃ p r s u h, P = famZ p r s u h) {u : F6} {t : Tree} (h : check P t [(u, false)] = true)
    (h' : check P t.mirror [(u.neg, false)] = true) : OddServed (pts P) := by
  intro a b h0
  have hn : -oddD (-a) (-b) = oddD a b := by
    funext j; ext k
    fin_cases j <;> fin_cases k <;> simp [oddD]
  have h0' : -a ≠ 0 ∨ -b ≠ 0 := by simpa using h0
  rw [← hn]
  rcases le_total 0 (u.ev (-a) (-b)) with hu | hu
  · exact served_of_check hP h0' h (by simpa [Holds] using hu)
  · exact served_of_check hP h0' h' (by simpa [Holds, F6.ev_neg] using hu)

end NearSept
