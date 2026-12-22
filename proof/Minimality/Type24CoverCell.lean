module

public import Minimality.Type24CoverOB1
public import Mathlib
public import Minimality.OB1DualCone

/-!
# OB1 cover certificates on shape cells, and the lex (tie) form

Extends `Minimality.CoverOB1.ob1_frame_cover` (one shape) in two directions.

1. **Cell form** (`ob1_cell_cover`).  A cell is a predicate `Kc` on frame coordinates
   `Y = frameY x v p q r`.  Rows `C t Y`, `M j o Y`, cut rows `Lc i Y` and the Farkas multipliers
   `α e t Y`, `μ e j Y`, `lam e i Y` depend on `Y`.  The dual-cone test of the combination `S e Y` is
   replaced by CONSTANT bounds (`dualOK_of_bounds`): `d e a ≤ S e Y a a` and `S e Y a b ≤ kk e a b`,
   with rational side checks on `(d, kk)` only.  So every per-cell obligation is a polynomial
   inequality `0 ≤ p Y` on the cell (polynomial whenever rows and multipliers are polynomial in `Y`).
   `pivLeaf_poly` turns the pivot-triple memberships (`ρ ∈ closure cellSet`, `σ ∈ closure convSet`)
   into polynomial inequalities in `Y`: weak determinant signs at `ρ Y`, `σ Y` plus strict signs at a
   witness (constant on a cell), via `CornerEQ.mem_closure_cellSet` / `mem_closure_convSet`.  `box_poly_nonneg` is the consumer for box cells: an explicit
   monomial expansion `p (c + t) = c0 + ∑ cα tᵅ` with `∑ |cα| hᵈᵉᵍ ᵅ ≤ c0` gives `0 ≤ p` on the box
   `|t i| ≤ h` (a Handelman certificate in the factors `h ± t i`; the identity is checked by `ring`,
   the bound by `norm_num`).
2. **Lex form** (`ob1_cover_lex`).  Instance rows are lex vectors of `L` levels (`LexPosL`): a row may
   be `0` at a level when a later level decides.  A failing lex row has a failure depth `dd ≤ L`
   (levels `< dd` zero, level `dd` negative, `dd = L`: all zero); the certificate for a choice of
   failing rows and depths may put multipliers of free sign on the zero levels, a nonnegative one on
   the negative level, and needs either `DualOK` (strict) or only the CLOSED dual cone (`ClosedOK`)
   plus a positive multiplier on some strictly negative level.

Design note: nopert229 notes/OB1-COVER-LEAN.md, section 6.
-/

set_option autoImplicit false

namespace Minimality.CoverCell

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace Topology
open Minimality.RimCell Minimality.Frame Minimality.CornerEQ Minimality.CoverOB1

/-! ### DualOK from constant bounds -/

/-- `DualOK` from constant bounds: diagonal entries `≥ d a`, off-diagonal entries `≤ kk a b`, where
`(d, kk)` pass the rational test (`kk a b ≤ 0` or `kk a b ^ 2 ≤ d a * d b`). -/
theorem dualOK_of_bounds (S : Fin 3 → Fin 3 → ℝ) (d : Fin 3 → ℝ) (kk : Fin 3 → Fin 3 → ℝ)
    (hd : ∀ a, 0 ≤ d a) (hd1 : ∃ a, 0 < d a)
    (hk : ∀ a b, a ≠ b → kk a b ≤ 0 ∨ kk a b ^ 2 ≤ d a * d b)
    (hSd : ∀ a, d a ≤ S a a) (hSk : ∀ a b, a ≠ b → S a b ≤ kk a b) : DualOK S := by
  refine ⟨fun a => (hd a).trans (hSd a), ?_, fun a b hab => ?_⟩
  · obtain ⟨a, ha⟩ := hd1
    exact ⟨a, ha.trans_le (hSd a)⟩
  · have hmono : Real.sqrt (d a * d b) ≤ Real.sqrt (S a a * S b b) :=
      Real.sqrt_le_sqrt (mul_le_mul (hSd a) (hSd b) (hd b) ((hd a).trans (hSd a)))
    rcases hk a b hab with h | h
    · exact (hSk a b hab).trans (h.trans (Real.sqrt_nonneg _))
    · exact (hSk a b hab).trans ((Real.le_sqrt_of_sq_le h).trans hmono)

/-! ### Polynomial positivity on a box (monomial bound = Handelman certificate) -/

/-- `∑ c * tᵉ` over a list of (coefficient, exponent vector) -/
noncomputable def monoEval {m : ℕ} (t : Fin m → ℝ) (L : List (ℝ × (Fin m → ℕ))) : ℝ :=
  (L.map fun c => c.1 * ∏ i, t i ^ c.2 i).sum

/-- `∑ |c| * h ^ |e|`: the bound of `|∑ c tᵉ|` on the box `|t i| ≤ h` -/
noncomputable def monoBound {m : ℕ} (h : ℝ) (L : List (ℝ × (Fin m → ℕ))) : ℝ :=
  (L.map fun c => |c.1| * h ^ (∑ i, c.2 i)).sum

theorem abs_mono_le {m : ℕ} (t : Fin m → ℝ) (h : ℝ) (ht : ∀ i, |t i| ≤ h) (e : Fin m → ℕ) :
    |∏ i, t i ^ e i| ≤ h ^ (∑ i, e i) := by
  rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [abs_pow]
  gcongr with i _
  exact ht i

theorem neg_monoBound_le {m : ℕ} (t : Fin m → ℝ) (h : ℝ) (ht : ∀ i, |t i| ≤ h)
    (L : List (ℝ × (Fin m → ℕ))) : -monoBound h L ≤ monoEval t L := by
  induction L with
  | nil => simp [monoEval, monoBound]
  | cons c L ih =>
    simp only [monoEval, monoBound, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := abs_mono_le t h ht c.2
    have h2 : -(|c.1| * h ^ (∑ i, c.2 i)) ≤ c.1 * ∏ i, t i ^ c.2 i := by
      have h3 := neg_abs_le (c.1 * ∏ i, t i ^ c.2 i)
      rw [abs_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg c.1)
      linarith
    linarith

/-- **Box positivity.**  `c0 + ∑ c tᵉ ≥ 0` on the box `|t i| ≤ h` when `∑ |c| h^|e| ≤ c0`. -/
theorem box_poly_nonneg {m : ℕ} (c0 h : ℝ) (L : List (ℝ × (Fin m → ℕ))) (hb : monoBound h L ≤ c0)
    (t : Fin m → ℝ) (ht : ∀ i, |t i| ≤ h) : 0 ≤ c0 + monoEval t L := by
  have := neg_monoBound_le t h ht L
  linarith

/-- the cell form used by the generator: `p (cen + t) = c0 + ∑ c tᵉ` (checked by `ring`) and the
rational bound give `0 ≤ p s` on the box `|s i - cen i| ≤ h`. -/
theorem box_nonneg_of_cert {m : ℕ} (p : (Fin m → ℝ) → ℝ) (cen : Fin m → ℝ) (c0 h : ℝ)
    (L : List (ℝ × (Fin m → ℕ))) (hid : ∀ t, p (cen + t) = c0 + monoEval t L)
    (hb : monoBound h L ≤ c0) (s : Fin m → ℝ) (hs : ∀ i, |s i - cen i| ≤ h) : 0 ≤ p s := by
  have := hid (s - cen)
  rw [add_sub_cancel] at this
  rw [this]
  exact box_poly_nonneg c0 h L hb _ hs

/-! ### Closure memberships from weak inequalities and a strict witness -/

variable {n : ℕ}

/-- **PIV leaf with polynomial obligations.**  Rim cycle `cyc` of vertex indices; all membership
conditions are determinant signs in the frame coordinates `Y = frameY x v p q r` (polynomial in the
shape): weak at `ρ`, `σ`, strict at the witnesses `q0`, `s0`. -/
theorem pivLeaf_poly (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (hinj : Function.Injective x) {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin n)
    (hcyc : Function.Injective cyc) (ρ σ q0 s0 : Fin 3 → ℝ)
    (hρ : ∀ i : ZMod k, ∀ w : Fin n, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 ≤ (Matrix.of ![frameY x v p q r (cyc (i + 1)) - frameY x v p q r (cyc i),
        frameY x v p q r w - frameY x v p q r (cyc i), ρ]).det)
    (hq0 : ∀ i : ZMod k, ∀ w : Fin n, w ≠ cyc i → w ≠ cyc (i + 1) →
      0 < (Matrix.of ![frameY x v p q r (cyc (i + 1)) - frameY x v p q r (cyc i),
        frameY x v p q r w - frameY x v p q r (cyc i), q0]).det)
    (hσ : ∀ i : ZMod k, 0 ≤ omega σ (frameY x v p q r (cyc (i + 1)) - frameY x v p q r (cyc i))
      (frameY x v p q r (cyc (i + 2)) - frameY x v p q r (cyc i)))
    (hs0 : ∀ i : ZMod k, 0 < omega s0 (frameY x v p q r (cyc (i + 1)) - frameY x v p q r (cyc i))
      (frameY x v p q r (cyc (i + 2)) - frameY x v p q r (cyc i)))
    (h : 0 < pairG (frameGram x v p q r) (pivC ρ σ)) : IsRupert (univ.image x) := by
  set Y := frameY x v p q r with hYdef
  have hY : Function.Injective Y := fun i j hij => by
    apply hinj
    rw [frame_eq x v p q r hE i, frame_eq x v p q r hE j]
    simp only [hYdef] at hij
    rw [hij]
  have hne : ∀ (w c : Fin n), Y w ≠ Y c → w ≠ c := fun w c h e => h (by rw [e])
  refine pivLeaf_frame x v p q r hE hk (Y ∘ cyc) (hY.comp hcyc)
    (fun i => mem_image.2 ⟨cyc i, mem_univ _, rfl⟩) ?_ ?_ h
  · refine CornerEQ.mem_closure_cellSet (q₀ := q0) ?_ ?_
    · intro i u hu h1 h2
      obtain ⟨w, -, rfl⟩ := mem_image.1 hu
      exact hq0 i w (hne _ _ h1) (hne _ _ h2)
    · intro i u hu h1 h2
      obtain ⟨w, -, rfl⟩ := mem_image.1 hu
      exact hρ i w (hne _ _ h1) (hne _ _ h2)
  · exact CornerEQ.mem_closure_convSet (q₀ := s0) (fun i => hs0 i) (fun i => hσ i)

/-! ### The cell form of the cover theorem -/

/-- the combination `∑ α C + ∑ μ M (e ·) - ∑ λ Lc` at the frame coordinates `Y` -/
def cellS {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] {Sh : Type*}
    (C : ι → Sh → Fin 3 → Fin 3 → ℝ) (Rw : κ → Type*) (M : ∀ j, Rw j → Sh → Fin 3 → Fin 3 → ℝ)
    (Lc : ν → Sh → Fin 3 → Fin 3 → ℝ) (e : ∀ j, Rw j) (α : ι → Sh → ℝ) (μ : κ → Sh → ℝ)
    (lam : ν → Sh → ℝ) (Y : Sh) (a b : Fin 3) : ℝ :=
  ∑ t, α t Y * C t Y a b + ∑ j, μ j Y * M j (e j) Y a b - ∑ i, lam i Y * Lc i Y a b

/-- **OB1 cover theorem on a cell.**  `Kc` is a set of frame-coordinate shapes.  The data (rows,
multipliers) are functions of `Y = frameY x v p q r`; per choice `e` the dual-cone test is by
constant bounds `(d e, kk e)` (rational checks `hd`, `hd1`, `hk`), and the cell obligations
`hα`, `hμ`, `hlam`, `hdiag`, `hoff` are inequalities `0 ≤ p Y` for `Y ∈ Kc` (polynomial when the data
are).  Then every OB1 shape of the cell whose leaves are wired (`hpiv`, `hleaf`; `hcut` for a cover
piece of the metric side) satisfies `P`. -/
theorem ob1_cell_cover {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (Kc : (Fin n → Fin 3 → ℝ) → Prop)
    (C : ι → (Fin n → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Rw : κ → Type*) [∀ j, Fintype (Rw j)]
    (M : ∀ j, Rw j → (Fin n → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Lc : ν → (Fin n → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (α : (∀ j, Rw j) → ι → (Fin n → Fin 3 → ℝ) → ℝ)
    (μ : (∀ j, Rw j) → κ → (Fin n → Fin 3 → ℝ) → ℝ)
    (lam : (∀ j, Rw j) → ν → (Fin n → Fin 3 → ℝ) → ℝ)
    (d : (∀ j, Rw j) → Fin 3 → ℝ) (kk : (∀ j, Rw j) → Fin 3 → Fin 3 → ℝ)
    (hd : ∀ e a, 0 ≤ d e a) (hd1 : ∀ e, ∃ a, 0 < d e a)
    (hk : ∀ e a b, a ≠ b → kk e a b ≤ 0 ∨ kk e a b ^ 2 ≤ d e a * d e b)
    (hα : ∀ Y, Kc Y → ∀ e t, 0 ≤ α e t Y) (hμ : ∀ Y, Kc Y → ∀ e j, 0 ≤ μ e j Y)
    (hlam : ∀ Y, Kc Y → ∀ e i, 0 ≤ lam e i Y)
    (hdiag : ∀ Y, Kc Y → ∀ e a, d e a ≤ cellS C Rw M Lc e (α e) (μ e) (lam e) Y a a)
    (hoff : ∀ Y, Kc Y → ∀ e a b, a ≠ b → cellS C Rw M Lc e (α e) (μ e) (lam e) Y a b ≤ kk e a b)
    (P : Prop) (x : Fin n → ℝ³) (v p q r : Fin n) (hK : Kc (frameY x v p q r))
    (hE : (frameE x v p q r).det ≠ 0)
    (hGo : ∀ a b, a ≠ b → frameGram x v p q r a b ≤ 0)
    (hcut : ∀ i, 0 ≤ pairG (frameGram x v p q r) (Lc i (frameY x v p q r)))
    (hpiv : ∀ t, 0 < pairG (frameGram x v p q r) (C t (frameY x v p q r)) → P)
    (hleaf : ∀ j, (∀ o, 0 < pairG (frameGram x v p q r) (M j o (frameY x v p q r))) → P) : P := by
  set Y := frameY x v p q r
  refine ob1_frame_cover P x v p q r hE hGo (fun i => Lc i Y) hcut (fun t => C t Y) hpiv Rw
    (fun j o => M j o Y) hleaf fun e => ⟨fun t => α e t Y, fun j => μ e j Y, fun i => lam e i Y,
      fun t => hα Y hK e t, fun j => hμ Y hK e j, fun i => hlam Y hK e i, ?_⟩
  exact dualOK_of_bounds _ (d e) (kk e) (hd e) (hd1 e) (hk e) (fun a => hdiag Y hK e a)
    (fun a b hab => hoff Y hK e a b hab)

/-! ### The lex (tie) form -/

/-- lex positivity of a vector of `L` levels: the first nonzero level is positive -/
def LexPosL {L : ℕ} (r : Fin L → ℝ) : Prop :=
  ∃ l : Fin L, (∀ l' : Fin L, l'.val < l.val → r l' = 0) ∧ 0 < r l

theorem lexPosL_three (a b c : ℝ) (h : 0 < a ∨ (a = 0 ∧ (0 < b ∨ (b = 0 ∧ 0 < c)))) :
    LexPosL ![a, b, c] := by
  rcases h with h | ⟨ha, h | ⟨hb, h⟩⟩
  · exact ⟨0, fun l hl => absurd hl (by simp), h⟩
  · refine ⟨1, fun l hl => ?_, h⟩
    fin_cases l
    · simpa using ha
    · simp at hl
    · simp at hl
  · refine ⟨2, fun l hl => ?_, h⟩
    fin_cases l
    · simpa using ha
    · simpa using hb
    · simp at hl

/-- the closed OB1 dual cone (pairing `≥ 0` on every OB1 metric) -/
def ClosedOK (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a, 0 ≤ S a a) ∧ ∀ a b, a ≠ b → (S a b + S b a) / 2 ≤ Real.sqrt (S a a * S b b)

/-- failure depth of a lex vector: levels below `dd` vanish, level `dd` is negative (`dd = L`: all
levels vanish) -/
theorem lex_fail {L : ℕ} (r : Fin L → ℝ) (h : ¬ LexPosL r) :
    ∃ dd : ℕ, dd ≤ L ∧ (∀ l : Fin L, l.val < dd → r l = 0) ∧ (∀ l : Fin L, l.val = dd → r l < 0) := by
  classical
  by_cases hex : ∃ m : ℕ, ∃ hm : m < L, r ⟨m, hm⟩ ≠ 0
  · refine ⟨Nat.find hex, ?_, fun l hl => ?_, fun l hl => ?_⟩
    · obtain ⟨hm, -⟩ := Nat.find_spec hex
      exact hm.le
    · have := Nat.find_min hex hl
      push Not at this
      exact this l.2
    · obtain ⟨hm, hne⟩ := Nat.find_spec hex
      have hl' : l = ⟨Nat.find hex, hm⟩ := Fin.ext hl
      subst hl'
      refine lt_of_le_of_ne (not_lt.1 fun hp => h ⟨_, fun l' hl' => ?_, hp⟩) hne
      have := Nat.find_min hex hl'
      push Not at this
      exact this l'.2
  · push Not at hex
    exact ⟨L, le_rfl, fun l _ => hex l.val l.2, fun l hl => absurd hl (ne_of_lt l.2)⟩

theorem pairG_sum2 {κ : Type*} [Fintype κ] (T : κ → Type*) [∀ j, Fintype (T j)]
    (G : Fin 3 → Fin 3 → ℝ) (μ : ∀ j, T j → ℝ) (F : ∀ j, T j → Fin 3 → Fin 3 → ℝ) :
    pairG G (fun a b => ∑ j, ∑ l, μ j l * F j l a b) = ∑ j, ∑ l, μ j l * pairG G (F j l) := by
  simp only [pairG, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- symmetrized row `(u wᵀ + w uᵀ) / 2` -/
noncomputable def symOuter (u w : Fin 3 → ℝ) (a b : Fin 3) : ℝ := (u a * w b + u b * w a) / 2

/-- at a symmetric `G` the symmetrized row has the same pairing as `outerM u w` -/
theorem pairG_symOuter (G : Fin 3 → Fin 3 → ℝ) (hsymm : ∀ a b, G a b = G b a) (u w : Fin 3 → ℝ) :
    pairG G (symOuter u w) = pairG G (outerM u w) := by
  simp only [pairG, symOuter, outerM, Fin.sum_univ_three, hsymm 1 0, hsymm 2 0, hsymm 2 1]
  ring

/-- **OB1 cover theorem, lex form.**  Instance rows are lex vectors `M j o l` (`l < L` levels); a leaf
needs every row of the instance lex positive.  For every choice `e` of a failing row per instance and
every failure depth `dd j ≤ L`, a certificate: `α, lam ≥ 0`; level multipliers `μ j l` vanishing above
the depth, `≥ 0` at the depth, FREE below it (those levels are `0`); and `DualOK` of the combination,
or only `ClosedOK` together with a positive multiplier at a (strictly negative) depth level. -/
theorem ob1_cover_lex {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] {L : κ → ℕ} (P : Prop)
    (G : Fin 3 → Fin 3 → ℝ) (hsymm : ∀ a b, G a b = G b a)
    (hquad : ∀ r : Fin 3 → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b)
    (hGo : ∀ a b, a ≠ b → G a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ pairG G (Lc i))
    (C : ι → Fin 3 → Fin 3 → ℝ) (hpiv : ∀ t, 0 < pairG G (C t) → P)
    (Rw : κ → Type*) [∀ j, Fintype (Rw j)] (M : ∀ j, Rw j → Fin (L j) → Fin 3 → Fin 3 → ℝ)
    (hleaf : ∀ j, (∀ o, LexPosL fun l => pairG G (M j o l)) → P)
    (hcert : ∀ (e : ∀ j, Rw j) (dd : κ → ℕ), (∀ j, dd j ≤ L j) →
      ∃ (α : ι → ℝ) (μ : ∀ j, Fin (L j) → ℝ) (lam : ν → ℝ),
        (∀ t, 0 ≤ α t) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ j l, dd j < l.val → μ j l = 0) ∧
        (∀ j l, l.val = dd j → 0 ≤ μ j l) ∧
        (DualOK (fun a b => ∑ t, α t * C t a b + ∑ j, ∑ l, μ j l * M j (e j) l a b -
            ∑ i, lam i * Lc i a b) ∨
          (ClosedOK (fun a b => ∑ t, α t * C t a b + ∑ j, ∑ l, μ j l * M j (e j) l a b -
            ∑ i, lam i * Lc i a b) ∧ ∃ j l, l.val = dd j ∧ 0 < μ j l))) :
    P := by
  classical
  by_contra hP
  have hC : ∀ t, pairG G (C t) ≤ 0 := fun t => not_lt.1 fun h => hP (hpiv t h)
  have hM : ∀ j, ∃ o, ¬ LexPosL fun l => pairG G (M j o l) := fun j => by
    by_contra h
    push Not at h
    exact hP (hleaf j h)
  choose e he using hM
  have hF : ∀ j, ∃ dd : ℕ, dd ≤ L j ∧ (∀ l : Fin (L j), l.val < dd → pairG G (M j (e j) l) = 0) ∧
      (∀ l : Fin (L j), l.val = dd → pairG G (M j (e j) l) < 0) := fun j => lex_fail _ (he j)
  choose dd hddL hz hneg using hF
  obtain ⟨α, μ, lam, hα, hlam, hab, hat, hS⟩ := hcert e dd hddL
  set S : Fin 3 → Fin 3 → ℝ := fun a b => ∑ t, α t * C t a b + ∑ j, ∑ l, μ j l * M j (e j) l a b -
    ∑ i, lam i * Lc i a b with hSdef
  have hterm : ∀ j l, μ j l * pairG G (M j (e j) l) ≤ 0 := fun j l => by
    rcases lt_trichotomy l.val (dd j) with h | h | h
    · rw [hz j l h, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (hat j l h) (hneg j l h).le
    · rw [hab j l h, zero_mul]
  have hpair : pairG G S = ∑ t, α t * pairG G (C t) + ∑ j, ∑ l, μ j l * pairG G (M j (e j) l) -
      ∑ i, lam i * pairG G (Lc i) := by
    have := pairG_add_sub G (fun a b => ∑ t, α t * C t a b)
      (fun a b => ∑ j, ∑ l, μ j l * M j (e j) l a b) (fun a b => ∑ i, lam i * Lc i a b)
    rw [pairG_sum, pairG_sum, pairG_sum2 (fun j => Fin (L j))] at this
    exact this
  have h1 : ∑ t, α t * pairG G (C t) ≤ 0 :=
    Finset.sum_nonpos fun t _ => mul_nonpos_of_nonneg_of_nonpos (hα t) (hC t)
  have h2 : ∑ j, ∑ l, μ j l * pairG G (M j (e j) l) ≤ 0 :=
    Finset.sum_nonpos fun j _ => Finset.sum_nonpos fun l _ => hterm j l
  have h3 : 0 ≤ ∑ i, lam i * pairG G (Lc i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (hcut i)
  rcases hS with hd | ⟨hcl, j0, l0, hl0, hμ0⟩
  · obtain ⟨hdiag, hex, hp⟩ := hd
    have hpos := trace_pos_sqrt G S hquad hGo hdiag hex hp
    have : pairG G S = ∑ a, ∑ b, G a b * S a b := rfl
    linarith
  · have hpsd : ∀ w : Fin 3 → ℝ, 0 ≤ ∑ a, ∑ b, w a * G a b * w b := fun w => by
      by_cases hw : w = 0
      · simp [hw]
      · exact (hquad w hw).le
    have hnn := OB1DualCone.trace_nonneg G S hsymm hpsd hGo hcl.1 hcl.2
    have hsw : ∑ a, ∑ b, G a b * S b a = pairG G S := by
      simp only [pairG, Fin.sum_univ_three, hsymm 0 1, hsymm 0 2, hsymm 1 2]; ring
    have hstrict : ∑ j, ∑ l, μ j l * pairG G (M j (e j) l) < 0 := by
      have hin : ∑ l, μ j0 l * pairG G (M j0 (e j0) l) < 0 := by
        have := Finset.sum_lt_sum (s := univ) (f := fun l => μ j0 l * pairG G (M j0 (e j0) l))
          (g := fun _ => (0 : ℝ)) (fun l _ => hterm j0 l)
          ⟨l0, mem_univ _, mul_neg_of_pos_of_neg hμ0 (hneg j0 l0 hl0)⟩
        simpa using this
      have := Finset.sum_lt_sum (s := univ) (f := fun j => ∑ l, μ j l * pairG G (M j (e j) l))
        (g := fun _ => (0 : ℝ)) (fun j _ => Finset.sum_nonpos fun l _ => hterm j l)
        ⟨j0, mem_univ _, hin⟩
      simpa using this
    linarith

/-- the lex form at a corner frame (`G = frameGram`, symmetric and positive definite). -/
theorem ob1_frame_cover_lex {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] {L : κ → ℕ} (P : Prop)
    (x : Fin n → ℝ³) (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (hGo : ∀ a b, a ≠ b → frameGram x v p q r a b ≤ 0)
    (Lc : ν → Fin 3 → Fin 3 → ℝ) (hcut : ∀ i, 0 ≤ pairG (frameGram x v p q r) (Lc i))
    (C : ι → Fin 3 → Fin 3 → ℝ) (hpiv : ∀ t, 0 < pairG (frameGram x v p q r) (C t) → P)
    (Rw : κ → Type*) [∀ j, Fintype (Rw j)] (M : ∀ j, Rw j → Fin (L j) → Fin 3 → Fin 3 → ℝ)
    (hleaf : ∀ j, (∀ o, LexPosL fun l => pairG (frameGram x v p q r) (M j o l)) → P)
    (hcert : ∀ (e : ∀ j, Rw j) (dd : κ → ℕ), (∀ j, dd j ≤ L j) →
      ∃ (α : ι → ℝ) (μ : ∀ j, Fin (L j) → ℝ) (lam : ν → ℝ),
        (∀ t, 0 ≤ α t) ∧ (∀ i, 0 ≤ lam i) ∧ (∀ j l, dd j < l.val → μ j l = 0) ∧
        (∀ j l, l.val = dd j → 0 ≤ μ j l) ∧
        (DualOK (fun a b => ∑ t, α t * C t a b + ∑ j, ∑ l, μ j l * M j (e j) l a b -
            ∑ i, lam i * Lc i a b) ∨
          (ClosedOK (fun a b => ∑ t, α t * C t a b + ∑ j, ∑ l, μ j l * M j (e j) l a b -
            ∑ i, lam i * Lc i a b) ∧ ∃ j l, l.val = dd j ∧ 0 < μ j l))) :
    P :=
  ob1_cover_lex P _ (frameGram_symm x v p q r) (frameGram_quad x v p q r hE) hGo Lc hcut C hpiv Rw M
    hleaf hcert

/-! ### Satisfiability: a tie that only the lex form closes

Identity metric; no pivots; one instance with one row of two levels: level 0 = `-(E01 + E10)`
(pairing `-2 G01`, zero exactly on the OB1 face `G01 = 0`), level 1 = `E00`.  Depth 0 (level 0
strictly negative) is certified only through the CLOSED cone (`S = -(E01 + E10)`, `ClosedOK`, positive
multiplier on the negative level); no strict `DualOK` certificate of `μ • level0` exists, so the strict
`ob1_cover` cannot use this row.  Depths 1, 2: `S = E00`. -/
example : True := by
  let G : Fin 3 → Fin 3 → ℝ := fun a b => if a = b then 1 else 0
  let M : Unit → Unit → Fin 2 → Fin 3 → Fin 3 → ℝ := fun _ _ l =>
    if l = 0 then !![0, -1, 0; -1, 0, 0; 0, 0, 0] else !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  refine ob1_cover_lex (L := fun _ => 2) True G (fun a b => by
      by_cases h : a = b
      · simp [G, h]
      · simp [G, h, Ne.symm h])
    (fun w hw => by
      have : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 > 0 := by
        by_contra h
        apply hw
        funext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      simp [G, Fin.sum_univ_three]; nlinarith)
    (by intro a b hab; simp [G, hab]) (ν := Empty) (fun i => i.elim) (fun i => i.elim)
    (ι := Empty) (fun i => i.elim) (fun i => i.elim) (fun _ => Unit) M (fun _ _ => trivial) ?_
  intro e dd hdd
  have h2 := hdd ()
  obtain h | h | h : dd () = 0 ∨ dd () = 1 ∨ dd () = 2 := by omega
  · refine ⟨fun i => i.elim, fun _ l => if l = 0 then 1 else 0, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun j l hl => ?_, fun j l hl => ?_, Or.inr ⟨⟨fun a => ?_, fun a b hab => ?_⟩,
      (), 0, by simp [h], by simp⟩⟩
    · have : l ≠ 0 := fun e => by subst e; simp [h] at hl
      simp [this]
    · dsimp only; split_ifs <;> norm_num
    · fin_cases a <;> simp [M]
    · fin_cases a <;> fin_cases b <;> simp at hab <;> simp [M]
  all_goals
    refine ⟨fun i => i.elim, fun _ l => if l = 1 then 1 else 0, fun i => i.elim, fun i => i.elim,
      fun i => i.elim, fun j l hl => ?_, fun j l hl => ?_, Or.inl (dualOK_of_sq _ ?_ ⟨0, ?_⟩ ?_)⟩
    · have : l ≠ 1 := fun e => by subst e; simp [h] at hl
      simp [this]
    · dsimp only; split_ifs <;> norm_num
    · intro a; fin_cases a <;> simp [M]
    · simp [M]
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab <;> simp [M]

end

end Minimality.CoverCell
