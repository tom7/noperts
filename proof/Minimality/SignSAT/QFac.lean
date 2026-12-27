module

public import Minimality.SignSAT.TRule

@[expose] public section

/-!
# The shared SAT bridge, tie rows (7): the rule QFAC (family 45)

`Q(u; e1, e2)` is the sign of `det3 (d e1) (d e2) u`, the variable of the split rows.  If the edges `e1`, `e2` both lie in one
facet `A`, then `d e1 × d e2 = κ N_A`, so `Q = sign κ * sign ⟪N_A, u⟫`.  The sign of `κ` is forced, or it is the `kv` atom of two
opposite sides of a quadrilateral.  At a line view `⟪N_A, u⟫` is the facing `Fe`; at a tie view `u = N_t × d f` it is
`- det3 (N_t) (N_A) (d f)`, a `T` literal by the `lineS` table (and `0` for `A = t`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open Minimality Minimality.H21 Minimality.H29.SAT Minimality.H16T.SAT
namespace Minimality.SignSAT
variable [Shape]

/-- The sign of `det3 (d e1) (d e2) (N A)` for two edges of facet `A`. -/
def kapS (A e1 e2 : Nat) : S3 := if oppSides A e1 e2 then atomS (V.kv A e1 e2) else cS (Aconst A e1 e2)

variable [TieData]

/-- The sign of `⟪N A, u⟫` at the view of a `Q` variable. -/
def facU (kind key A : Nat) : S3 :=
  if kind = 0 then Fe key A
  else if A = key / 32 then zeroS
  else negS (lsS (lsT (key / 32) A).1 (lsT (key / 32) A).2 (key % 32))

/-- The rows of family 45 (tag `45 kind key e1 e2 A`): `zsum{-Q, κ * ⟪N A, u⟫}`. -/
def rows45 (kind key e1 e2 A : Nat) : List (List LitW) :=
  z4W (negSW (QS kind key e1 e2)) (liftS (mul3 (kapS A e1 e2) (facU kind key A))) zeroSW zeroSW

/-- The check of a family 45 row. -/
def chk45 (kind key e1 e2 A : Nat) (cl : List LitW) : Bool :=
  decide (A < Shape.nF) && inFe A e1 && inFe A e2 && (oppSides A e1 e2 || decide (Aconst A e1 e2 ≠ 0)) &&
  (decide (kind = 0 ∧ key < nV) || decide (kind = 1 ∧ key / 32 < Shape.nF ∧ key % 32 < 21)) &&
  anyCovW cl (rows45 kind key e1 e2 A)

omit [TieData] in
/-- `kapS` tells the truth. -/
private theorem kapS_sound [OriTabOK]
    {g : Geo} (hO : OriOK g) {A e1 e2 : Nat} (h : oppSides A e1 e2 = true ∨ Aconst A e1 e2 ≠ 0) :
    Sg3 (rho g) (kapS A e1 e2) (det3 (g.dv e1) (g.dv e2) (g.N A)) := by
  unfold kapS
  by_cases ho : oppSides A e1 e2 = true
  · simp only [ho, ite_true]
    exact Sg3_atomG g (v := V.kv A e1 e2) (by simp [rho])
  · have ho' : oppSides A e1 e2 = false := by simpa using ho
    simp only [ho', Bool.false_eq_true, ite_false]
    exact Sg3_of_mulpos (rho_proper g) (Aconst_sound hO A e1 e2 (h.resolve_left ho))

variable [ShapeOK] [OriTabOK] [TabOK] [LinesOK] [RuleData] [RuleOK] [TieOK]

/-- `facU` tells the truth. -/
private theorem facU_sound {g : Geo} (hG : GeoOK g) {kind key A : Nat} (hA : A < Shape.nF)
    (h : (kind = 0 ∧ key < nV) ∨ (kind = 1 ∧ key / 32 < Shape.nF ∧ key % 32 < 21)) :
    Sg3 (rho g) (facU kind key A) ⟪g.N A, qvVec g kind key⟫ := by
  rcases h with ⟨rfl, hk⟩ | ⟨rfl, ht, hf⟩
  · simpa [facU, qvVec] using Fe_sound hG hk hA
  · have e : ⟪g.N A, qvVec g 1 key⟫ = -det3 (g.N (key / 32)) (g.N A) (g.dv (key % 32)) := by
      simp only [qvVec, one_ne_zero, ite_false, ite_true, wf, inner_cross_det3']
      simp only [det3_expand]; ring
    rw [e]
    unfold facU
    rw [ite_eq_right one_ne_zero]
    by_cases hAt : A = key / 32
    · rw [ite_eq_left hAt, hAt]
      have : -det3 (g.N (key / 32)) (g.N (key / 32)) (g.dv (key % 32)) = 0 := by simp only [det3_expand]; ring
      rw [this]; exact Sg3_zeroG g
    · rw [ite_eq_right hAt]
      have s : Sg3 (rho g) _ _ := ls_sound hG.hF hG.hO (lsT_ok (key / 32) ht A hA (Ne.symm hAt)) hf
      exact s.neg

/-- **Soundness of family 45** (QFAC). -/
theorem chk45_sound {g : Geo} (hG : GeoOK g) {kind key e1 e2 A : Nat} {cl : List LitW}
    (h : chk45 kind key e1 e2 A cl = true) : HoldsW (rhoW g) cl := by
  unfold chk45 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, h1⟩, h2⟩, hk⟩, hv⟩, hcov⟩ := h
  refine anyCovW_holds (rhoW_proper g) hcov ?_
  have x1 := Bool.and_eq_true_iff.mp h1
  have x2 := Bool.and_eq_true_iff.mp h2
  have hu : ⟪g.N A, g.dv e1⟫ = 0 := hG.hF.zero A _ _ x1.1 x1.2
  have hw : ⟪g.N A, g.dv e2⟫ = 0 := hG.hF.zero A _ _ x2.1 x2.2
  have hP := rhoW_proper g
  refine z4W_sound (SgW_Q g kind key e1 e2).neg
    (sgW_rho_lift (fac_core3 (rho_proper g) (rho_gateOK g) hu hw (hG.hF.nn A hA) (kapS_sound hG.hO hk)
      (facU_sound hG hA hv))) (SgW_zero hP) (SgW_zero hP) ?_
  rw [Qv]; ring

end Minimality.SignSAT
