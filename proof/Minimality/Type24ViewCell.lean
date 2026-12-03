module

public import Minimality.Type24ViewGen

/-!
# Type24ViewCell

Generic view-cell lemma (OFFOB1-GENERAL-REVIEW R1): lexAny_of_cells computes U, Dn and the rim (rimOf) from facet-sign alternative groups and checks every choice with viewOK by decide; authoring #eval tools cellsDiag / cellsLint / cellsMin.  T5: a135_V53, k0g1_D36m_c3lt, k0gap_R4_W0 rebuilt from it in /mnt/nopert-data/scratch/viewcell/ViewCellT5.lean (108 -> 56 proof lines, same check time); not swapped in (optional slimmer forms change callers).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# ViewCell: a view lemma that derives the cell (U, Dn) and the rim from the facet signs (review item R1)

`lexAny_of_view` (Type24ViewGen) takes the cycle `c` and the facet sets `U`, `Dn` as data.  Here they are computed
from the facet sign facts: a facet is up (down) when its known level signs are lex-positive (lex-negative), and the
rim is the cycle of edges `S a ∩ S b` (`a` up, `b` down), found by a walk (`rimOf`).  The walk needs no soundness
proof: `viewOK` re-checks the computed cycle.  Facet facts come in alternative groups (CNF of fact lists), so one call
covers a case split on facet signs (each choice gets its own cell and rim); a weak sign `0 ≤ ⟪N t, ·⟫` is the group
`[[(t, l, .pos)], [(t, l, .zero)]]`.
-/


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.ViewCell

variable {x : Fin 7 → ℝ³}

/-! ## The computed cell and rim -/

/-- Facet `t` lex-up from the known level signs (or a whole-facet letter). -/
def upB (L : Fin 3 → Lev) (ff : List FacFact) (lf : List (Fin 9 × Bool)) (t : Fin 9) : Bool :=
  decide ((t, true) ∈ lf) || lexB (facSgnK L ff t 0) (facSgnK L ff t 1) (facSgnK L ff t 2)

/-- Facet `t` lex-down. -/
def dnB (L : Fin 3 → Lev) (ff : List FacFact) (lf : List (Fin 9 × Bool)) (t : Fin 9) : Bool :=
  decide ((t, false) ∈ lf) ||
    lexB (negO (facSgnK L ff t 0)) (negO (facSgnK L ff t 1)) (negO (facSgnK L ff t 2))

/-- The facets with property `p`. -/
def finOf (p : Fin 9 → Bool) : Finset (Fin 9) := Finset.univ.filter fun t => p t = true

/-- `v w` is a rim edge: `S a ∩ S b = {v, w}` for some up facet `a` and down facet `b`. -/
def edgeB (U Dn : Fin 9 → Bool) (v w : Fin 7) : Bool :=
  (List.finRange 9).any fun a => U a && (List.finRange 9).any fun b => Dn b &&
    (List.finRange 7).all fun q => (memS a q && memS b q) == (q == v || q == w)

def rimEdges (U Dn : Fin 9 → Bool) : List (Fin 7 × Fin 7) :=
  (List.finRange 7).flatMap fun v =>
    ((List.finRange 7).filter fun w => decide (v < w) && edgeB U Dn v w).map fun w => (v, w)

def nbrs (E : List (Fin 7 × Fin 7)) (v : Fin 7) : List (Fin 7) :=
  E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

/-- Walk the rim from `cur` (coming from `prev`) until back at `s`. -/
def walkC (E : List (Fin 7 × Fin 7)) (s : Fin 7) : ℕ → Fin 7 → Fin 7 → List (Fin 7)
  | 0, _, _ => []
  | n + 1, prev, cur =>
    match (nbrs E cur).find? (fun y => y != prev) with
    | none => []
    | some nx => if nx = s then [] else nx :: walkC E s n cur nx

/-- The rim cycle of a facet pattern (unchecked; `viewOK` checks it). -/
def rimOf (U Dn : Fin 9 → Bool) : List (Fin 7) :=
  match rimEdges U Dn with
  | [] => []
  | e :: _ => e.1 :: e.2 :: walkC (rimEdges U Dn) e.1 7 e.1 e.2

/-- A vertex list as a cycle. -/
def listCyc (l : List (Fin 7)) : ZMod (l.length - 1 + 1) → Fin 7 := fun i => l.getD i.val 0

/-- The view check with cell and rim computed from the facet facts `ff`. -/
def cellAutoOK (L : Fin 3 → Lev) (ff : List FacFact) (rf : List (List RimAtom)) (lf : List (Fin 9 × Bool))
    (lr : List (List (Fin 7 × Fin 7))) : Bool :=
  viewOK L (listCyc (rimOf (upB L ff lf) (dnB L ff lf))) (finOf (upB L ff lf)) (finOf (dnB L ff lf)) ff rf lf lr

/-- **The cells check**: every choice of one alternative per facet-fact group passes `cellAutoOK`. -/
def cellsOK (L : Fin 3 → Lev) (ffs : List (List (List FacFact))) (rf : List (List RimAtom))
    (lf : List (Fin 9 × Bool)) (lr : List (List (Fin 7 × Fin 7))) : Bool :=
  (choices ffs).all fun ch => cellAutoOK L ch.flatten rf lf lr

/-- Diagnostics for `#eval` while writing a letter: per choice, the up facets, the down facets, the computed rim,
and the results of the cell check and of the rim check. -/
def cellsDiag (L : Fin 3 → Lev) (ffs : List (List (List FacFact))) (rf : List (List RimAtom))
    (lf : List (Fin 9 × Bool)) (lr : List (List (Fin 7 × Fin 7))) :
    List (List (Fin 9) × List (Fin 9) × List (Fin 7) × Bool × Bool) :=
  (choices ffs).map fun ch =>
    let ff := ch.flatten
    let r := rimOf (upB L ff lf) (dnB L ff lf)
    ((List.finRange 9).filter (upB L ff lf), (List.finRange 9).filter (dnB L ff lf), r,
      cellOK L (listCyc r) (finOf (upB L ff lf)) (finOf (dnB L ff lf)) ff lf, rimOK L (listCyc r) rf lr)

/-- Fact lint for `#eval`: the indices of the facet groups, rim level clauses and lex rim clauses that can be
dropped with `cellsOK` still true (each tested alone). -/
def cellsLint (L : Fin 3 → Lev) (ffs : List (List (List FacFact))) (rf : List (List RimAtom))
    (lf : List (Fin 9 × Bool)) (lr : List (List (Fin 7 × Fin 7))) : List ℕ × List ℕ × List ℕ :=
  ((List.range ffs.length).filter fun i => cellsOK L (ffs.eraseIdx i) rf lf lr,
   (List.range rf.length).filter fun i => cellsOK L ffs (rf.eraseIdx i) lf lr,
   (List.range lr.length).filter fun i => cellsOK L ffs rf lf (lr.eraseIdx i))

/-- Greedy drop (left to right) of items of `l` keeping `ok` true: the kept indices. -/
def greedyKeep {α : Type} (ok : List α → Bool) (l : List α) : List ℕ :=
  ((List.range l.length).foldl (fun (keep : List ℕ) i =>
    let keep' := keep.erase i
    if ok (keep'.filterMap fun j => l[j]?) then keep' else keep) (List.range l.length))

/-- Greedy joint lint for `#eval`: kept facet groups, then kept rim level clauses, then kept lex rim clauses
(each pass with the earlier drops applied). -/
def cellsMin (L : Fin 3 → Lev) (ffs : List (List (List FacFact))) (rf : List (List RimAtom))
    (lf : List (Fin 9 × Bool)) (lr : List (List (Fin 7 × Fin 7))) : List ℕ × List ℕ × List ℕ :=
  let kf := greedyKeep (fun f => cellsOK L f rf lf lr) ffs
  let ffs' := kf.filterMap fun j => ffs[j]?
  let kr := greedyKeep (fun r => cellsOK L ffs' r lf lr) rf
  let rf' := kr.filterMap fun j => rf[j]?
  (kf, kr, greedyKeep (fun q => cellsOK L ffs' rf' lf q) lr)

/-! ## Soundness -/

theorem allP_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllP P l
  | [], _ => trivial
  | [a], h => h a (List.mem_singleton_self a)
  | _ :: _ :: _, h =>
    ⟨h _ List.mem_cons_self, allP_of_forall (fun c hc => h c (List.mem_cons_of_mem _ hc))⟩

theorem facFacts_flatten (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³)
    {ch : List (List FacFact)} (h : ∀ a ∈ ch, FacFacts F L fr a) : FacFacts F L fr ch.flatten :=
  allP_of_forall fun p hp => by
    obtain ⟨l, hl, hpl⟩ := List.mem_flatten.1 hp
    exact AllP.mem (h l hl) p hpl

/-- **Generic view-cell lemma**: levels `L` (vectors `(L l).vec F (fr l)`), facet facts in alternative groups
`ffs` (CNF of fact lists), rim level facts `rf` (CNF), whole-facet letters `lf`, lex rim facts `lr` (CNF), and
`cellsOK … = true` (by `decide`): for each choice of alternatives, the up/down facets are those with lex-positive /
lex-negative known signs, the rim is computed, and `viewOK` is checked.  No cycle, `U` or `Dn` is supplied. -/
theorem lexAny_of_cells (F : S0xFac 9 s0x_S24 x) (L : Fin 3 → Lev) (fr : Fin 3 → ℝ³)
    (ffs : List (List (List FacFact))) (hff : CnfP (FacFacts F L fr) ffs)
    (rf : List (List RimAtom)) (hrf : RimFacts F L fr rf) (lf : List (Fin 9 × Bool))
    (hlf : LexFacFacts F L fr lf) (lr : List (List (Fin 7 × Fin 7))) (hlr : LexRimFacts F L fr lr)
    (hok : cellsOK L ffs rf lf lr = true) : Gen.LexAny F := by
  obtain ⟨ch, hch, hall⟩ := exists_choice hff.forall
  exact lexAny_of_view F L fr _ _ _ ch.flatten (facFacts_flatten F L fr hall) rf hrf lf hlf lr hlr
    (List.all_eq_true.1 hok ch hch)

/-- A weak facet sign as an alternative group `[[(t, l, .pos)], [(t, l, .zero)]]`. -/
theorem alt_nonneg {a : ℝ} (h : 0 ≤ a) : 0 < a ∨ a = 0 := h.lt_or_eq.imp id Eq.symm

/-- A weak facet sign as an alternative group `[[(t, l, .neg)], [(t, l, .zero)]]`. -/
theorem alt_nonpos {a : ℝ} (h : a ≤ 0) : a < 0 ∨ a = 0 := h.lt_or_eq

end Minimality.T24.ViewCell
