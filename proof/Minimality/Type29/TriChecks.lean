module

public import Minimality.PSVC

@[expose] public section

/-!
# Kernel checks for the type-29 triples

The outer GRAM check only observes whether a candidate order gives positive or
negative evidence against each of the other two views. Compute the distinct
pairs of flags once per instance and check those in the permutation loop.
For the inner checks, search the candidate bucket indexed by the first point.
-/

namespace Minimality.PL29

open Minimality.PSVC

/-- Positive and negative GRAM evidence for an order. -/
def gramEvidence {p : ℕ} (E : List (List (Fin p × Fin p))) (L : List (Fin p)) :
    Bool × Bool :=
  (E.any (evPos L), E.any (evNeg L))

abbrev TriEvidence := List ((Bool × Bool) × (Bool × Bool))

def triEvidence {p : ℕ} (EA E : List (List (Fin p × Fin p)))
    (B : List (List (Fin p))) : TriEvidence :=
  (B.map fun L => (gramEvidence EA L, gramEvidence E L)).eraseDups

def gramEvidenceConflict (a b : Bool × Bool) : Bool :=
  (a.1 || b.1) && (a.2 || b.2)

/-- Check the pairwise conflicts using the distinct evidence at the inner views. -/
def triEvidenceOK {p : ℕ} (EB EC : List (List (Fin p × Fin p)))
    (V W : TriEvidence) (L : List (Fin p)) : Bool :=
  V.all fun v => gramEvidenceConflict v.1 (gramEvidence EB L) ||
    W.all fun w => gramEvidenceConflict w.1 (gramEvidence EC L) || gramEvidenceConflict w.2 v.2

theorem triEvidenceOK_sound {p : ℕ} {EA EB EC : List (List (Fin p × Fin p))}
    {Bv Bw : List (List (Fin p))} {V W : TriEvidence}
    (hv : triEvidence EA EC Bv = V) (hw : triEvidence EA EB Bw = W)
    {L : List (Fin p)} (h : triEvidenceOK EB EC V W L = true) :
    triOK EA EB EC Bv Bw L = true := by
  simp only [triOK, Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro b hb
  have hb' : (gramEvidence EA b, gramEvidence EC b) ∈ V := by
    rw [← hv, triEvidence, List.mem_eraseDups]
    exact List.mem_map_of_mem hb
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ hb') with huv | hw'
  · exact Bool.or_eq_true_iff.mpr (Or.inl huv)
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.all_eq_true.mpr
    intro c hc
    have hc' : (gramEvidence EA c, gramEvidence EB c) ∈ W := by
      rw [← hw, triEvidence, List.mem_eraseDups]
      exact List.mem_map_of_mem hc
    exact List.all_eq_true.mp hw' _ hc'

private theorem orderCheck_sound (a : Fin 7) {base checked target : List (Fin 7) → Bool}
    (sound : ∀ L, checked L = true → target L = true)
    (h : (((List.finRange 7).erase a).permutations'.all fun L =>
      base (a :: L) || checked (a :: L)) = true) :
    (((List.finRange 7).erase a).permutations'.all fun L =>
      base (a :: L) || target (a :: L)) = true := by
  apply List.all_eq_true.mpr
  intro L hL
  exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp h L hL)).imp_right
    (sound (a :: L)))

theorem triOuterCheck_sound {m : ℕ} (a : Fin 7)
    (D : List (Fin 7 → SignType)) (R : List (SVC.Rim m 7))
    {EA EB EC : List (List (Fin 7 × Fin 7))} {Bv Bw : List (List (Fin 7))}
    {V W : TriEvidence} (hv : triEvidence EA EC Bv = V) (hw : triEvidence EA EB Bw = W)
    (h : (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D EA (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        triEvidenceOK EB EC V W (a :: L)) = true) :
    (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D EA (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        triOK EA EB EC Bv Bw (a :: L)) = true :=
  orderCheck_sound a (base := fun L => exclOK [] D EA L || R.any (fun ρ => SVC.rimOK ρ L))
    (fun _ => triEvidenceOK_sound hv hw) h

theorem triInnerCheck_sound {m : ℕ} (a : Fin 7)
    (D : List (Fin 7 → SignType)) (E : List (List (Fin 7 × Fin 7))) (R : List (SVC.Rim m 7))
    (buckets : Fin 7 → List (List (Fin 7)))
    (h : (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D E (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        (buckets a).contains (a :: L)) = true) :
    (((List.finRange 7).erase a).permutations'.all fun L =>
      exclOK [] D E (a :: L) || R.any (fun ρ => SVC.rimOK ρ (a :: L)) ||
        ((List.finRange 7).flatMap buckets).contains (a :: L)) = true :=
  orderCheck_sound a (base := fun L => exclOK [] D E L || R.any (fun ρ => SVC.rimOK ρ L))
    (fun _ hm => List.contains_iff_mem.mpr <|
      List.mem_flatMap_of_mem (List.mem_finRange a) (List.contains_iff_mem.mp hm)) h

end Minimality.PL29
