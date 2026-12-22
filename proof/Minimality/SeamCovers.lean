module

public import Minimality.EdgeTieBridge

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Minimality.EdgeTieBridge
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

variable {m : ℕ} {S : Fin m → Finset (Fin 7)}

/-- Reading of DESIGN284's "corner `c`, `B` below, `A` above" for an `EdgeInst`: the corner of
`DepthSepZ z I.a I.b` is `I.b`; the arc `b+1..a` lies in one of the sets, the arc `a+1..b-1` in the other
(DepthSepZ allows either orientation: first arc below or first arc above). -/
def InstShape (I : EdgeInst m 7 S) (c : Fin 7) (B A : Finset (Fin 7)) : Prop :=
  I.c I.b = c ∧
  (((∀ s : ℕ, 0 < s → s ≤ (I.a - I.b).val → I.c (I.b + s) ∈ B) ∧
      ∀ s : ℕ, (I.a - I.b).val < s → s < I.k → I.c (I.b + s) ∈ A) ∨
   ((∀ s : ℕ, 0 < s → s ≤ (I.a - I.b).val → I.c (I.b + s) ∈ A) ∧
      ∀ s : ℕ, (I.a - I.b).val < s → s < I.k → I.c (I.b + s) ∈ B))

theorem depthSepZ_of_shape (I : EdgeInst m 7 S) {c : Fin 7} {B A : Finset (Fin 7)}
    (h : InstShape I c B A) (z : Fin 7 → ℝ) (hB : ∀ i ∈ B, z i < z c) (hA : ∀ j ∈ A, z c < z j) :
    DepthSepZ (fun i => z (I.c i)) I.a I.b := by
  obtain ⟨hc, h | h⟩ := h
  · right
    refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
    · have := hB _ (h.1 s h0 h1); beta_reduce; rw [hc]; exact this
    · have := hA _ (h.2 s h0 h1); simpa [hc] using this
  · left
    refine ⟨fun s h0 h1 => ?_, fun s h0 h1 => ?_⟩
    · have := hA _ (h.1 s h0 h1); simpa [hc] using this
    · have := hB _ (h.2 s h0 h1); simpa [hc] using this

/-! Satisfiability: explicit instances. Rim `![5,2,0,4,6]` (k=5), corner index 0, arc end a=1 gives
"corner 5, {2} below, {0,4,6} above" (first arc below). -/
def instA : EdgeInst 9 7 (fun _ => ∅) where
  k := 5
  hk := by norm_num
  c := ![5, 2, 0, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := ∅
  Dn := ∅
  a := 1
  b := 0

example : InstShape instA 5 {2} {0, 4, 6} := by
  have hv : (instA.a - instA.b).val = 1 := by decide
  refine ⟨rfl, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

example : ∃ z : Fin 7 → ℝ, z 2 < z 0 ∧ z 2 < z 4 ∧ z 2 < z 6 ∧ z 5 < z 0 ∧ z 5 < z 4 ∧ z 5 < z 6 ∧
    z 2 = z 5 := ⟨fun i => if i = 2 ∨ i = 5 then 0 else 1, by norm_num⟩

end Minimality.EdgeTieBridge
