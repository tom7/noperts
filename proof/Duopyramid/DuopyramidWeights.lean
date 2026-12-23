module
public import Duopyramid.DuopyramidLayout

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

abbrev Weights := J → ℝ
def take3 (a b c : Cell) (w : Rows) : Weights := ![w a,w b,w c]
def amount (a : Cell) (i : I) (x : ℝ) := if a.1 = i then x else 0
def slack (a b c : Cell) (x : Weights) (i : I) :=
  1 - amount a i (x 0) - amount b i (x 1) - amount c i (x 2)

def rebuild (m : I → ℕ) (a b c : Cell) (x : Weights) : Rows := fun p =>
  (if p.2 = base m p.1 then slack a b c x p.1 else 0) +
  (if p = a then x 0 else 0) + (if p = b then x 1 else 0) + (if p = c then x 2 else 0)

def blend (m : I → ℕ) (a b c : Cell) (x : Weights) (i : I) (u : Scores) :=
  u (base m i) + amount a i (x 0) * (u a.2 - u (base m i)) +
    amount b i (x 1) * (u b.2 - u (base m i)) + amount c i (x 2) * (u c.2 - u (base m i))

variable {m : I → ℕ} {s : ℕ} {a b c : Cell}

theorem blend_eq (x : Weights) (u : Scores) (i : I) :
    applyRows u (rebuild m a b c x) i = blend m a b c x i u := by
  have entry (p : Cell) (z : ℝ) :
      ∑ j, (if (i,j) = p then z else 0)*u j = amount p i z * u p.2 := by
    obtain ⟨r,k⟩ := p
    by_cases h : r = i <;> simp [h,Ne.symm,amount,ite_mul]
  change ∑ j, rebuild m a b c x (i,j) * u j = _
  simp only [rebuild,add_mul,Finset.sum_add_distrib,entry]
  simp [ite_mul,slack,blend]
  ring

theorem sums (m : I → ℕ) (a b c : Cell) (x : Weights) (i : I) :
    ∑ j, rebuild m a b c x (i,j) = 1 := by
  simpa [applyRows,blend] using (blend_eq (m:=m) (a:=a) (b:=b) (c:=c) x (fun _ => 1) i)

theorem Layout.recovered (h : Layout m s a b c) (x : Weights) :
    take3 a b c (rebuild m a b c x) = x := by
  have ha := h.extra a (by simp)
  have hb := h.extra b (by simp)
  have hc := h.extra c (by simp)
  funext i
  fin_cases i <;> simp [take3,rebuild,ha,hb,hc,h.ab,h.ac,h.bc,h.ab.symm,h.ac.symm,h.bc.symm]

theorem Layout.supported (h : Layout m s a b c) (x : Weights) :
    Supported m (rebuild m a b c x) := by
  intro i j hn
  have neg := mt (h.bits i j).mpr hn
  simp only [not_or] at neg
  simp only [rebuild,ite_eq_right neg.1,ite_eq_right neg.2.1,ite_eq_right neg.2.2.1,ite_eq_right neg.2.2.2,add_zero]

theorem Layout.reconstruct (h : Layout m s a b c) {w : Rows} (hw : Supported m w)
    (tot : ∀ i, ∑ j, w (i,j) = 1) :
    rebuild m a b c (take3 a b c w) = w := by
  let v := rebuild m a b c (take3 a b c w)
  have eq : take3 a b c v = take3 a b c w := h.recovered _
  have va : v a = w a := congrFun eq 0
  have vb : v b = w b := congrFun eq 1
  have vc : v c = w c := congrFun eq 2
  funext ⟨i,j⟩
  have off (k) (ne : k ≠ base m i) : v (i,k) = w (i,k) := by
    by_cases on : bit (m i) k = 1
    · rcases ((h.bits i k).mp on).resolve_left ne with e|e|e <;> rw [e]
      exacts [va,vb,vc]
    · exact (h.supported _ _ _ on).trans (hw _ _ on).symm
  by_cases e : j = base m i
  · subst j
    have z : ∑ j, (v (i,j) - w (i,j)) = 0 := by
      rw [Finset.sum_sub_distrib,tot,show ∑ j, v (i,j) = 1 from sums _ _ _ _ _ _,sub_self]
    rw [Finset.sum_eq_single (base m i) (fun k _ ne => sub_eq_zero.mpr (off k ne)) (by simp)] at z
    exact sub_eq_zero.mp z
  exact off j e

theorem Layout.slack_eq (h : Layout m s a b c) (x : Weights) (i) :
    rebuild m a b c x (i,base m i) = slack a b c x i := by
  have ne (p) (e : p = a ∨ p = b ∨ p = c) : (i,base m i) ≠ p := by
    rintro rfl
    exact h.extra _ e rfl
  simp only [rebuild,ite_true,ite_eq_right (ne a (by simp)),ite_eq_right (ne b (by simp)),
    ite_eq_right (ne c (by simp)),add_zero]

end
end TriangularDuopyramid.Wiring
