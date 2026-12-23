module

public import Duopyramid.DuopyramidOrbit

/-! Certificates for the affine systems whose determinant vanishes.
Coordinates are homogeneous, so all arithmetic stays in ℤ. -/
@[expose] public section
namespace TriangularDuopyramid.Packed.Static

def applyZ (v p : Linear) := v.a*p.a + v.b*p.b + v.c*p.c + v.d*p.d

def annihilates (s : ℕ) (p : Linear) :=
  let a := (box s).axis
  applyZ a.a p = 0 ∧ applyZ a.b p = 0 ∧ applyZ a.c p = 0 ∧ applyZ a.d p = 0

def admissible (s : ℕ) (p : Linear) :=
  0 ≤ p.b ∧ p.b ≤ p.a ∧ 0 ≤ p.c ∧ p.c ≤ p.a ∧ 0 ≤ p.d ∧ p.d ≤ p.a ∧
  (digit s 6 = digit s 7 → p.c ≤ p.b) ∧ (digit s 7 = digit s 8 → p.d ≤ p.c)

def vector (s : ℕ) (p : Linear) (i k : ℕ) := applyZ (row s i k) p

def labels (s : ℕ) (p : Linear) (code : ℕ) :=
  (List.range 6).all fun i => decide (digit code i < 6) &&
    (List.range 4).all fun k => vector s p i k == p.a * coordinate (digit code i) k

def count (code j start : ℕ) :=
  ((List.range 3).filter fun i => digit code (start+i) == j).length

def original (code : ℕ) :=
  (List.range 6).all fun j => count code j 0 + count code j 3 == 1

def repeated (code : ℕ) :=
  (List.range 6).all fun j => count code j 0 == count code j 3

/-- 36 times the square of the denominator times the lifted covariance,
with the two factors of √3 implicit. -/
def gram (s : ℕ) (p : Linear) (j k : ℕ) :=
  let v := vector s p
  let sum (f : ℕ → ℤ) := ((List.range 6).map f).sum
  6 * sum (fun i => v i j * v i k) - sum (fun i => v i j) * sum (fun i => v i k)

def energyTest (s : ℕ) (p : Linear) :=
  let g := gram s p
  let tr := g 0 0 + 3*g 1 1 + g 2 2 + 3*g 3 3
  let a := 144*p.a^2 - tr - g 0 0
  let b := 144*p.a^2 - tr - 3*g 1 1
  0 ≤ a ∧ 0 ≤ b ∧ 3*(g 0 1)^2 ≤ a*b

def classified (s : ℕ) (p : Linear) :=
  (∃ code, labels s p code = true ∧
    (original code = true ∨ repeated code = true)) ∨ energyTest s p

def Special (s : ℕ) :=
  ∃ p : Linear, annihilates s p ∧
    ((p.a = 0 ∧ (p.b ≠ 0 ∨ p.c ≠ 0 ∨ p.d ≠ 0)) ∨
     (0 < p.a ∧ (admissible s p → classified s p)))

instance (s : ℕ) (p : Linear) : Decidable (annihilates s p) := by
  unfold annihilates; dsimp only; infer_instance
instance (s : ℕ) (p : Linear) : Decidable (admissible s p) := by
  unfold admissible; infer_instance
instance (s : ℕ) (p : Linear) : Decidable (energyTest s p) := by
  unfold energyTest; dsimp only; infer_instance

def test (s data : ℕ) :=
  let p := four data 0
  let code := data >>> 32
  decide (annihilates s p) &&
    (decide (p.a = 0 ∧ (p.b ≠ 0 ∨ p.c ≠ 0 ∨ p.d ≠ 0)) ||
      (decide (0 < p.a) && (!decide (admissible s p) ||
        (labels s p code && (original code || repeated code)) || decide (energyTest s p))))

theorem test_sound {s data : ℕ} (ok : test s data = true) : Special s := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,decide_eq_false_iff_not] at ok
  refine ⟨four data 0,ok.1,?_⟩
  rcases ok.2 with h|⟨hp,(h|h)|h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hp,fun a => (h a).elim⟩
  · exact Or.inr ⟨hp,fun _ => Or.inl ⟨_,h⟩⟩
  · exact Or.inr ⟨hp,fun _ => Or.inr h⟩

def specialCodes (i t : ℕ) :=
  let g := Enum.stabilizer t
  (Enum.triples (3-i)).filterMap fun u =>
    if g.all (fun p => decide (u ≤ Enum.act p u)) then
      let s := Enum.encode t u
      if Enum.det s == 0 then some s else none
    else none

def batch (xs : List (ℕ × ℕ)) := xs.all fun x => test x.1 x.2
def All (l : List ℕ) := ∀ s ∈ l, Special s

theorem checked {xs : List (ℕ × ℕ)} (ok : batch xs = true) :
    All (xs.map Prod.fst) := by
  intro s hs
  obtain ⟨⟨n,f⟩,h,rfl⟩ := List.mem_map.mp hs
  exact test_sound (List.all_eq_true.mp ok _ h)

theorem merge {l r : List ℕ} (hl : All l) (hr : All r) : All (l ++ r) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (hl s) (hr s)

end TriangularDuopyramid.Packed.Static
