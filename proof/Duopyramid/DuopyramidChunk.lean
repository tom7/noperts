module

public import Duopyramid.DuopyramidLeaf

/-! Small chunks avoid a large expression per numeral and keep kernel
reduction shallow. The low byte is first, with a bias of 128. -/

@[expose] public section
namespace TriangularDuopyramid.Packed

def byte (n i : ℕ) : ℤ := (((n >>> (8*i)) &&& 255 : ℕ) : ℤ) - 128

def four (n i : ℕ) : Linear :=
  ⟨byte n i, byte n (i+1), byte n (i+2), byte n (i+3)⟩

def axis (n i : ℕ) : Axis :=
  ⟨four n i, four n (i+4), four n (i+8), four n (i+12)⟩

def readWitness (n : ℕ) : Witness := ⟨byte n 0, byte n 1, byte n 2, four n 3⟩

def readInput (n : ℕ) : Input :=
  ⟨four n 7, axis n 11, ⟨axis n 27, axis n 43, axis n 59, axis n 75⟩⟩

/-- Only the bottom 91 bytes are inspected. -/
noncomputable def record (w n : ℕ) := verify w (readInput n) (readWitness n)

def recordBits := 91*8

noncomputable def chunk (w n : ℕ) : ℕ → Bool
  | 0 => n == 0
  | k+1 => record w (n &&& (2^recordBits-1)) && chunk w (n >>> recordBits) k

def extract (n i : ℕ) := (n >>> (i*recordBits)) &&& (2^recordBits-1)

theorem chunk_record {w n k : ℕ} (ok : chunk w n k = true) (i : ℕ) (hi : i < k) :
    record w (extract n i) = true := by
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    rw [chunk,Bool.and_eq_true] at ok
    cases i with
    | zero => simpa [extract] using ok.1
    | succ i =>
      have h := ih ok.2 i (by omega)
      simpa only [extract,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add,Nat.succ_mul,
        add_comm recordBits] using h

end TriangularDuopyramid.Packed
