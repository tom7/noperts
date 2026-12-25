import MinimalityExtra.FamilyCubeMargin

/-!
Native executable that checks the 49 cubes of the family of the Septopert and, if they are all valid, constructs a
proof of `NearSept.Cube.CubeTablesValidFor 800`.  By `MinimalityExtra.symmetricNopertsAreUniqueWithin_of_tables` and
`MinimalityExtra.septopertFamilyIsUniqueWithin120_of_tables` (Lean proofs) this gives
`MinimalityExtra.SymmetricNopertsAreUniqueWithin` and `MinimalityExtra.SeptopertFamilyIsUniqueWithin120`.  (Those
theorems are not imported here, so that this program does not have to link `MinimalityExtra`.)

Usage:
  checkSeptopertFamilyWithin <directory>
    Checks all cubes.  On success it prints
      instantiated: CubeTablesValidFor 800
  checkSeptopertFamilyWithin <directory> <x> <y> <z> [<file>]
    Checks the cube with centre (x, y, z), with the table <file> if it is given.

The directory holds one file `<x>_<y>_<z>.cube` for each cube.  The data is untrusted.  Numbers are written in base 128,
lowest digit first, with 128 added to all digits but the last; `x < 0` is coded as `-2x - 1` and `x ≥ 0` as `2x`.
A file is the first row, then the tree: 0 for `empty`; 1, the view, seven codes for the triangles, the number of
motions, the motions; 2, the row, and the two parts.  A motion is `k, e, g`, three numbers to be multiplied by `2^e`,
and three to be multiplied by `2^g`; its factor is `2^k`.
Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open NearSept.Cube

/-- A reader: the bytes and the position. -/
abbrev Rd := ReaderT ByteArray (StateT Nat (Except String))

def byte : Rd UInt8 := do
  let b ← read
  let i ← get
  if h : i < b.size then set (i + 1); return b[i] else throw "end of file"

partial def nat (s acc : Nat) : Rd Nat := do
  let b ← byte
  let acc := acc + ((b.toNat % 128) <<< s)
  if b < 128 then return acc else nat (s + 7) acc

def int : Rd Int := do
  let n ← nat 0 0
  return if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 + 1 : Nat) : Int)

def v6 : Rd V6 := do return ⟨← int, ← int, ← int, ← int, ← int, ← int⟩

def hold : Rd Hold := do
  let n := (← int).toNat
  let a := Fin.ofNat 7 n
  let b := Fin.ofNat 7 (n / 7)
  return if n < 343 then .inner a b (Fin.ofNat 7 (n / 49)) else .corner a b

def motion : Rd Motion := do
  let k := (← int).toNat
  let e : Int := 2 ^ (← int).toNat
  let g : Int := 2 ^ (← int).toNat
  return ⟨2 ^ k, (← int) * e, (← int) * e, (← int) * e, (← int) * g, (← int) * g, (← int) * g⟩

partial def tree : Rd FTree := do
  match ← byte with
  | 0 => return .empty
  | 1 =>
    let w : I3 := ⟨← int, ← int, ← int⟩
    let C ← (List.range 7).mapM fun _ => hold
    let n := (← int).toNat
    let mut L : Array Motion := #[]
    for _ in [0:n] do L := L.push (← motion)
    return .leaf w C L.toList
  | 2 =>
    let u ← v6
    let s ← tree
    let t ← tree
    return .cut u s t
  | _ => throw "bad tag"

def ofExcept' {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- Read and check one cube. -/
def checkCube (file : String) (c : I3) : IO (PLift (∃ (u : V6) (t : FTree), cubeSizeOK 800 c u t = true)) := do
  let b ← IO.FS.readBinFile file
  let ((u, t), n) ← ofExcept' (((do return (← v6, ← tree) : Rd (V6 × FTree)).run b).run 0)
  if n ≠ b.size then throw (IO.userError s!"{file}: {b.size - n} bytes left")
  if h : cubeSizeOK 800 c u t = true then return ⟨u, t, h⟩
  else throw (IO.userError s!"cube ({c.x}, {c.y}, {c.z}): {file} is not valid")

def fileOf (d : String) (c : I3) : String := s!"{d}/{c.x}_{c.y}_{c.z}.cube"

/-- Check the cubes of a list, in parallel. -/
def checkAll (d : String) : (l : List I3) → IO (PLift (∀ c ∈ l, ∃ (u : V6) (t : FTree), cubeSizeOK 800 c u t = true))
  | [] => return ⟨fun _ h => nomatch h⟩
  | c :: l => do
    let k ← IO.asTask (checkCube (fileOf d c) c)
    let r ← checkAll d l
    let p ← IO.ofExcept k.get
    return ⟨fun _ h => match h with
      | .head _ => p.down
      | .tail _ h => r.down _ h⟩

def main (args : List String) : IO Unit := do
  let one := fun (x y z : String) (file : I3 → String) => do
    let some x := x.toInt? | throw (IO.userError "bad centre")
    let some y := y.toInt? | throw (IO.userError "bad centre")
    let some z := z.toInt? | throw (IO.userError "bad centre")
    let _ ← checkCube (file ⟨x, y, z⟩) ⟨x, y, z⟩
    IO.println "valid"
  match args with
  | [d] =>
    let h ← checkAll d centres
    let _result : PLift (CubeTablesValidFor 800) := ⟨h.down⟩
    IO.println "instantiated: CubeTablesValidFor 800"
  | [d, x, y, z] => one x y z (fileOf d)
  | [_, x, y, z, f] => one x y z fun _ => f
  | _ => throw (IO.userError "usage: checkSeptopertFamilyWithin <directory> [<x> <y> <z> [<file>]]")
