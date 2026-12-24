module

public import SeptopertM18.GroupFarTree
public import Pipeline.PackedFarTree

@[expose] public section

/-!
# Packed far tables of a solid with symmetries, and the program that checks them

The tables of `GroupFarTree` are read from files, one for each chart and each triangle of views, in the format of `Pipeline.PackedFarTree`. Row 0 of a file
covers all relative rotations of the chart for the views of its triangle. The files of a chart are put behind one `codeRoot` row.

There are three more kinds of rows: 13 and 14 (`prune`; the number after the interval is the one of a rotation, or of a symmetry `-Q`, which are counted
separately), and 12 (`splitAt`). A row 16 (`near`) has the number of a ball.

Nothing has to be proved about the decoder: `Table.Valid` is checked for the rows that it returns.
-/

namespace Noperts.Pipeline.PackedGroupFar

variable [SolidModel]

open GroupFar PackedLocalViewTree
open SymmetricFar (Interval Triangle Region Ball)
open PackedFarTree (readTriangle triangleAt skipNumbers log)

def readInterval : Decoder Interval := do
  let cx ← readRat
  let cy ← readRat
  let cz ← readRat
  let wx ← readRat
  let wy ← readRat
  let wz ← readRat
  pure (NonemptyInterval.mk
    ⟨⟨0, 0, cx - |wx|, cy - |wy|, cz - |wz|⟩, ⟨8 / 5, 4, cx + |wx|, cy + |wy|, cz + |wz|⟩⟩
    (by
      rw [AtlasPose.le_iff]
      exact ⟨by norm_num, by norm_num, by linarith [abs_nonneg wx], by linarith [abs_nonneg wy], by linarith [abs_nonneg wz]⟩))

def readRegion (triangles : Array Triangle) : Decoder Region := do
  let root ← readNat
  let index ← readNat
  pure (.triangle (fin8 root) (triangleAt triangles index))

def ofRegion : FarTree.Region → Region
  | .triangle root value => .triangle root value
  | _ => .sphere

/-- The rows of `FarTree` that are allowed here. -/
def ofRow : FarTree.Row → Row
  | .split id l u c i r => .split id l u c i (ofRegion r)
  | .viewSplit id c i r t => .viewSplit id c i r t
  | .relax id c i r t o => .relax id c i r t o
  | .outside id i r => .outside id i (ofRegion r)
  | .global id box => .global id box
  | .mixed id box => .mixed id box
  | _ => .bad 0 (AtlasPose.rootInterval ℚ) .sphere

/-- Decode one row. `shift` is added to all row numbers. The rotation number `n` has the number `n + 1` in the group (0 is the identity), and the symmetry
`-Q` number `n` has the number `n + turns`. -/
def readRow (turns : ℕ) (chart : CayleyAtlas.ChartIndex) (intervalOf : ℕ → Interval) (triangles : Array Triangle) (shift : ℕ) : Decoder Row := fun cursor =>
  let (tag, next) := readNat cursor
  if tag = 12 ∨ tag = 13 ∨ tag = 14 ∨ tag = 16 then
    (do
      let id := (← readNat) + shift
      let interval := intervalOf (← readNat)
      if tag = 12 then
        let lower ← readNat
        let upper ← readNat
        let coordinate ← readNat
        let cut ← readRat
        return .splitAt id (lower + shift) (upper + shift) (fin5 coordinate) cut interval (← readRegion triangles)
      else
        let a ← readNat
        let root ← readNat
        let index ← readNat
        let triangle := triangleAt triangles index
        if tag = 13 then return .prune id (a + 1) interval (.triangle (fin8 root) triangle)
        else if tag = 14 then return .prune id (a + turns) interval (.triangle (fin8 root) triangle)
        else return .near id interval (fin8 root) triangle a : Decoder Row) next
  else
    let (row, next) := PackedFarTree.readRow chart intervalOf triangles shift cursor
    (ofRow row, next)

/-- A file with the byte offsets of its intervals and rows, and its (few) triangles. -/
structure Pack where
  data : ByteArray
  count : ℕ
  intervalStarts : Array ℕ
  triangles : Array Triangle
  rowStarts : Array ℕ

/-- Find the intervals and rows of a file. -/
def Pack.index (turns : ℕ) (chart : CayleyAtlas.ChartIndex) (data : ByteArray) : Pack := Id.run do
  let (count, cursor) := readNat { data }
  let (intervalCount, cursor) := readNat cursor
  let mut pos := cursor.pos
  let mut intervalStarts : Array ℕ := Array.mkEmpty intervalCount
  for _ in [0:intervalCount] do
    intervalStarts := intervalStarts.push pos
    pos := skipNumbers data pos 12
  let (triangleCount, next) := readNat { data, pos }
  let mut cursor := next
  let mut triangles : Array Triangle := Array.mkEmpty triangleCount
  for _ in [0:triangleCount] do
    let (triangle, next) := readTriangle cursor
    triangles := triangles.push triangle
    cursor := next
  let mut rowStarts : Array ℕ := Array.mkEmpty count
  for _ in [0:count] do
    rowStarts := rowStarts.push cursor.pos
    cursor := (readRow turns chart (fun _ => AtlasPose.rootInterval ℚ) triangles 0 cursor).2
  pure { data, count, intervalStarts, triangles, rowStarts }

def Pack.interval (pack : Pack) (k : ℕ) : Interval :=
  match pack.intervalStarts[k]? with
  | some pos => (readInterval { data := pack.data, pos }).1
  | none => AtlasPose.rootInterval ℚ

/-- Row `i` of the file, with `shift` added to the row numbers. -/
def Pack.row (turns : ℕ) (chart : CayleyAtlas.ChartIndex) (pack : Pack) (shift i : ℕ) : Row :=
  match pack.rowStarts[i]? with
  | some pos => (readRow turns chart pack.interval pack.triangles shift { data := pack.data, pos }).1
  | none => .bad 0 (AtlasPose.rootInterval ℚ) .sphere

/-- The table of a chart: a `codeRoot` row, and then the rows of the files. -/
def chartTable (turns : ℕ) (chart : CayleyAtlas.ChartIndex) (packs : Array Pack) : Table :=
  let (offsets, size) := packs.foldl (fun (acc : Array ℕ × ℕ) p => (acc.1.push acc.2, acc.2 + p.count)) (#[], 1)
  { chart, size
    get := fun i =>
      if i = 0 then .codeRoot 0 offsets (AtlasPose.rootInterval ℚ)
      else
        let k := (offsets.countP (· ≤ i)) - 1
        match packs[k]? with
        | some pack => pack.row turns chart offsets[k]! (i - offsets[k]!)
        | none => .bad 0 (AtlasPose.rootInterval ℚ) .sphere }

/-- Read the files `c<chart>/t<triangle>.pack` of a chart. -/
def loadChart (directory : String) (turns codes : ℕ) (chart : CayleyAtlas.ChartIndex) : IO {table : Table // table.chart = chart} := do
  let mut packs : Array Pack := #[]
  for t in [0:codes] do
    packs := packs.push (Pack.index turns chart (← IO.FS.readBinFile s!"{directory}/c{chart.val}/t{t}.pack"))
  let table := chartTable turns chart packs
  log s!"chart {chart}: {codes} files, {table.size} rows"
  pure ⟨table, rfl⟩

end Noperts.Pipeline.PackedGroupFar
