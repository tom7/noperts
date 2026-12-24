module

public import Pipeline.FarTree
public import Pipeline.PackedLocalViewTree

@[expose] public section

/-!
# Packed far tables, and the program that checks them

The tables of `FarTree` are read from files. For each chart there are four files, one for each octant of views, in the format of
the other solids: comma-separated natural numbers, first the intervals, then the triangles, then the rows. Row 0 of a file covers
all relative rotations of the chart for the views of the octant. The four files are put behind one `viewRoot` row.

The tags are 1 (`split`), 2 (`viewSplit`), 4 and 17 (`global`), 7 (`outside`), 9 and 18 (`mixed`), 11 (`relax`),
16 (`near`), and 19 (`viewCut`). Tags 17 and 18 have inner points on the segments between two vertices.

The files stay in memory as bytes, and a row is decoded when it is needed. Nothing has to be proved about the decoder: `Table.Valid`
is checked for the rows that it returns.
-/

namespace Noperts.Pipeline.PackedFarTree

variable [SolidModel]

open FarTree PackedLocalViewTree

def readInterval : Decoder Interval := do
  let cx ← readRat
  let cy ← readRat
  let cz ← readRat
  let wx ← readRat
  let wy ← readRat
  let wz ← readRat
  pure (NonemptyInterval.mk
    ⟨⟨-4, 0, cx - |wx|, cy - |wy|, cz - |wz|⟩, ⟨4, 4, cx + |wx|, cy + |wy|, cz + |wz|⟩⟩
    (by
      rw [AtlasPose.le_iff]
      exact ⟨by norm_num, by norm_num, by linarith [abs_nonneg wx], by linarith [abs_nonneg wy],
        by linarith [abs_nonneg wz]⟩))

def readTriangle : Decoder Triangle := do
  let a0 ← readRat
  let a1 ← readRat
  let a2 ← readRat
  let b0 ← readRat
  let b1 ← readRat
  let b2 ← readRat
  let c0 ← readRat
  let c1 ← readRat
  let c2 ← readRat
  pure ![![a0, a1, a2], ![b0, b1, b2], ![c0, c1, c2]]

def triangleAt (triangles : Array Triangle) (index : ℕ) : Triangle :=
  (triangles[index]?).getD (AtlasProjectiveView.rootTriangle 0)

def readRegion (triangles : Array Triangle) : Decoder Region := do
  let root ← readNat
  let index ← readNat
  pure (.triangle (fin8 root) (triangleAt triangles index))

def readGlobal (chart : CayleyAtlas.ChartIndex) (triangles : Array Triangle) (id : ℕ) (interval : Interval)
    (blended : Bool) : Decoder Row := do
  let root ← readNat
  let index ← readNat
  let certificate ← readAxis
  let innerIndex ← readVertices
  let ballMultiplier ← readRat
  let (innerOther, innerT) ← if blended then readBlend else pure (innerIndex, fun _ => 0)
  pure (.global id {
    interval, root := fin8 root, triangle := triangleAt triangles index, chart, certificate, innerIndex,
    ballMultiplier, innerOther, innerT })

def readComponent (blended : Bool) : Decoder AtlasProjectiveMixedGlobalCertificate.Component := do
  let certificate ← readAxis
  let innerIndex ← readVertices
  let ballMultiplier ← readRat
  let (innerOther, innerT) ← if blended then readBlend else pure (innerIndex, fun _ => 0)
  pure { certificate, innerIndex, ballMultiplier, innerOther, innerT }

def readMixed (chart : CayleyAtlas.ChartIndex) (triangles : Array Triangle) (id : ℕ) (interval : Interval)
    (blended : Bool) : Decoder Row := do
  let root ← readNat
  let index ← readNat
  let w0 ← readRat
  let w1 ← readRat
  let w2 ← readRat
  let w3 ← readRat
  let c0 ← readComponent blended
  let c1 ← readComponent blended
  let c2 ← readComponent blended
  let c3 ← readComponent blended
  pure (.mixed id {
    interval, root := fin8 root, triangle := triangleAt triangles index, chart,
    component := ![c0, c1, c2, c3], weight := ![w0, w1, w2, w3] })

/-- Decode one row. `shift` is added to all row numbers. An unknown tag gives a row that is not valid, since the root interval is not
outside the atlas. -/
def readRow (chart : CayleyAtlas.ChartIndex) (intervalOf : ℕ → Interval) (triangles : Array Triangle) (shift : ℕ) :
    Decoder Row := do
  let tag ← readNat
  let id := (← readNat) + shift
  let interval := intervalOf (← readNat)
  match tag with
  | 1 =>
    let lower ← readNat
    let upper ← readNat
    let coordinate ← readNat
    let region ← readRegion triangles
    pure (.split id (lower + shift) (upper + shift) (fin5 coordinate) interval region)
  | 2 =>
    let a ← readNat
    let b ← readNat
    let c ← readNat
    let d ← readNat
    let root ← readNat
    let index ← readNat
    pure (.viewSplit id ![a + shift, b + shift, c + shift, d + shift] interval (fin8 root) (triangleAt triangles index))
  | 4 => readGlobal chart triangles id interval false
  | 7 => return .outside id interval (← readRegion triangles)
  | 9 => readMixed chart triangles id interval false
  | 11 =>
    let child ← readNat
    let root ← readNat
    let index ← readNat
    let outer ← readNat
    pure (.relax id (child + shift) interval (fin8 root) (triangleAt triangles index) (triangleAt triangles outer))
  | 16 =>
    let _ ← readNat
    return .near id interval (← readRegion triangles)
  | 17 => readGlobal chart triangles id interval true
  | 18 => readMixed chart triangles id interval true
  | 19 =>
    let lower ← readNat
    let upper ← readNat
    let side ← readNat
    let s ← readRat
    let root ← readNat
    let index ← readNat
    pure (.viewCut id (lower + shift) (upper + shift) (fin3 side) s interval (fin8 root) (triangleAt triangles index))
  | _ => pure (.outside id rootInterval .half)

/-- Skip `count` numbers from byte `pos`. -/
def skipNumbers (data : ByteArray) (pos count : ℕ) : ℕ := Id.run do
  let mut pos := pos
  let mut left := count
  let size := data.size
  while h : pos < size ∧ 0 < left do
    if data[pos]'h.1 = 44 then
      left := left - 1
    pos := pos + 1
  pos

/-- A file with the byte offsets of its intervals and rows, and its (few) triangles. -/
structure Pack where
  data : ByteArray
  count : ℕ
  intervalStarts : Array ℕ
  triangles : Array Triangle
  rowStarts : Array ℕ

/-- Find the intervals and rows of a file. -/
def Pack.index (chart : CayleyAtlas.ChartIndex) (data : ByteArray) : Pack := Id.run do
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
    cursor := (readRow chart (fun _ => rootInterval) triangles 0 cursor).2
  pure { data, count, intervalStarts, triangles, rowStarts }

def Pack.interval (pack : Pack) (k : ℕ) : Interval :=
  match pack.intervalStarts[k]? with
  | some pos => (readInterval { data := pack.data, pos }).1
  | none => rootInterval

/-- Row `i` of the file, with `shift` added to the row numbers. -/
def Pack.row (chart : CayleyAtlas.ChartIndex) (pack : Pack) (shift i : ℕ) : Row :=
  match pack.rowStarts[i]? with
  | some pos => (readRow chart pack.interval pack.triangles shift { data := pack.data, pos }).1
  | none => default

/-- The table of a chart: a `viewRoot` row, and then the rows of the four files. -/
def chartTable (chart : CayleyAtlas.ChartIndex) (p0 p1 p2 p3 : Pack) : Table :=
  let s1 := 1 + p0.count
  let s2 := s1 + p1.count
  let s3 := s2 + p2.count
  { chart
    size := s3 + p3.count
    get := fun i =>
      if i < 1 then .viewRoot 0 ![1, s1, s2, s3] rootInterval
      else if i < s1 then p0.row chart 1 (i - 1)
      else if i < s2 then p1.row chart s1 (i - s1)
      else if i < s3 then p2.row chart s2 (i - s2)
      else p3.row chart s3 (i - s3) }

/-! ### The program -/

def log (message : String) : IO Unit := do
  IO.println message
  (← IO.getStdout).flush

/-- Read the files `c<chart>/t<octant>.pack` of a chart. -/
def loadChart (directory : String) (chart : CayleyAtlas.ChartIndex) : IO {table : Table // table.chart = chart} := do
  let read (t : ℕ) : IO Pack := do
    pure (Pack.index chart (← IO.FS.readBinFile s!"{directory}/c{chart.val}/t{t}.pack"))
  let p0 ← read 0
  let p1 ← read 1
  let p2 ← read 2
  let p3 ← read 3
  pure ⟨chartTable chart p0 p1 p2 p3, rfl⟩

/-- Wait for the tasks in their order. Stop at the first one that failed. -/
def waitTasks (what : String) (size taskCount : ℕ) (tasks : List (Task Bool)) : IO Unit := do
  let start ← IO.monoMsNow
  let chunk := size / taskCount + 1
  for (task, k) in tasks.zipIdx do
    unless (← IO.wait task) do
      throw (IO.userError s!"{what} is not valid in the rows [{k * chunk}, {min size ((k + 1) * chunk)})")
    if (k + 1) % 32 = 0 then
      log s!"{what}: {min size ((k + 1) * chunk)}/{size} rows ({((← IO.monoMsNow) - start) / 1000} s)"

/-- Check one chart. The result is a proof that it has a valid table. -/
def checkChart (directory : String) (η ρ2 : ℚ) (chart : CayleyAtlas.ChartIndex) :
    IO (PLift (∃ table : Table, table.chart = chart ∧ table.Valid η ρ2)) := do
  let table ← loadChart directory chart
  log s!"chart {chart}: {table.1.size} rows"
  let taskCount := 256
  let tasks := rowTasks η ρ2 table.1 taskCount
  waitTasks s!"chart {chart}" table.1.size taskCount tasks
  if h : validWithTasksB table.1 taskCount tasks = true then
    pure ⟨⟨table.1, table.2, Table.Valid.of_withTasksB h⟩⟩
  else
    throw (IO.userError s!"chart {chart} is not valid")

/-- Check all four charts. The result is a proof of `FarTablesValid`. -/
def checkFarTables (directory : String) (η ρ2 : ℚ) : IO (PLift (FarTablesValid η ρ2)) := do
  let v0 ← checkChart directory η ρ2 0
  let v1 ← checkChart directory η ρ2 1
  let v2 ← checkChart directory η ρ2 2
  let v3 ← checkChart directory η ρ2 3
  pure ⟨fun chart => by
    fin_cases chart
    exacts [v0.down, v1.down, v2.down, v3.down]⟩

end Noperts.Pipeline.PackedFarTree
