import Duopyramid.DuopyramidEnumeration
open TriangularDuopyramid.Packed.Enum

-- Generator input only. The exported data is checked again in the kernel.
def main : IO Unit := do
  for i in List.range 2 do
    for t in heads i do
      IO.println (String.intercalate " " ((i::t::suffixes i t).map toString))
