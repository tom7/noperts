import Duopyramid.DuopyramidStatic
open TriangularDuopyramid.Packed

-- Generator input only. StaticCover checks the complete list by reduction.
def main : IO Unit := do
  for i in List.range 2 do
    for t in Enum.heads i do
      IO.println (String.intercalate " " ((i::t::Static.specialCodes i t).map toString))
