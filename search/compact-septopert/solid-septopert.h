// The solid: integer vertices, and the neighbourhoods of the special views that the main cover leaves to the local charts.
// Another solid of the family: write such a file and compile with -DSOLID='"solid-….h"'.
#pragma once
static const long VX[7][3]={{-7,7,7},{7,-7,7},{7,7,-7},{3,-4,-4},{-4,3,-4},{-4,-4,3},{7,7,7}};
// kind of the neighbourhood (inLoc in far.cc), size of the view offset, sizes of the rotation (two components, third), range of the parameter of a curve
#define LOCAL_REGIONS {0,.25,.125,.125,0,0},{1,.0625,.0625,.0625,0,0},{2,.125,.0625,.0625,0,.375},{3,.0625,.0625,.0625,-.03125,.125},{4,.0625,.03125,.03125,0,0}
