# The search for the triakis tetrahedron a = 11/20: its model files and own tools here, the shared code
# in ../common (rules: ../common/common.mk).
include ../common/common.mk

default: all

# Every program that rebuild.sh runs.
#  codebdd: exact rational model, the triangles of views (codebdd.json).
#  search5d: parallel journaled search per (triangle, chart) job.
#  pack5d: journals -> Lean packs, one per triangle.
#  capcert-triakis-tetrahedron: the cap certificate at the normal of a mirror.
all: codebdd.exe search5d.exe pack5d.exe capcert-triakis-tetrahedron.exe

# Diagnostics: an exact re-check of the cap leaves in the journals.
diag: capleaf-check.exe

.PHONY : all diag
