// Lean modules for the kernel with the certificates of the 49 cubes, for
// proof/SeptopertFamilyKernel.

#ifndef _SEPTOPERT_FAMILY_KERNEL_MODULES_H
#define _SEPTOPERT_FAMILY_KERNEL_MODULES_H

#include <array>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

// The centre of a cube.
using CubeCentre = std::array<int, 3>;

// A tree in preorder. A node that is not a leaf has two subtrees.
struct KernelTree {
  struct Node {
    bool leaf = false;
    // A number, as Lean text.
    std::string data;
  };
  std::vector<Node> nodes;
};

// The contents of a file from write-kernel-data.
struct CubeData {
  // The list of outlines, as Lean text.
  std::string holds;
  // One tree for each orthant.
  std::vector<KernelTree> trees;
};

struct LeanModule {
  std::string name;
  std::string text;
};

struct CubeModules {
  CubeCentre centre = {0, 0, 0};
  // More than one if the certificate is cut into parts.
  std::vector<LeanModule> parts;
};

static constexpr int NUM_CUBES = 49;
static constexpr int NUM_ORTHANTS = 32;

// The list `centres` in the text of MinimalityExtra/FamilyCubeCheck.lean.
std::vector<CubeCentre> ParseCentres(std::string_view lean);

// Aborts if the text is not well-formed.
KernelTree ParseKernelTree(std::string_view text);
CubeData ParseCubeData(std::string_view text);

// The modules for the cube with this number, which is 1 for the first cube.
// If the leaves have more than `limit` characters, the certificate is cut
// into parts of about 5/6 of the limit. Each part has all trees, but the
// leaves of the other parts are replaced by `skip`.
CubeModules MakeCubeModules(int number, const CubeCentre &centre,
                            const CubeData &data, int64_t limit);

// The text of Theorem.lean, which puts the parts together.
std::string TheoremText(std::span<const CubeModules> cubes);

#endif
