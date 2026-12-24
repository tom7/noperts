// mirror-cap: completes a cap certificate (capcert-septopert --export) at the
// mirror normal x = (1, 0, -1) of a solid that is symmetric under S, the swap of
// the first and third coordinates (the Septopert, the SeptopertM18).
//
// The half turn about x is H = -S. So H maps the solid to its negative, and the
// differences of vertices to themselves: H(v_k - v_k') = v_s(k') - v_s(k).
// H negates e1 and e2. So it maps a chart of side 0 (2) to one of side 1 (3),
// with tau, s1, s2 negated and mu, e (or t), s3 kept, and a witness (k, k', c)
// to (s(k'), s(k), H c). The reflected trees are ordinary certificate trees; the
// checker does not use the symmetry.
//
// Usage: mirror-cap.exe OUT IN...
// The IN files have the same header; together they hold sides 0 and 2.

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using std::string; using std::vector;
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "check failed, line %d: %s\n", __LINE__, #c); exit(1); } } while (0)

static string Neg(const string &q) { return q == "0" ? q : q[0] == '-' ? q.substr(1) : "-" + q; }
struct Chart { string kind; int side, axis, sign; string rest, tree; };
static string Key(const string &k, int s, int a, int g) {
  return k + ":" + std::to_string(s) + ":" + std::to_string(a) + ":" + std::to_string(g);
}

// Copies the subtree at t[i], with the halves exchanged at splits of the axes in flip, and the witnesses mapped by wmap.
static void Reflect(const string &t, size_t &i, const bool *flip, const vector<int> &wmap, string *out) {
  CHECK(i < t.size());
  const char c = t[i++];
  if (c == 'P' || c == 'X') { *out += c; return; }
  if (c == 'L') {
    const size_t e = t.find(',', i);
    CHECK(e != string::npos);
    const int w = std::stoi(t.substr(i, e - i));
    CHECK(w >= 0 && w < (int)wmap.size());
    *out += 'L' + std::to_string(wmap[w]) + ',';
    i = e + 1;
    return;
  }
  CHECK(c == 'S');  // in particular no failed leaves
  const int ax = t[i++] - '0';
  CHECK(0 <= ax && ax < 5);
  string a, b;
  Reflect(t, i, flip, wmap, &a);
  Reflect(t, i, flip, wmap, &b);
  *out += 'S' + std::to_string(ax) + (flip[ax] ? b + a : a + b);
}

int main(int argc, char **argv) {
  CHECK(argc >= 3);
  string header;
  vector<vector<string>> verts, wits;  // the 12 field coordinates; for witnesses after k, k'
  vector<std::pair<int, int>> wk;
  std::map<string, Chart> charts;
  for (int f = 2; f < argc; f++) {
    std::ifstream in(argv[f]);
    CHECK(in.good());
    string line, head;
    while (std::getline(in, line)) {
      if (line.rfind("chart ", 0) == 0) {
        std::stringstream ss(line);
        string w; Chart c;
        ss >> w >> c.kind >> c.side >> c.axis >> c.sign;
        std::getline(ss, c.rest);
        CHECK(std::getline(in, line) && line.rfind("tree ", 0) == 0);
        c.tree = line.substr(5);
        CHECK(c.side == 0 || c.side == 2);
        CHECK(charts.emplace(Key(c.kind, c.side, c.axis, c.sign), c).second);
      } else {
        head += line + "\n";
        if (f > 2) continue;
        std::stringstream ss(line);
        string w, x; int i, k, kp; vector<string> v;
        ss >> w;
        if (w == "vertex") { ss >> i; CHECK(i == (int)verts.size()); while (ss >> x) v.push_back(x); CHECK(v.size() == 12); verts.push_back(v); }
        else if (w == "witness") { ss >> i >> k >> kp; CHECK(i == (int)wits.size()); while (ss >> x) v.push_back(x); CHECK(v.size() == 12); wits.push_back(v); wk.push_back({k, kp}); }
      }
    }
    if (f == 2) header = head; else CHECK(head == header);
  }
  auto Swap = [](const vector<string> &v, bool neg) {
    vector<string> r(12);
    for (int j = 0; j < 3; j++) for (int l = 0; l < 4; l++) r[4 * j + l] = neg ? Neg(v[4 * (2 - j) + l]) : v[4 * (2 - j) + l];
    return r;
  };
  vector<int> s(verts.size(), -1);
  for (size_t a = 0; a < verts.size(); a++)
    for (size_t b = 0; b < verts.size(); b++) if (Swap(verts[a], false) == verts[b]) s[a] = b;
  for (int a : s) CHECK(a >= 0);
  // The images of the witnesses; those that are not in the list are appended.
  std::map<string, int> index;
  auto WKey = [](int k, int kp, const vector<string> &c) {
    string r = std::to_string(k) + " " + std::to_string(kp);
    for (int j = 0; j < 3; j++) { r += j ? " " : ""; for (int l = 0; l < 4; l++) r += " " + c[4 * j + l]; }
    return r;
  };
  const int n = wits.size();
  int next = n;
  for (int i = 0; i < n; i++) index.emplace(WKey(wk[i].first, wk[i].second, wits[i]), i);
  vector<int> wmap(n);
  string extra;
  for (int i = 0; i < n; i++) {
    const string key = WKey(s[wk[i].second], s[wk[i].first], Swap(wits[i], true));
    const auto [it, fresh] = index.emplace(key, next);
    if (fresh) extra += "witness " + std::to_string(next++) + " " + key + "\n";
    wmap[i] = it->second;
  }
  FILE *out = fopen(argv[1], "w");
  CHECK(out);
  fprintf(out, "%s%s", header.c_str(), extra.c_str());
  int num = 0, missing = 0;
  auto Put = [&](const string &kind, int side, int axis, int sign) {
    const bool image = side & 1;
    const auto it = charts.find(Key(kind, side & 2, axis, image && axis < 2 && kind != "Fe" ? -sign : sign));
    if (it == charts.end()) {
      printf("missing %s\n", Key(kind, side, axis, sign).c_str());
      missing++;
      return;
    }
    string tree = it->second.tree;
    if (image) {
      bool flip[5] = {false, true, false, false, false};
      if (kind == "Fe") flip[2] = flip[3] = true;
      else { flip[3] = true; flip[4] = axis == 2; }  // the free coordinates: s2, s3 / s1, s3 / s1, s2
      string t; size_t i = 0;
      Reflect(tree, i, flip, wmap, &t);
      CHECK(i == tree.size());
      tree = t;
    }
    fprintf(out, "chart %s %d %d %d%s\ntree %s\n", kind.c_str(), side, axis, sign, it->second.rest.c_str(), tree.c_str());
    num++;
  };
  for (int side = 0; side < 4; side++) {
    Put("Fe", side, 0, 1);
    for (int ax = 0; ax < 3; ax++) for (int sg : {1, -1}) { Put("cone", side, ax, sg); Put("face", side, ax, sg); }
  }
  fclose(out);
  printf("%d charts, %d witnesses (%d new)\n", num, next, next - n);
  return missing == 0 ? 0 : 1;
}
