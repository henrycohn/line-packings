module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0180
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0181
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0182
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0183
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0044

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a7200 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7200 ⟨trivial, trivial, trivial, trivial⟩

theorem a7201 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7201 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7202 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7202 ⟨trivial, a7201, trivial⟩

theorem a7203 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 94 Block0180.g7203 ⟨trivial, a7202, trivial, trivial, trivial, trivial, a7200, trivial⟩

theorem a7204 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0180.g7204 ⟨a7203, a7199, trivial, trivial, trivial, a7191, trivial⟩

theorem a7205 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0180.g7205 ⟨a7204, a7187, trivial, trivial⟩

theorem a7206 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7206 ⟨trivial, trivial, trivial⟩

theorem a7207 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0180.g7207 ⟨trivial, a7206, trivial, trivial⟩

theorem a7208 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7208 ⟨trivial, a7207, trivial⟩

theorem a7209 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0180.g7209 ⟨a7208, a7205, trivial⟩

theorem a7210 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7210 ⟨trivial, trivial, trivial⟩

theorem a7211 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7211 ⟨trivial, a7210, trivial⟩

theorem a7212 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0180.g7212 ⟨trivial, a7211, trivial, trivial⟩

theorem a7213 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7213 ⟨trivial, a7212, trivial⟩

theorem a7214 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0180.g7214 ⟨trivial, a7213, trivial, trivial⟩

theorem a7215 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0180.g7215 ⟨a7214, a7209, trivial⟩

theorem a7216 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7216 ⟨trivial, trivial, trivial⟩

theorem a7217 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7218 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0180.g7218 ⟨a7217, trivial, trivial⟩

theorem a7219 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7219 ⟨trivial, a7218, trivial⟩

theorem a7220 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7220 ⟨trivial, trivial, trivial, trivial⟩

theorem a7221 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7221 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7222 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0180.g7222 ⟨a7221, a7220, trivial⟩

theorem a7223 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7223 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7224 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0180.g7224 ⟨trivial, trivial, a7223, trivial⟩

theorem a7225 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0180.g7225 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7224, trivial⟩

theorem a7226 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0180.g7226 ⟨a7225, trivial, trivial, trivial, trivial⟩

theorem a7227 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0180.g7227 ⟨a7226, a7222, a7219, trivial⟩

theorem a7228 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7228 ⟨trivial, trivial, trivial⟩

theorem a7229 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0180.g7229 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7230 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0180.g7230 ⟨a7229, a7228, trivial, trivial⟩

theorem a7231 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7231 ⟨trivial, a7230, trivial⟩

theorem a7232 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0180.g7232 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7233 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0180.g7233 ⟨a7232, trivial, trivial, trivial⟩

theorem a7234 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7234 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7235 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7235 ⟨trivial, a7234, trivial⟩

theorem a7236 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7236 ⟨trivial, trivial, trivial, trivial⟩

theorem a7237 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7237 ⟨trivial, a7236, trivial⟩

theorem a7238 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 46 Block0180.g7238 ⟨trivial, a7237, trivial, trivial, trivial, a7235, trivial⟩

theorem a7239 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0180.g7239 ⟨a7238, a7233, a7231, trivial⟩

theorem a7240 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7240 ⟨trivial, trivial, trivial⟩

theorem a7241 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7241 ⟨trivial, trivial, trivial⟩

theorem a7242 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7242 ⟨trivial, a7241, trivial⟩

theorem a7243 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7243 ⟨trivial, trivial, trivial⟩

theorem a7244 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0181.g7244 ⟨trivial, a7243, a7242, trivial⟩

theorem a7245 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7245 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7246 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0181.g7246 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7247 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7247 ⟨trivial, a7246, trivial⟩

theorem a7248 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7248 ⟨trivial, a7247, trivial⟩

theorem a7249 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0181.g7249 ⟨trivial, a7248, a7245, trivial, trivial⟩

theorem a7250 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7250 ⟨trivial, trivial, trivial, trivial⟩

theorem a7251 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7252 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7252 ⟨trivial, a7251, trivial⟩

theorem a7253 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0181.g7253 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7254 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0181.g7254 ⟨a7253, a7252, trivial, a7250, trivial, trivial, trivial, a7249, trivial⟩

theorem a7255 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0181.g7255 ⟨a7254, a7244, a7240, trivial, a7239, trivial⟩

theorem a7256 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0181.g7256 ⟨a7255, a7227, trivial⟩

theorem a7257 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7257 ⟨trivial, trivial, trivial⟩

theorem a7258 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7258 ⟨trivial, a7257, trivial⟩

theorem a7259 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0181.g7259 ⟨a7258, a7256, trivial⟩

theorem a7260 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0181.g7260 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7261 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7261 ⟨trivial, a7260, trivial⟩

theorem a7262 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7262 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7263 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0181.g7263 ⟨a7262, a7261, trivial, trivial⟩

theorem a7264 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7264 ⟨trivial, trivial, trivial, trivial⟩

theorem a7265 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0181.g7265 ⟨trivial, a7264, trivial, trivial⟩

theorem a7266 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7267 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7267 ⟨trivial, a7266, trivial⟩

theorem a7268 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0181.g7268 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7269 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0181.g7269 ⟨a7268, a7267, trivial, trivial, trivial, trivial, a7265, trivial⟩

theorem a7270 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0181.g7270 ⟨a7269, a7263, trivial⟩

theorem a7271 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7271 ⟨trivial, trivial, trivial⟩

theorem a7272 : GoodAt (mkPar 11 4) tab11 [0, 2, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0181.g7272 ⟨trivial, a7271, trivial, trivial⟩

theorem a7273 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7273 ⟨trivial, a7272, trivial⟩

theorem a7274 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7274 ⟨trivial, trivial, trivial⟩

theorem a7275 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0181.g7275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7276 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0181.g7276 ⟨a7275, a7274, trivial, trivial⟩

theorem a7277 : GoodAt (mkPar 11 4) tab11 [1, 3, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7277 ⟨trivial, a7276, trivial⟩

theorem a7278 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0181.g7278 ⟨trivial, a7277, trivial, trivial⟩

theorem a7279 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0181.g7279 ⟨trivial, trivial, trivial⟩

theorem a7280 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0182.g7280 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7281 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0182.g7281 ⟨a7280, a7279, trivial, trivial⟩

theorem a7282 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0182.g7282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7283 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0182.g7283 ⟨a7282, trivial, trivial, trivial⟩

theorem a7284 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7284 ⟨trivial, a7283, trivial⟩

theorem a7285 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7285 ⟨trivial, trivial, trivial, trivial⟩

theorem a7286 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0182.g7286 ⟨trivial, a7285, trivial, trivial⟩

theorem a7287 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7287 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7288 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7288 ⟨trivial, a7287, trivial⟩

theorem a7289 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0182.g7289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7290 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0182.g7290 ⟨a7289, a7288, trivial, trivial, trivial, trivial, a7286, trivial⟩

theorem a7291 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0182.g7291 ⟨a7290, a7284, a7281, trivial⟩

theorem a7292 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7292 ⟨trivial, a7291, trivial⟩

theorem a7293 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7293 ⟨trivial, trivial, trivial, trivial⟩

theorem a7294 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0182.g7294 ⟨trivial, trivial, a7293, trivial⟩

theorem a7295 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7295 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7296 : GoodAt (mkPar 11 4) tab11 [1, 4, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7296 ⟨trivial, a7295, trivial⟩

theorem a7297 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0182.g7297 ⟨trivial, a7296, trivial, trivial⟩

theorem a7298 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7298 ⟨trivial, trivial, trivial, trivial⟩

theorem a7299 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7299 ⟨trivial, trivial, trivial, trivial⟩

theorem a7300 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7300 ⟨trivial, a7299, trivial⟩

theorem a7301 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7301 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7302 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0182.g7302 ⟨a7301, a7300, trivial, a7298, trivial⟩

theorem a7303 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7303 ⟨trivial, a7302, trivial⟩

theorem a7304 : GoodAt (mkPar 11 4) tab11 [7, 6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7305 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 46 Block0182.g7305 ⟨a7304, a7303, trivial, a7297, trivial, trivial, trivial, a7294, trivial⟩

theorem a7306 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 18 Block0182.g7306 ⟨a7305, a7292, trivial, a7278, a7273, trivial, a7270, trivial⟩

theorem a7307 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0182.g7307 ⟨a7306, a7259, a7216, trivial, trivial⟩

theorem a7308 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0182.g7308 ⟨trivial, trivial, trivial⟩

theorem a7309 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7309 ⟨trivial, a7308, trivial⟩

theorem a7310 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0182.g7310 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7311 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0182.g7311 ⟨a7310, a7309, trivial, trivial, trivial⟩

theorem a7312 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7312 ⟨trivial, a7311, trivial⟩

theorem a7313 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0182.g7313 ⟨a7312, a7307, trivial⟩

theorem a7314 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7315 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0182.g7315 ⟨trivial, trivial, a7314, trivial⟩

theorem a7316 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0182.g7316 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7317 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0182.g7317 ⟨a7316, trivial, trivial, trivial⟩

theorem a7318 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0182.g7318 ⟨trivial, trivial, a7317, trivial⟩

theorem a7319 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7319 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7320 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7320 ⟨trivial, a7319, trivial⟩

theorem a7321 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0183.g7321 ⟨trivial, a7320, a7318, trivial⟩

theorem a7322 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0183.g7322 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7323 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7323 ⟨trivial, trivial, a7322, trivial⟩

theorem a7324 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7324 ⟨trivial, trivial, a7323, trivial⟩

theorem a7325 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7325 ⟨trivial, trivial, trivial, trivial⟩

theorem a7326 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7326 ⟨trivial, a7325, trivial⟩

theorem a7327 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0183.g7327 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7328 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0183.g7328 ⟨a7327, a7326, trivial, trivial, trivial, trivial, a7324, trivial⟩

theorem a7329 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0183.g7329 ⟨a7328, a7321, trivial⟩

theorem a7330 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7330 ⟨trivial, a7329, trivial⟩

theorem a7331 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7331 ⟨trivial, trivial, trivial, trivial⟩

theorem a7332 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7332 ⟨trivial, a7331, trivial⟩

theorem a7333 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0183.g7333 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7334 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7334 ⟨trivial, trivial, trivial, trivial⟩

theorem a7335 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7335 ⟨trivial, trivial, a7334, trivial⟩

theorem a7336 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7336 ⟨trivial, a7335, trivial⟩

theorem a7337 : GoodAt (mkPar 11 4) tab11 [7, 3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0183.g7337 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7338 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0183.g7338 ⟨a7337, a7336, trivial, trivial, a7333, trivial, trivial, a7332, trivial⟩

theorem a7339 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0183.g7339 ⟨a7338, a7330, a7315, trivial, trivial⟩

theorem a7340 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7340 ⟨trivial, trivial, trivial, trivial⟩

theorem a7341 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7341 ⟨trivial, trivial, a7340, trivial⟩

theorem a7342 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7342 ⟨trivial, trivial, trivial, trivial⟩

theorem a7343 : GoodAt (mkPar 11 4) tab11 [1, 3, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7343 ⟨trivial, a7342, trivial⟩

theorem a7344 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0183.g7344 ⟨trivial, a7343, a7341, trivial⟩

theorem a7345 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0183.g7345 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7346 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0183.g7346 ⟨a7345, trivial, trivial⟩

theorem a7347 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7347 ⟨trivial, a7346, trivial⟩

theorem a7348 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0183.g7348 ⟨trivial, a7347, trivial, trivial, trivial⟩

theorem a7349 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7349 ⟨trivial, trivial, trivial, trivial⟩

theorem a7350 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0183.g7350 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7351 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0183.g7351 ⟨a7350, trivial, trivial, trivial, trivial⟩

theorem a7352 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7352 ⟨trivial, trivial, trivial, trivial⟩

theorem a7353 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7353 ⟨trivial, a7352, trivial⟩

theorem a7354 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0183.g7354 ⟨trivial, a7353, trivial, trivial⟩

theorem a7355 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0183.g7355 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7356 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0183.g7356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7355, trivial⟩

theorem a7357 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0183.g7357 ⟨a7356, a7354, a7351, trivial⟩

theorem a7358 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7358 ⟨trivial, a7357, trivial⟩

theorem a7359 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 1, 4, 4, 1, 0, 2, 0, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
