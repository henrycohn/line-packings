module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0180
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0181
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0182
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0183
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0044

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a7200 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7200 ⟨trivial, trivial, trivial⟩

theorem a7201 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0180.g7201 ⟨trivial, a7200, trivial, a7199, trivial⟩

theorem a7202 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7202 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7203 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0180.g7203 ⟨a7202, a7201, trivial⟩

theorem a7204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7204 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7205 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7205 ⟨trivial, a7204, trivial⟩

theorem a7206 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 13 Block0180.g7206 ⟨trivial, trivial, a7205, trivial, trivial⟩

theorem a7207 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0180.g7207 ⟨trivial, trivial, trivial, a7206, trivial⟩

theorem a7208 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7208 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7209 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7209 ⟨trivial, a7208, trivial⟩

theorem a7210 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7210 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7211 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7211 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7212 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0180.g7212 ⟨trivial, trivial, trivial, a7211, trivial⟩

theorem a7213 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7213 ⟨trivial, a7212, trivial⟩

theorem a7214 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0180.g7214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7215 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0180.g7215 ⟨a7214, a7213, a7210, a7209, trivial, trivial, trivial, a7207, trivial⟩

theorem a7216 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 5 Block0180.g7216 ⟨a7215, trivial, a7203, trivial, trivial⟩

theorem a7217 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7217 ⟨trivial, trivial, trivial⟩

theorem a7218 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7218 ⟨trivial, trivial, trivial, trivial⟩

theorem a7219 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0180.g7219 ⟨trivial, trivial, a7218, trivial⟩

theorem a7220 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7220 ⟨trivial, trivial, trivial, trivial⟩

theorem a7221 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7221 ⟨trivial, a7220, trivial⟩

theorem a7222 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0180.g7222 ⟨trivial, a7221, a7219, trivial⟩

theorem a7223 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0180.g7223 ⟨trivial, trivial, trivial⟩

theorem a7224 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0180.g7224 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7223, trivial⟩

theorem a7225 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 7 Block0180.g7225 ⟨a7224, trivial, trivial, trivial, trivial⟩

theorem a7226 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7227 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 126 Block0180.g7227 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a7226, trivial⟩

theorem a7228 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0180.g7228 ⟨a7227, trivial, a7225, trivial⟩

theorem a7229 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7229 ⟨trivial, a7228, trivial⟩

theorem a7230 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0180.g7230 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7231 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0180.g7231 ⟨trivial, trivial, trivial, a7230, trivial⟩

theorem a7232 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0180.g7232 ⟨trivial, trivial, trivial, trivial⟩

theorem a7233 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0180.g7233 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7234 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0180.g7234 ⟨trivial, trivial, trivial, a7233, trivial⟩

theorem a7235 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7235 ⟨trivial, a7234, trivial⟩

theorem a7236 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0180.g7236 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7237 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 46 Block0180.g7237 ⟨a7236, a7235, trivial, a7232, trivial, trivial, trivial, a7231, trivial⟩

theorem a7238 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 1 Block0180.g7238 ⟨a7237, a7229, a7222, trivial, trivial⟩

theorem a7239 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0180.g7239 ⟨trivial, a7238, trivial⟩

theorem a7240 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7240 ⟨trivial, trivial, trivial, trivial⟩

theorem a7241 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0181.g7241 ⟨a7240, a7239, trivial⟩

theorem a7242 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7242 ⟨trivial, trivial, trivial, trivial⟩

theorem a7243 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7243 ⟨trivial, trivial, trivial, trivial⟩

theorem a7244 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7244 ⟨trivial, a7243, trivial⟩

theorem a7245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0181.g7245 ⟨trivial, a7244, trivial, a7242, trivial⟩

theorem a7246 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7246 ⟨trivial, trivial, trivial, trivial⟩

theorem a7247 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7247 ⟨trivial, a7246, trivial⟩

theorem a7248 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0181.g7248 ⟨trivial, a7247, a7245, trivial⟩

theorem a7249 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7249 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7250 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0181.g7250 ⟨trivial, trivial, trivial, a7249, trivial⟩

theorem a7251 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7251 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7252 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0181.g7252 ⟨trivial, trivial, a7251, trivial⟩

theorem a7253 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7254 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0181.g7254 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7255 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0181.g7255 ⟨trivial, trivial, a7254, trivial⟩

theorem a7256 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7256 ⟨trivial, a7255, trivial⟩

theorem a7257 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0181.g7257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7258 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0181.g7258 ⟨a7257, a7256, a7253, a7252, trivial, trivial, trivial, a7250, trivial⟩

theorem a7259 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0181.g7259 ⟨a7258, a7248, trivial, trivial⟩

theorem a7260 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7260 ⟨trivial, a7259, trivial⟩

theorem a7261 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7261 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7262 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 14 Block0181.g7262 ⟨trivial, trivial, trivial, a7261, trivial⟩

theorem a7263 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7263 ⟨trivial, a7262, trivial⟩

theorem a7264 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0181.g7264 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7265 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 7 Block0181.g7265 ⟨a7264, a7263, trivial, trivial, trivial, trivial⟩

theorem a7266 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0181.g7266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7267 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 6, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7267 ⟨trivial, a7266, trivial⟩

theorem a7268 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 23 Block0181.g7268 ⟨trivial, a7267, trivial, trivial, trivial, trivial⟩

theorem a7269 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7269 ⟨trivial, a7268, trivial⟩

theorem a7270 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7270 ⟨trivial, a7269, trivial⟩

theorem a7271 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7271 ⟨trivial, trivial, trivial, trivial⟩

theorem a7272 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7272 ⟨trivial, a7271, trivial⟩

theorem a7273 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0181.g7273 ⟨trivial, a7272, trivial, trivial, trivial⟩

theorem a7274 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0181.g7274 ⟨trivial, a7273, trivial⟩

theorem a7275 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 255 Block0181.g7275 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7276 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 62 Block0181.g7276 ⟨a7275, a7274, a7270, trivial, trivial, trivial, trivial, trivial, a7265, trivial⟩

theorem a7277 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 6 Block0181.g7277 ⟨a7276, a7260, a7241, a7217, trivial, trivial, a7216, trivial⟩

theorem a7278 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0181.g7278 ⟨a7277, a7198, trivial, trivial⟩

theorem a7279 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0181.g7279 ⟨trivial, trivial, trivial, trivial⟩

theorem a7280 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7280 ⟨trivial, a7279, trivial⟩

theorem a7281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7281 ⟨trivial, a7280, trivial⟩

theorem a7282 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7283 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0182.g7283 ⟨a7282, a7281, trivial, trivial⟩

theorem a7284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7284 ⟨trivial, a7283, trivial⟩

theorem a7285 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7285 ⟨trivial, a7284, trivial⟩

theorem a7286 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7286 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7287 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7287 ⟨trivial, a7286, trivial⟩

theorem a7288 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7288 ⟨trivial, a7287, trivial⟩

theorem a7289 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 111 Block0182.g7289 ⟨trivial, trivial, a7288, trivial, trivial, trivial, trivial, trivial⟩

theorem a7290 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0182.g7290 ⟨a7289, a7285, trivial, trivial⟩

theorem a7291 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7291 ⟨trivial, a7290, trivial⟩

theorem a7292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0182.g7292 ⟨a7291, a7278, trivial⟩

theorem a7293 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7293 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7294 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0182.g7294 ⟨a7293, trivial, trivial, trivial⟩

theorem a7295 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7295 ⟨trivial, trivial, trivial, trivial⟩

theorem a7296 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7296 ⟨trivial, a7295, trivial⟩

theorem a7297 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7297 ⟨trivial, a7296, trivial⟩

theorem a7298 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7298 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7299 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0182.g7299 ⟨a7298, a7297, trivial, trivial⟩

theorem a7300 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7300 ⟨trivial, a7299, trivial⟩

theorem a7301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0182.g7301 ⟨trivial, a7300, trivial, a7294, trivial⟩

theorem a7302 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0182.g7302 ⟨trivial, trivial, trivial, trivial⟩

theorem a7303 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7303 ⟨trivial, a7302, trivial⟩

theorem a7304 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7304 ⟨trivial, a7303, trivial⟩

theorem a7305 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7306 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0182.g7306 ⟨a7305, a7304, trivial, trivial⟩

theorem a7307 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7307 ⟨trivial, a7306, trivial⟩

theorem a7308 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0182.g7308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7309 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 0 Block0182.g7309 ⟨a7308, a7307, a7301, trivial⟩

theorem a7310 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7310 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7311 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7311 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7312 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7312 ⟨trivial, a7311, trivial⟩

theorem a7313 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 11 Block0182.g7313 ⟨trivial, a7312, trivial, trivial, trivial⟩

theorem a7314 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7314 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7315 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0182.g7315 ⟨trivial, a7314, trivial⟩

theorem a7316 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0182.g7316 ⟨trivial, a7315, trivial, a7313, trivial⟩

theorem a7317 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0182.g7317 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7318 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0182.g7318 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7319 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 3 Block0182.g7319 ⟨a7318, trivial, trivial, trivial⟩

theorem a7320 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7320 ⟨trivial, a7319, trivial⟩

theorem a7321 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 10 1023 Block0183.g7321 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7322 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0183.g7322 ⟨a7321, a7320, a7317, a7316, trivial, trivial, trivial, a7310, trivial⟩

theorem a7323 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0183.g7323 ⟨a7322, a7309, trivial, trivial⟩

theorem a7324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0183.g7324 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7325 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 1 Block0183.g7325 ⟨a7324, trivial, trivial⟩

theorem a7326 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7326 ⟨trivial, a7325, trivial⟩

theorem a7327 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 5 Block0183.g7327 ⟨trivial, a7326, trivial, trivial⟩

theorem a7328 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7328 ⟨trivial, trivial, trivial, trivial⟩

theorem a7329 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 2 Block0183.g7329 ⟨a7328, trivial, a7327, trivial⟩

theorem a7330 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 3 Block0183.g7330 ⟨trivial, trivial, trivial⟩

theorem a7331 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7331 ⟨trivial, a7330, trivial⟩

theorem a7332 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0183.g7332 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7333 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0183.g7333 ⟨a7332, a7331, trivial, trivial⟩

theorem a7334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7334 ⟨trivial, trivial, a7333, trivial⟩

theorem a7335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7335 ⟨trivial, trivial, trivial, trivial⟩

theorem a7336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7336 ⟨trivial, a7335, trivial⟩

theorem a7337 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7337 ⟨trivial, a7336, trivial⟩

theorem a7338 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0183.g7338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7339 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0183.g7339 ⟨a7338, a7337, trivial, trivial⟩

theorem a7340 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7340 ⟨trivial, a7339, trivial⟩

theorem a7341 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 4 Block0183.g7341 ⟨trivial, a7340, a7334, trivial⟩

theorem a7342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7342 ⟨trivial, trivial, trivial, trivial⟩

theorem a7343 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7343 ⟨trivial, trivial, trivial, trivial⟩

theorem a7344 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7344 ⟨trivial, a7343, trivial⟩

theorem a7345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 10 Block0183.g7345 ⟨trivial, a7344, trivial, a7342, trivial⟩

theorem a7346 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 5 31 Block0183.g7346 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7347 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 0 Block0183.g7347 ⟨a7346, a7345, trivial⟩

theorem a7348 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0183.g7348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7349 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 7 127 Block0183.g7349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7350 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 6 Block0183.g7350 ⟨a7349, trivial, trivial, a7348, trivial⟩

theorem a7351 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0183.g7351 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7352 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 6 Block0183.g7352 ⟨trivial, trivial, a7351, trivial⟩

theorem a7353 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 4 15 Block0183.g7353 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a7354 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 7 Block0183.g7354 ⟨trivial, trivial, trivial, trivial⟩

theorem a7355 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7355 ⟨trivial, a7354, trivial⟩

theorem a7356 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 9 511 Block0183.g7356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a7357 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 8 14 Block0183.g7357 ⟨a7356, a7355, a7353, a7352, trivial, trivial, trivial, a7350, trivial⟩

theorem a7358 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 3 1 Block0183.g7358 ⟨a7357, a7347, trivial, trivial⟩

theorem a7359 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 3, 2, 1, 1, 0, 0] :=
  good_split _ _ 300 _ 2 2 Block0183.g7359 ⟨trivial, a7358, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
