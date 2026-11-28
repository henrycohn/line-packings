module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1480
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1481
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1482
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1483
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0369

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59200 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1480.g59200 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59201 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1480.g59201 ⟨a59200, a59199, trivial, trivial, trivial, trivial, a59194, trivial⟩

theorem a59202 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 3 Block1480.g59202 ⟨a59201, a59192, a59180, trivial, trivial, trivial⟩

theorem a59203 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1480.g59203 ⟨a59202, trivial, trivial⟩

theorem a59204 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1480.g59204 ⟨trivial, trivial, trivial, trivial⟩

theorem a59205 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1480.g59205 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59206 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59206 ⟨trivial, a59205, trivial⟩

theorem a59207 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59207 ⟨trivial, a59206, trivial⟩

theorem a59208 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 511 Block1480.g59208 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59209 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1480.g59209 ⟨a59208, a59207, trivial, trivial, trivial, trivial, a59204, trivial⟩

theorem a59210 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1480.g59210 ⟨a59209, trivial, trivial⟩

theorem a59211 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1480.g59211 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59212 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 7 Block1480.g59212 ⟨a59211, trivial, trivial, trivial, trivial⟩

theorem a59213 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1480.g59213 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59214 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1480.g59214 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a59213, trivial⟩

theorem a59215 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1480.g59215 ⟨a59214, a59212, trivial⟩

theorem a59216 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59216 ⟨trivial, a59215, trivial⟩

theorem a59217 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1480.g59217 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59218 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1480.g59218 ⟨trivial, trivial, a59217, trivial⟩

theorem a59219 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59219 ⟨trivial, a59218, trivial⟩

theorem a59220 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1480.g59220 ⟨trivial, a59219, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59221 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1480.g59221 ⟨a59220, a59216, trivial, trivial⟩

theorem a59222 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59222 ⟨trivial, a59221, trivial⟩

theorem a59223 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1480.g59223 ⟨trivial, trivial, trivial⟩

theorem a59224 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59224 ⟨trivial, a59223, trivial⟩

theorem a59225 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1480.g59225 ⟨trivial, a59224, trivial, trivial⟩

theorem a59226 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1480.g59226 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59227 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1480.g59227 ⟨trivial, trivial, a59226, trivial⟩

theorem a59228 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59228 ⟨trivial, a59227, trivial⟩

theorem a59229 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1480.g59229 ⟨trivial, a59228, trivial, trivial, trivial⟩

theorem a59230 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59230 ⟨trivial, a59229, trivial⟩

theorem a59231 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1480.g59231 ⟨trivial, a59230, trivial, trivial, trivial, trivial, a59225, trivial⟩

theorem a59232 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1480.g59232 ⟨a59231, a59222, trivial, trivial, a59210, trivial⟩

theorem a59233 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1480.g59233 ⟨a59232, a59203, trivial⟩

theorem a59234 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1480.g59234 ⟨trivial, trivial, trivial⟩

theorem a59235 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1480.g59235 ⟨trivial, a59234, trivial⟩

theorem a59236 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1480.g59236 ⟨trivial, a59235, trivial, trivial, trivial, trivial, trivial⟩

theorem a59237 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1480.g59237 ⟨a59236, trivial, trivial⟩

theorem a59238 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1480.g59238 ⟨trivial, trivial, trivial, trivial⟩

theorem a59239 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1480.g59239 ⟨trivial, trivial, trivial⟩

theorem a59240 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59240 ⟨trivial, a59239, trivial⟩

theorem a59241 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1481.g59241 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59242 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1481.g59242 ⟨a59241, a59240, trivial, trivial, trivial, trivial, a59238, trivial⟩

theorem a59243 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1481.g59243 ⟨a59242, trivial, trivial⟩

theorem a59244 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59244 ⟨trivial, a59243, trivial⟩

theorem a59245 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1481.g59245 ⟨trivial, trivial, trivial, trivial⟩

theorem a59246 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59246 ⟨trivial, a59245, trivial⟩

theorem a59247 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1481.g59247 ⟨trivial, a59246, trivial, trivial, trivial, trivial, trivial⟩

theorem a59248 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1481.g59248 ⟨a59247, a59244, a59237, trivial⟩

theorem a59249 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1481.g59249 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59250 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1481.g59250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1481.g59251 ⟨a59250, a59249, trivial⟩

theorem a59252 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59252 ⟨trivial, a59251, trivial⟩

theorem a59253 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1481.g59253 ⟨trivial, trivial, trivial, trivial⟩

theorem a59254 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59254 ⟨trivial, a59253, trivial⟩

theorem a59255 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1481.g59255 ⟨trivial, a59254, trivial, trivial, trivial, trivial, trivial⟩

theorem a59256 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1481.g59256 ⟨a59255, a59252, trivial, trivial⟩

theorem a59257 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1481.g59257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59258 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1481.g59258 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59259 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1481.g59259 ⟨a59258, a59257, trivial⟩

theorem a59260 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59260 ⟨trivial, a59259, trivial⟩

theorem a59261 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1481.g59261 ⟨trivial, trivial, trivial, trivial⟩

theorem a59262 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59262 ⟨trivial, a59261, trivial⟩

theorem a59263 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1481.g59263 ⟨trivial, a59262, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59264 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1481.g59264 ⟨a59263, a59260, trivial, trivial⟩

theorem a59265 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59265 ⟨trivial, a59264, trivial⟩

theorem a59266 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1481.g59266 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59267 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59267 ⟨trivial, a59266, trivial⟩

theorem a59268 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1481.g59268 ⟨trivial, a59267, trivial, trivial, trivial, trivial⟩

theorem a59269 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1481.g59269 ⟨a59268, a59265, a59256, trivial⟩

theorem a59270 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59270 ⟨trivial, a59269, trivial⟩

theorem a59271 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1481.g59271 ⟨trivial, trivial, trivial, trivial⟩

theorem a59272 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59272 ⟨trivial, a59271, trivial⟩

theorem a59273 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1481.g59273 ⟨trivial, a59272, trivial, trivial, trivial⟩

theorem a59274 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1481.g59274 ⟨trivial, trivial, trivial⟩

theorem a59275 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59275 ⟨trivial, a59274, trivial⟩

theorem a59276 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1481.g59276 ⟨trivial, a59275, trivial, trivial, trivial⟩

theorem a59277 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1481.g59277 ⟨trivial, trivial, trivial⟩

theorem a59278 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1481.g59278 ⟨trivial, a59277, trivial, trivial, trivial⟩

theorem a59279 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1481.g59279 ⟨trivial, a59278, trivial⟩

theorem a59280 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1482.g59280 ⟨trivial, a59279, trivial, a59276, trivial⟩

theorem a59281 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59281 ⟨trivial, a59280, trivial⟩

theorem a59282 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1482.g59282 ⟨trivial, a59281, trivial, trivial, trivial, trivial, a59273, trivial⟩

theorem a59283 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1482.g59283 ⟨a59282, a59270, trivial, trivial, a59248, trivial⟩

theorem a59284 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1482.g59284 ⟨a59283, a59233, trivial⟩

theorem a59285 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1482.g59285 ⟨trivial, trivial, trivial⟩

theorem a59286 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59286 ⟨trivial, a59285, trivial⟩

theorem a59287 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1482.g59287 ⟨a59286, trivial⟩

theorem a59288 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1482.g59288 ⟨a59287, a59284, trivial⟩

theorem a59289 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1482.g59289 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59290 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59290 ⟨trivial, a59289, trivial⟩

theorem a59291 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59291 ⟨trivial, a59290, trivial⟩

theorem a59292 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1482.g59292 ⟨trivial, a59291, trivial, trivial, trivial, trivial⟩

theorem a59293 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1482.g59293 ⟨a59292, trivial, trivial⟩

theorem a59294 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1482.g59294 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59295 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1482.g59295 ⟨a59294, a59293, trivial⟩

theorem a59296 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1482.g59296 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59297 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1482.g59297 ⟨a59296, trivial, trivial⟩

theorem a59298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59298 ⟨trivial, a59297, trivial⟩

theorem a59299 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59299 ⟨trivial, a59298, trivial⟩

theorem a59300 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1482.g59300 ⟨trivial, trivial, trivial, trivial⟩

theorem a59301 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59301 ⟨trivial, a59300, trivial⟩

theorem a59302 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1482.g59302 ⟨trivial, a59301, trivial, trivial, trivial, trivial, trivial⟩

theorem a59303 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1482.g59303 ⟨a59302, a59299, a59295, trivial⟩

theorem a59304 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1482.g59304 ⟨trivial, trivial, trivial⟩

theorem a59305 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1482.g59305 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59306 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1482.g59306 ⟨trivial, trivial, a59305, trivial⟩

theorem a59307 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59307 ⟨trivial, a59306, trivial⟩

theorem a59308 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1482.g59308 ⟨trivial, a59307, trivial, trivial, trivial, trivial, trivial⟩

theorem a59309 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1482.g59309 ⟨a59308, a59304, trivial, trivial⟩

theorem a59310 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1482.g59310 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59311 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1482.g59311 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59312 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1482.g59312 ⟨a59311, trivial, a59310, trivial⟩

theorem a59313 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59313 ⟨trivial, a59312, trivial⟩

theorem a59314 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59314 ⟨trivial, a59313, trivial⟩

theorem a59315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1482.g59315 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59316 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1482.g59316 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59317 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59317 ⟨trivial, a59316, trivial⟩

theorem a59318 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1482.g59318 ⟨trivial, a59317, trivial⟩

theorem a59319 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1482.g59319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59320 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1483.g59320 ⟨trivial, trivial, a59319, trivial⟩

theorem a59321 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59321 ⟨trivial, a59320, trivial⟩

theorem a59322 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1483.g59322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59323 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 14 Block1483.g59323 ⟨a59322, a59321, a59318, trivial, trivial, trivial, a59315, trivial⟩

theorem a59324 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1483.g59324 ⟨a59323, a59314, trivial, trivial⟩

theorem a59325 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59325 ⟨trivial, a59324, trivial⟩

theorem a59326 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1483.g59326 ⟨trivial, trivial, trivial, trivial⟩

theorem a59327 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1483.g59327 ⟨trivial, a59326, trivial, trivial⟩

theorem a59328 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1483.g59328 ⟨trivial, trivial, trivial, trivial⟩

theorem a59329 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59329 ⟨trivial, a59328, trivial⟩

theorem a59330 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1483.g59330 ⟨trivial, a59329, trivial, trivial, trivial⟩

theorem a59331 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59331 ⟨trivial, a59330, trivial⟩

theorem a59332 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1483.g59332 ⟨trivial, a59331, trivial, trivial, trivial, a59327, trivial⟩

theorem a59333 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1483.g59333 ⟨a59332, a59325, a59309, trivial⟩

theorem a59334 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1483.g59334 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1483.g59335 ⟨a59334, trivial, trivial, trivial⟩

theorem a59336 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59336 ⟨trivial, a59335, trivial⟩

theorem a59337 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59337 ⟨trivial, a59336, trivial⟩

theorem a59338 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1483.g59338 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59339 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59339 ⟨trivial, a59338, trivial⟩

theorem a59340 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59340 ⟨trivial, a59339, trivial⟩

theorem a59341 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 55 Block1483.g59341 ⟨trivial, trivial, a59340, trivial, trivial, trivial, trivial⟩

theorem a59342 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1483.g59342 ⟨a59341, a59337, trivial, trivial⟩

theorem a59343 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1483.g59343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59344 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1483.g59344 ⟨a59343, trivial, trivial, trivial⟩

theorem a59345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59345 ⟨trivial, a59344, trivial⟩

theorem a59346 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59346 ⟨trivial, a59345, trivial⟩

theorem a59347 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1483.g59347 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59348 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1483.g59348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59349 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59349 ⟨trivial, a59348, trivial⟩

theorem a59350 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59350 ⟨trivial, a59349, trivial⟩

theorem a59351 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1483.g59351 ⟨trivial, trivial, a59350, trivial, trivial, trivial, a59347, trivial⟩

theorem a59352 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1483.g59352 ⟨a59351, a59346, trivial, trivial⟩

theorem a59353 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59353 ⟨trivial, a59352, trivial⟩

theorem a59354 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1483.g59354 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59355 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59355 ⟨trivial, a59354, trivial⟩

theorem a59356 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1483.g59356 ⟨trivial, a59355, trivial, trivial, trivial, trivial⟩

theorem a59357 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1483.g59357 ⟨a59356, a59353, a59342, trivial⟩

theorem a59358 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1483.g59358 ⟨trivial, a59357, trivial⟩

theorem a59359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1483.g59359 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
