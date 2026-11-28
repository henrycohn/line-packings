module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2356
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2357
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2358
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2359
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0588

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a94240 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94240 ⟨trivial, a94239, trivial⟩

theorem a94241 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2356.g94241 ⟨trivial, a94240, trivial, trivial, trivial, trivial⟩

theorem a94242 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94242 ⟨trivial, a94241, trivial⟩

theorem a94243 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94243 ⟨trivial, a94242, trivial⟩

theorem a94244 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2356.g94244 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94245 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94245 ⟨trivial, a94244, trivial⟩

theorem a94246 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 158 Block2356.g94246 ⟨trivial, a94245, a94243, trivial, trivial, trivial, trivial, a94238, trivial⟩

theorem a94247 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2356.g94247 ⟨a94246, a94237, a94231, trivial, trivial, trivial, a94219, trivial⟩

theorem a94248 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2356.g94248 ⟨a94247, a94209, trivial, trivial, a94172, trivial⟩

theorem a94249 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2356.g94249 ⟨a94248, a94108, trivial⟩

theorem a94250 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2356.g94250 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94251 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2356.g94251 ⟨a94250, trivial, trivial⟩

theorem a94252 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2356.g94252 ⟨trivial, trivial, trivial⟩

theorem a94253 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94253 ⟨trivial, a94252, trivial⟩

theorem a94254 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2356.g94254 ⟨trivial, a94253, trivial, trivial⟩

theorem a94255 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94255 ⟨trivial, a94254, trivial⟩

theorem a94256 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94256 ⟨trivial, a94255, trivial⟩

theorem a94257 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2356.g94257 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94258 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2356.g94258 ⟨a94257, trivial, trivial⟩

theorem a94259 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2356.g94259 ⟨a94258, trivial⟩

theorem a94260 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2356.g94260 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94261 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2356.g94261 ⟨a94260, a94259, a94256, trivial, trivial, a94251, trivial⟩

theorem a94262 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2356.g94262 ⟨a94261, trivial, trivial⟩

theorem a94263 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2356.g94263 ⟨trivial, trivial, trivial, trivial⟩

theorem a94264 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2356.g94264 ⟨trivial, trivial, trivial, trivial, a94263, trivial⟩

theorem a94265 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2356.g94265 ⟨a94264, a94262, trivial⟩

theorem a94266 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94266 ⟨trivial, a94265, trivial⟩

theorem a94267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2356.g94267 ⟨a94266, a94249, trivial⟩

theorem a94268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2356.g94268 ⟨trivial, trivial, trivial, trivial⟩

theorem a94269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2356.g94269 ⟨trivial, trivial, a94268, trivial⟩

theorem a94270 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2356.g94270 ⟨trivial, trivial, trivial, trivial⟩

theorem a94271 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2356.g94271 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94272 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2356.g94272 ⟨trivial, trivial, trivial, trivial⟩

theorem a94273 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2356.g94273 ⟨trivial, trivial, a94272, trivial⟩

theorem a94274 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94274 ⟨trivial, a94273, trivial⟩

theorem a94275 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2356.g94275 ⟨trivial, a94274, trivial⟩

theorem a94276 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2356.g94276 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94277 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2356.g94277 ⟨a94276, a94275, a94271, a94270, trivial, trivial, a94269, trivial⟩

theorem a94278 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2356.g94278 ⟨a94277, trivial, trivial⟩

theorem a94279 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2356.g94279 ⟨trivial, trivial, trivial⟩

theorem a94280 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94280 ⟨trivial, a94279, trivial⟩

theorem a94281 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2357.g94281 ⟨trivial, a94280, trivial, trivial⟩

theorem a94282 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2357.g94282 ⟨trivial, trivial, trivial, trivial⟩

theorem a94283 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94283 ⟨trivial, a94282, trivial⟩

theorem a94284 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94284 ⟨trivial, a94283, trivial⟩

theorem a94285 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2357.g94285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94286 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2357.g94286 ⟨a94285, a94284, trivial, trivial⟩

theorem a94287 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94287 ⟨trivial, a94286, trivial⟩

theorem a94288 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2357.g94288 ⟨trivial, a94287, trivial, a94281, trivial⟩

theorem a94289 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2357.g94289 ⟨trivial, trivial, trivial⟩

theorem a94290 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94290 ⟨trivial, a94289, trivial⟩

theorem a94291 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2357.g94291 ⟨trivial, a94290, trivial, trivial⟩

theorem a94292 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94292 ⟨trivial, a94291, trivial⟩

theorem a94293 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2357.g94293 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94294 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2357.g94294 ⟨a94293, a94292, trivial, a94288, trivial⟩

theorem a94295 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2357.g94295 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94296 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2357.g94296 ⟨a94295, trivial, trivial⟩

theorem a94297 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2357.g94297 ⟨trivial, trivial, trivial⟩

theorem a94298 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 2, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94298 ⟨trivial, a94297, trivial⟩

theorem a94299 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block2357.g94299 ⟨trivial, a94298, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94300 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2357.g94300 ⟨a94299, trivial, trivial⟩

theorem a94301 : GoodAt (mkPar 12 5) tab12 [2, 4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94301 ⟨trivial, a94300, trivial⟩

theorem a94302 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2357.g94302 ⟨trivial, a94301, trivial, a94296, trivial⟩

theorem a94303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2357.g94303 ⟨trivial, trivial, trivial, trivial⟩

theorem a94304 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2357.g94304 ⟨trivial, trivial, a94303, trivial⟩

theorem a94305 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2357.g94305 ⟨trivial, trivial, trivial, trivial⟩

theorem a94306 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2357.g94306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94307 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2357.g94307 ⟨trivial, trivial, trivial, trivial⟩

theorem a94308 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2357.g94308 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94309 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2357.g94309 ⟨a94308, a94307, trivial⟩

theorem a94310 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94310 ⟨trivial, a94309, trivial⟩

theorem a94311 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2357.g94311 ⟨trivial, trivial, trivial, trivial⟩

theorem a94312 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2357.g94312 ⟨trivial, trivial, trivial⟩

theorem a94313 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2357.g94313 ⟨a94312, trivial⟩

theorem a94314 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 254 Block2357.g94314 ⟨a94313, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a94311, trivial⟩

theorem a94315 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2357.g94315 ⟨a94314, a94310, a94306, a94305, trivial, trivial, a94304, trivial⟩

theorem a94316 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2357.g94316 ⟨a94315, trivial, trivial⟩

theorem a94317 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2357.g94317 ⟨trivial, a94316, trivial⟩

theorem a94318 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2357.g94318 ⟨trivial, trivial, trivial⟩

theorem a94319 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2357.g94319 ⟨trivial, a94318, trivial, trivial⟩

theorem a94320 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2358.g94320 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94321 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2358.g94321 ⟨a94320, trivial⟩

theorem a94322 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2358.g94322 ⟨trivial, a94321, trivial, trivial, trivial⟩

theorem a94323 : GoodAt (mkPar 12 5) tab12 [4, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2358.g94323 ⟨trivial, trivial, trivial, a94322, trivial⟩

theorem a94324 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94324 ⟨trivial, trivial, trivial, trivial⟩

theorem a94325 : GoodAt (mkPar 12 5) tab12 [2, 5, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94325 ⟨trivial, a94324, trivial⟩

theorem a94326 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2358.g94326 ⟨trivial, a94325, trivial, trivial, trivial⟩

theorem a94327 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94327 ⟨trivial, trivial, trivial, trivial⟩

theorem a94328 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94328 ⟨trivial, a94327, trivial⟩

theorem a94329 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94329 ⟨trivial, a94328, trivial⟩

theorem a94330 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2358.g94330 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94331 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2358.g94331 ⟨a94330, a94329, trivial, trivial⟩

theorem a94332 : GoodAt (mkPar 12 5) tab12 [7, 6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94332 ⟨trivial, a94331, trivial⟩

theorem a94333 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 334 Block2358.g94333 ⟨trivial, a94332, trivial, a94326, a94323, trivial, trivial, trivial, a94319, trivial⟩

theorem a94334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2358.g94334 ⟨a94333, a94317, a94302, a94294, trivial, trivial, a94278, trivial⟩

theorem a94335 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2358.g94335 ⟨a94334, trivial, trivial⟩

theorem a94336 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94336 ⟨trivial, trivial, trivial, trivial⟩

theorem a94337 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2358.g94337 ⟨trivial, trivial, a94336, trivial⟩

theorem a94338 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2358.g94338 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94339 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 62 Block2358.g94339 ⟨a94338, trivial, trivial, trivial, trivial, trivial, a94337, trivial⟩

theorem a94340 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2358.g94340 ⟨a94339, trivial, trivial, trivial⟩

theorem a94341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94341 ⟨trivial, trivial, trivial, trivial⟩

theorem a94342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94342 ⟨trivial, a94341, trivial⟩

theorem a94343 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94343 ⟨trivial, a94342, trivial⟩

theorem a94344 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2358.g94344 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94345 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2358.g94345 ⟨a94344, a94343, trivial, trivial⟩

theorem a94346 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94346 ⟨trivial, a94345, trivial⟩

theorem a94347 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2358.g94347 ⟨trivial, a94346, trivial, trivial⟩

theorem a94348 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2358.g94348 ⟨trivial, trivial, a94347, trivial⟩

theorem a94349 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2358.g94349 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94350 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2358.g94350 ⟨a94349, trivial, trivial⟩

theorem a94351 : GoodAt (mkPar 12 5) tab12 [1, 4, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94351 ⟨trivial, a94350, trivial⟩

theorem a94352 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2358.g94352 ⟨trivial, a94351, trivial, trivial⟩

theorem a94353 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94353 ⟨trivial, trivial, trivial, trivial⟩

theorem a94354 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2358.g94354 ⟨trivial, trivial, a94353, trivial⟩

theorem a94355 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94355 ⟨trivial, trivial, trivial, trivial⟩

theorem a94356 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2358.g94356 ⟨trivial, trivial, trivial, trivial⟩

theorem a94357 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94357 ⟨trivial, a94356, trivial⟩

theorem a94358 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2358.g94358 ⟨trivial, a94357, trivial⟩

theorem a94359 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2358.g94359 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94360 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 14 Block2359.g94360 ⟨a94359, a94358, a94355, trivial, trivial, trivial, a94354, trivial⟩

theorem a94361 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2359.g94361 ⟨a94360, trivial, trivial⟩

theorem a94362 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94362 ⟨trivial, a94361, trivial⟩

theorem a94363 : GoodAt (mkPar 12 5) tab12 [0, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2359.g94363 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2359.g94364 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94365 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94365 ⟨trivial, a94364, trivial⟩

theorem a94366 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2359.g94366 ⟨trivial, a94365, trivial, trivial⟩

theorem a94367 : GoodAt (mkPar 12 5) tab12 [5, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2359.g94367 ⟨trivial, trivial, a94366, trivial⟩

theorem a94368 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2359.g94368 ⟨trivial, trivial, trivial⟩

theorem a94369 : GoodAt (mkPar 12 5) tab12 [1, 0, 8, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94369 ⟨trivial, a94368, trivial⟩

theorem a94370 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2359.g94370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94371 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2359.g94371 ⟨a94370, a94369, trivial, trivial⟩

theorem a94372 : GoodAt (mkPar 12 5) tab12 [8, 6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94372 ⟨trivial, a94371, trivial⟩

theorem a94373 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 734 Block2359.g94373 ⟨trivial, a94372, trivial, trivial, a94367, trivial, trivial, trivial, trivial, a94363, trivial⟩

theorem a94374 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2359.g94374 ⟨a94373, a94362, a94352, a94348, trivial, trivial, a94340, trivial⟩

theorem a94375 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2359.g94375 ⟨a94374, trivial, trivial⟩

theorem a94376 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94376 ⟨trivial, a94375, trivial⟩

theorem a94377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2359.g94377 ⟨trivial, trivial, trivial, trivial⟩

theorem a94378 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2359.g94378 ⟨trivial, trivial, trivial, trivial⟩

theorem a94379 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2359.g94379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94380 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2359.g94380 ⟨a94379, trivial, a94378, trivial, trivial, trivial, a94377, trivial⟩

theorem a94381 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2359.g94381 ⟨a94380, trivial, trivial⟩

theorem a94382 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94382 ⟨trivial, a94381, trivial⟩

theorem a94383 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2359.g94383 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a94384 : GoodAt (mkPar 12 5) tab12 [0, 7, 2, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2359.g94384 ⟨trivial, trivial, trivial, trivial⟩

theorem a94385 : GoodAt (mkPar 12 5) tab12 [7, 2, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94385 ⟨trivial, a94384, trivial⟩

theorem a94386 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 375 Block2359.g94386 ⟨trivial, a94385, trivial, trivial, trivial, a94383, trivial, trivial, trivial, trivial⟩

theorem a94387 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2359.g94387 ⟨a94386, a94382, trivial, trivial⟩

theorem a94388 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2359.g94388 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2359.g94389 ⟨a94388, trivial, trivial⟩

theorem a94390 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94390 ⟨trivial, a94389, trivial⟩

theorem a94391 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2359.g94391 ⟨trivial, a94390, trivial, trivial⟩

theorem a94392 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94392 ⟨trivial, a94391, trivial⟩

theorem a94393 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2359.g94393 ⟨trivial, a94392, trivial, trivial, trivial⟩

theorem a94394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2359.g94394 ⟨trivial, trivial, trivial, trivial⟩

theorem a94395 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2359.g94395 ⟨trivial, trivial, trivial, trivial⟩

theorem a94396 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2359.g94396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a94397 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 7 46 Block2359.g94397 ⟨a94396, trivial, a94395, trivial, trivial, trivial, a94394, trivial⟩

theorem a94398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2359.g94398 ⟨a94397, trivial, trivial⟩

theorem a94399 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 0, 5, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2359.g94399 ⟨trivial, a94398, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
