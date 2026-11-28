module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2056
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2057
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2058
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2059
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0513

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a82240 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2056.g82240 ⟨a82239, a82236, trivial, trivial⟩

theorem a82241 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2056.g82241 ⟨trivial, trivial, trivial⟩

theorem a82242 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82242 ⟨trivial, a82241, trivial⟩

theorem a82243 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82243 ⟨trivial, a82242, trivial⟩

theorem a82244 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2056.g82244 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82245 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2056.g82245 ⟨a82244, a82243, trivial, trivial⟩

theorem a82246 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82246 ⟨trivial, a82245, trivial⟩

theorem a82247 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2056.g82247 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82248 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2056.g82248 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82249 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82249 ⟨trivial, a82248, trivial⟩

theorem a82250 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2056.g82250 ⟨trivial, a82249, trivial, trivial, trivial, a82247, trivial⟩

theorem a82251 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2056.g82251 ⟨a82250, a82246, a82240, trivial⟩

theorem a82252 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82252 ⟨trivial, a82251, trivial⟩

theorem a82253 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2056.g82253 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82254 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2056.g82254 ⟨trivial, trivial, trivial⟩

theorem a82255 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82255 ⟨trivial, a82254, trivial⟩

theorem a82256 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2056.g82256 ⟨trivial, a82255, trivial, trivial, trivial⟩

theorem a82257 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2056.g82257 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82258 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82258 ⟨trivial, a82257, trivial⟩

theorem a82259 : GoodAt (mkPar 12 5) tab12 [0, 5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block2056.g82259 ⟨trivial, a82258, trivial, a82256, trivial⟩

theorem a82260 : GoodAt (mkPar 12 5) tab12 [5, 6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82260 ⟨trivial, a82259, trivial⟩

theorem a82261 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2056.g82261 ⟨trivial, a82260, trivial, trivial, trivial, trivial, a82253, trivial⟩

theorem a82262 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2056.g82262 ⟨a82261, a82252, trivial, a82230, trivial, trivial, a82229, trivial⟩

theorem a82263 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2056.g82263 ⟨a82262, a82226, trivial, trivial, a82196, trivial⟩

theorem a82264 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2056.g82264 ⟨a82263, trivial, trivial⟩

theorem a82265 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2056.g82265 ⟨trivial, trivial, trivial⟩

theorem a82266 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2056.g82266 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82267 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2056.g82267 ⟨a82266, trivial, trivial, trivial, a82265, trivial⟩

theorem a82268 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2056.g82268 ⟨a82267, trivial, trivial⟩

theorem a82269 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2056.g82269 ⟨trivial, trivial, trivial⟩

theorem a82270 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82270 ⟨trivial, a82269, trivial⟩

theorem a82271 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2056.g82271 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82272 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2056.g82272 ⟨a82271, a82270, trivial, trivial⟩

theorem a82273 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2056.g82273 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82274 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2056.g82274 ⟨a82273, trivial, trivial, trivial, a82272, trivial⟩

theorem a82275 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2056.g82275 ⟨a82274, a82268, trivial⟩

theorem a82276 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2056.g82276 ⟨trivial, a82275, trivial⟩

theorem a82277 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2056.g82277 ⟨trivial, trivial, trivial, trivial⟩

theorem a82278 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2056.g82278 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82279 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2056.g82279 ⟨a82278, trivial, trivial⟩

theorem a82280 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2057.g82280 ⟨trivial, trivial, a82279, trivial⟩

theorem a82281 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82281 ⟨trivial, a82280, trivial⟩

theorem a82282 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2057.g82282 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82283 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2057.g82283 ⟨a82282, a82281, trivial, trivial, trivial, trivial, a82277, trivial⟩

theorem a82284 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2057.g82284 ⟨a82283, a82276, trivial, trivial⟩

theorem a82285 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2057.g82285 ⟨trivial, trivial, trivial⟩

theorem a82286 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82286 ⟨trivial, a82285, trivial⟩

theorem a82287 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2057.g82287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82288 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2057.g82288 ⟨a82287, trivial, trivial, trivial, trivial, a82286, trivial⟩

theorem a82289 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2057.g82289 ⟨a82288, trivial, trivial⟩

theorem a82290 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2057.g82290 ⟨trivial, trivial, trivial⟩

theorem a82291 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82291 ⟨trivial, a82290, trivial⟩

theorem a82292 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2057.g82292 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82293 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2057.g82293 ⟨a82292, a82291, trivial, trivial⟩

theorem a82294 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2057.g82294 ⟨trivial, trivial, trivial, trivial⟩

theorem a82295 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82295 ⟨trivial, a82294, trivial⟩

theorem a82296 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2057.g82296 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82297 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2057.g82297 ⟨a82296, a82295, trivial, trivial, a82293, trivial⟩

theorem a82298 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2057.g82298 ⟨a82297, a82289, trivial⟩

theorem a82299 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82299 ⟨trivial, a82298, trivial⟩

theorem a82300 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2057.g82300 ⟨trivial, trivial, trivial, trivial⟩

theorem a82301 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2057.g82301 ⟨trivial, trivial, trivial⟩

theorem a82302 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82302 ⟨trivial, a82301, trivial⟩

theorem a82303 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2057.g82303 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82304 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2057.g82304 ⟨a82303, a82302, trivial, trivial⟩

theorem a82305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2057.g82305 ⟨trivial, trivial, trivial, trivial⟩

theorem a82306 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82306 ⟨trivial, a82305, trivial⟩

theorem a82307 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2057.g82307 ⟨trivial, a82306, a82304, trivial⟩

theorem a82308 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82308 ⟨trivial, a82307, trivial⟩

theorem a82309 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2057.g82309 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82310 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2057.g82310 ⟨a82309, a82308, trivial, trivial, trivial, a82300, trivial⟩

theorem a82311 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2057.g82311 ⟨a82310, a82299, trivial, trivial⟩

theorem a82312 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82312 ⟨trivial, a82311, trivial⟩

theorem a82313 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2057.g82313 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82314 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2057.g82314 ⟨a82313, trivial, trivial⟩

theorem a82315 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2057.g82315 ⟨trivial, trivial, a82314, trivial⟩

theorem a82316 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2057.g82316 ⟨trivial, a82315, trivial⟩

theorem a82317 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2057.g82317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82318 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2057.g82318 ⟨a82317, a82316, trivial, trivial, trivial⟩

theorem a82319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2057.g82319 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82320 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2058.g82320 ⟨a82319, trivial, trivial⟩

theorem a82321 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2058.g82321 ⟨trivial, trivial, a82320, trivial⟩

theorem a82322 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82322 ⟨trivial, a82321, trivial⟩

theorem a82323 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2058.g82323 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82324 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2058.g82324 ⟨a82323, a82322, trivial, trivial, trivial⟩

theorem a82325 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82325 ⟨trivial, a82324, trivial⟩

theorem a82326 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2058.g82326 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82327 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82327 ⟨trivial, a82326, trivial⟩

theorem a82328 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2058.g82328 ⟨trivial, a82327, trivial, trivial, trivial, trivial⟩

theorem a82329 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82329 ⟨trivial, a82328, trivial⟩

theorem a82330 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2058.g82330 ⟨trivial, a82329, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82331 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2058.g82331 ⟨a82330, a82325, trivial, trivial, trivial, trivial, a82318, trivial⟩

theorem a82332 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2058.g82332 ⟨a82331, a82312, trivial, trivial, a82284, trivial⟩

theorem a82333 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2058.g82333 ⟨a82332, a82264, trivial⟩

theorem a82334 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2058.g82334 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82335 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2058.g82335 ⟨a82334, trivial, trivial⟩

theorem a82336 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2058.g82336 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82337 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2058.g82337 ⟨a82336, a82335, trivial⟩

theorem a82338 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82338 ⟨trivial, a82337, trivial⟩

theorem a82339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2058.g82339 ⟨a82338, a82333, trivial⟩

theorem a82340 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2058.g82340 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82341 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2058.g82341 ⟨a82340, trivial, trivial⟩

theorem a82342 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82342 ⟨trivial, a82341, trivial⟩

theorem a82343 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2058.g82343 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82344 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2058.g82344 ⟨a82343, trivial, trivial⟩

theorem a82345 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2058.g82345 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82346 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2058.g82346 ⟨a82345, a82344, trivial⟩

theorem a82347 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82347 ⟨trivial, a82346, trivial⟩

theorem a82348 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2058.g82348 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82349 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2058.g82349 ⟨trivial, trivial, trivial, a82348, trivial⟩

theorem a82350 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2058.g82350 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2058.g82351 ⟨trivial, trivial, trivial, trivial⟩

theorem a82352 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82352 ⟨trivial, a82351, trivial⟩

theorem a82353 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2058.g82353 ⟨trivial, a82352, trivial, trivial⟩

theorem a82354 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2058.g82354 ⟨trivial, trivial, a82353, trivial⟩

theorem a82355 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2058.g82355 ⟨trivial, a82354, trivial⟩

theorem a82356 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2058.g82356 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82357 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 39 Block2058.g82357 ⟨a82356, a82355, trivial, a82350, a82349, trivial, trivial, trivial, trivial⟩

theorem a82358 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2058.g82358 ⟨a82357, a82347, trivial, trivial, a82342, trivial⟩

theorem a82359 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2058.g82359 ⟨a82358, trivial, trivial⟩

theorem a82360 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2059.g82360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82361 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2059.g82361 ⟨a82360, trivial, trivial⟩

theorem a82362 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2059.g82362 ⟨trivial, trivial, a82361, trivial⟩

theorem a82363 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2059.g82363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82364 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2059.g82364 ⟨a82363, trivial, trivial⟩

theorem a82365 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82365 ⟨trivial, a82364, trivial⟩

theorem a82366 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82366 ⟨trivial, a82365, trivial⟩

theorem a82367 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2059.g82367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a82368 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2059.g82368 ⟨trivial, trivial, trivial, trivial⟩

theorem a82369 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2059.g82369 ⟨trivial, trivial, trivial, trivial⟩

theorem a82370 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82370 ⟨trivial, a82369, trivial⟩

theorem a82371 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82371 ⟨trivial, a82370, trivial⟩

theorem a82372 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82372 ⟨trivial, a82371, trivial⟩

theorem a82373 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2059.g82373 ⟨trivial, trivial, trivial, trivial⟩

theorem a82374 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2059.g82374 ⟨trivial, trivial, a82373, trivial⟩

theorem a82375 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82375 ⟨trivial, a82374, trivial⟩

theorem a82376 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2059.g82376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82377 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 46 Block2059.g82377 ⟨a82376, a82375, a82372, trivial, a82368, trivial, trivial, trivial, a82367, trivial⟩

theorem a82378 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2059.g82378 ⟨a82377, a82366, trivial, trivial, a82362, trivial⟩

theorem a82379 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2059.g82379 ⟨a82378, trivial, trivial⟩

theorem a82380 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82380 ⟨trivial, a82379, trivial⟩

theorem a82381 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2059.g82381 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82382 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2059.g82382 ⟨a82381, trivial, trivial⟩

theorem a82383 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82383 ⟨trivial, a82382, trivial⟩

theorem a82384 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82384 ⟨trivial, a82383, trivial⟩

theorem a82385 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2059.g82385 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82386 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2059.g82386 ⟨a82385, a82384, trivial, trivial⟩

theorem a82387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2059.g82387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82388 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2059.g82388 ⟨a82387, trivial, trivial⟩

theorem a82389 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82389 ⟨trivial, a82388, trivial⟩

theorem a82390 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82390 ⟨trivial, a82389, trivial⟩

theorem a82391 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2059.g82391 ⟨trivial, trivial, trivial, trivial⟩

theorem a82392 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82392 ⟨trivial, a82391, trivial⟩

theorem a82393 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2059.g82393 ⟨trivial, a82392, trivial, trivial, trivial, trivial, trivial⟩

theorem a82394 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2059.g82394 ⟨a82393, a82390, trivial, trivial⟩

theorem a82395 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2059.g82395 ⟨trivial, a82394, trivial⟩

theorem a82396 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2059.g82396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a82397 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2059.g82397 ⟨a82396, a82395, trivial, trivial, trivial, a82386, trivial⟩

theorem a82398 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2059.g82398 ⟨a82397, a82380, a82359, trivial⟩

theorem a82399 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 3, 4, 1, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2059.g82399 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
