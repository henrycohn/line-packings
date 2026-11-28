module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1032
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1033
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1034
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1035
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0257

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a41280 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1032.g41280 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41281 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1032.g41281 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41282 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1032.g41282 ⟨a41281, trivial, trivial⟩

theorem a41283 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41283 ⟨trivial, a41282, trivial⟩

theorem a41284 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41284 ⟨trivial, a41283, trivial⟩

theorem a41285 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1032.g41285 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41286 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1032.g41286 ⟨a41285, a41284, a41280, trivial, trivial⟩

theorem a41287 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1032.g41287 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41288 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1032.g41288 ⟨a41287, trivial, trivial⟩

theorem a41289 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1032.g41289 ⟨trivial, trivial, a41288, trivial⟩

theorem a41290 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41290 ⟨trivial, a41289, trivial⟩

theorem a41291 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1032.g41291 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41292 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1032.g41292 ⟨a41291, a41290, trivial, trivial, trivial⟩

theorem a41293 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41293 ⟨trivial, a41292, trivial⟩

theorem a41294 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1032.g41294 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41295 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1032.g41295 ⟨a41294, a41293, trivial, trivial, trivial, trivial, a41286, trivial⟩

theorem a41296 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1032.g41296 ⟨a41295, a41279, a41248, a41247, trivial⟩

theorem a41297 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1032.g41297 ⟨trivial, trivial, trivial, trivial⟩

theorem a41298 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41298 ⟨trivial, a41297, trivial⟩

theorem a41299 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1032.g41299 ⟨trivial, a41298, trivial, trivial⟩

theorem a41300 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1032.g41300 ⟨a41299, trivial⟩

theorem a41301 : GoodAt (mkPar 12 5) tab12 [1, 3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1032.g41301 ⟨a41300, trivial⟩

theorem a41302 : GoodAt (mkPar 12 5) tab12 [3, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1032.g41302 ⟨a41301, trivial, trivial⟩

theorem a41303 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1032.g41303 ⟨trivial, trivial, trivial, trivial⟩

theorem a41304 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1032.g41304 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41305 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1032.g41305 ⟨a41304, a41303, trivial⟩

theorem a41306 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1032.g41306 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41307 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1032.g41307 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41308 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1032.g41308 ⟨a41307, a41306, trivial⟩

theorem a41309 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41309 ⟨trivial, a41308, trivial⟩

theorem a41310 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41310 ⟨trivial, a41309, trivial⟩

theorem a41311 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1032.g41311 ⟨trivial, trivial, trivial, trivial⟩

theorem a41312 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1032.g41312 ⟨trivial, trivial, a41311, trivial⟩

theorem a41313 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1032.g41313 ⟨trivial, trivial, trivial, trivial⟩

theorem a41314 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41314 ⟨trivial, a41313, trivial⟩

theorem a41315 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1032.g41315 ⟨trivial, a41314, trivial⟩

theorem a41316 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1032.g41316 ⟨trivial, trivial, trivial⟩

theorem a41317 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1032.g41317 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41318 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1032.g41318 ⟨a41317, a41316, a41315, trivial, trivial, trivial, trivial, a41312, trivial⟩

theorem a41319 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1032.g41319 ⟨a41318, a41310, trivial, trivial, trivial, a41305, trivial⟩

theorem a41320 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1033.g41320 ⟨a41319, trivial, trivial⟩

theorem a41321 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1033.g41321 ⟨trivial, trivial, trivial, trivial⟩

theorem a41322 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1033.g41322 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41323 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1033.g41323 ⟨a41322, a41321, trivial⟩

theorem a41324 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41324 ⟨trivial, a41323, trivial⟩

theorem a41325 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1033.g41325 ⟨trivial, trivial, trivial, trivial⟩

theorem a41326 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1033.g41326 ⟨trivial, trivial, trivial, trivial⟩

theorem a41327 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1033.g41327 ⟨trivial, trivial, a41326, trivial⟩

theorem a41328 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41328 ⟨trivial, a41327, trivial⟩

theorem a41329 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1033.g41329 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41330 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1033.g41330 ⟨a41329, a41328, trivial, trivial, trivial, trivial, a41325, trivial⟩

theorem a41331 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1033.g41331 ⟨a41330, a41324, trivial, trivial⟩

theorem a41332 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1033.g41332 ⟨trivial, trivial, trivial, trivial⟩

theorem a41333 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1033.g41333 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41334 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1033.g41334 ⟨a41333, a41332, trivial⟩

theorem a41335 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41335 ⟨trivial, a41334, trivial⟩

theorem a41336 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1033.g41336 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41337 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1033.g41337 ⟨a41336, a41335, trivial, trivial⟩

theorem a41338 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41338 ⟨trivial, a41337, trivial⟩

theorem a41339 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41339 ⟨trivial, a41338, trivial⟩

theorem a41340 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1033.g41340 ⟨trivial, trivial, trivial⟩

theorem a41341 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41341 ⟨trivial, a41340, trivial⟩

theorem a41342 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1033.g41342 ⟨trivial, a41341, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41343 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1033.g41343 ⟨a41342, trivial, trivial⟩

theorem a41344 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41344 ⟨trivial, a41343, trivial⟩

theorem a41345 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1033.g41345 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41346 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1033.g41346 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41347 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41347 ⟨trivial, a41346, trivial⟩

theorem a41348 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41348 ⟨trivial, a41347, trivial⟩

theorem a41349 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 222 Block1033.g41349 ⟨trivial, trivial, a41348, trivial, trivial, trivial, trivial, a41345, trivial⟩

theorem a41350 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1033.g41350 ⟨a41349, a41344, a41339, trivial, trivial, a41331, trivial⟩

theorem a41351 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1033.g41351 ⟨a41350, a41320, trivial⟩

theorem a41352 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1033.g41352 ⟨trivial, trivial, trivial⟩

theorem a41353 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1033.g41353 ⟨trivial, a41352, trivial⟩

theorem a41354 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1033.g41354 ⟨a41353, a41351, trivial⟩

theorem a41355 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1033.g41355 ⟨trivial, trivial, trivial, trivial⟩

theorem a41356 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1033.g41356 ⟨trivial, a41355, trivial, trivial, trivial, trivial, trivial⟩

theorem a41357 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1033.g41357 ⟨a41356, trivial, trivial⟩

theorem a41358 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1033.g41358 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41359 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1033.g41359 ⟨a41358, a41357, trivial⟩

theorem a41360 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1034.g41360 ⟨trivial, trivial, trivial, trivial⟩

theorem a41361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1034.g41361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41362 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1034.g41362 ⟨a41361, trivial, trivial⟩

theorem a41363 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1034.g41363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41364 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1034.g41364 ⟨a41363, trivial, trivial⟩

theorem a41365 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41365 ⟨trivial, a41364, trivial⟩

theorem a41366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1034.g41366 ⟨trivial, trivial, trivial, trivial⟩

theorem a41367 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1034.g41367 ⟨trivial, trivial, trivial, trivial⟩

theorem a41368 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41368 ⟨trivial, a41367, trivial⟩

theorem a41369 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block1034.g41369 ⟨trivial, a41368, trivial, trivial, trivial, trivial, a41366, trivial⟩

theorem a41370 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1034.g41370 ⟨a41369, a41365, a41362, trivial⟩

theorem a41371 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41371 ⟨trivial, a41370, trivial⟩

theorem a41372 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1034.g41372 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41373 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41373 ⟨trivial, a41372, trivial⟩

theorem a41374 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1034.g41374 ⟨trivial, a41373, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41375 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1034.g41375 ⟨a41374, a41371, a41360, trivial, trivial, a41359, trivial⟩

theorem a41376 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1034.g41376 ⟨a41375, a41354, trivial, trivial⟩

theorem a41377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1034.g41377 ⟨trivial, trivial, trivial⟩

theorem a41378 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1034.g41378 ⟨trivial, trivial, trivial⟩

theorem a41379 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41379 ⟨trivial, a41378, trivial⟩

theorem a41380 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41380 ⟨trivial, a41379, trivial⟩

theorem a41381 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1034.g41381 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41382 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1034.g41382 ⟨a41381, a41380, trivial, trivial, trivial, a41377, trivial⟩

theorem a41383 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1034.g41383 ⟨a41382, trivial, trivial⟩

theorem a41384 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1034.g41384 ⟨trivial, trivial, trivial⟩

theorem a41385 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41385 ⟨trivial, a41384, trivial⟩

theorem a41386 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1034.g41386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41387 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1034.g41387 ⟨a41386, a41385, trivial, trivial⟩

theorem a41388 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1034.g41388 ⟨trivial, trivial, trivial, trivial⟩

theorem a41389 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41389 ⟨trivial, a41388, trivial⟩

theorem a41390 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41390 ⟨trivial, a41389, trivial⟩

theorem a41391 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1034.g41391 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41392 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1034.g41392 ⟨a41391, trivial, a41390, trivial, trivial, a41387, trivial⟩

theorem a41393 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1034.g41393 ⟨a41392, a41383, trivial⟩

theorem a41394 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1034.g41394 ⟨trivial, a41393, trivial⟩

theorem a41395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1034.g41395 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41396 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1034.g41396 ⟨a41395, trivial, trivial⟩

theorem a41397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1034.g41397 ⟨trivial, trivial, a41396, trivial⟩

theorem a41398 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1034.g41398 ⟨trivial, trivial, trivial, trivial⟩

theorem a41399 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1034.g41399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41400 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1035.g41400 ⟨a41399, trivial, trivial, trivial⟩

theorem a41401 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41401 ⟨trivial, a41400, trivial⟩

theorem a41402 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1035.g41402 ⟨trivial, a41401, a41398, trivial⟩

theorem a41403 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41403 ⟨trivial, a41402, trivial⟩

theorem a41404 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41404 ⟨trivial, a41403, trivial⟩

theorem a41405 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1035.g41405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41406 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1035.g41406 ⟨a41405, trivial, trivial⟩

theorem a41407 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1035.g41407 ⟨trivial, trivial, a41406, trivial⟩

theorem a41408 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41408 ⟨trivial, a41407, trivial⟩

theorem a41409 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1035.g41409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a41410 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41410 ⟨trivial, a41409, trivial⟩

theorem a41411 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41411 ⟨trivial, a41410, trivial⟩

theorem a41412 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 223 Block1035.g41412 ⟨trivial, trivial, a41411, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41413 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1035.g41413 ⟨a41412, a41408, a41404, trivial, trivial, a41397, trivial⟩

theorem a41414 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1035.g41414 ⟨a41413, a41394, trivial, trivial⟩

theorem a41415 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41415 ⟨trivial, a41414, trivial⟩

theorem a41416 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1035.g41416 ⟨trivial, trivial, trivial⟩

theorem a41417 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41417 ⟨trivial, a41416, trivial⟩

theorem a41418 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1035.g41418 ⟨trivial, a41417, trivial, trivial, trivial⟩

theorem a41419 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1035.g41419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41420 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1035.g41420 ⟨a41419, trivial, trivial⟩

theorem a41421 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1035.g41421 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41422 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1035.g41422 ⟨a41421, a41420, trivial⟩

theorem a41423 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41423 ⟨trivial, a41422, trivial⟩

theorem a41424 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1035.g41424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41425 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block1035.g41425 ⟨a41424, a41423, a41418, trivial, trivial⟩

theorem a41426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1035.g41426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41427 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1035.g41427 ⟨a41426, trivial, trivial⟩

theorem a41428 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1035.g41428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41429 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1035.g41429 ⟨a41428, trivial, a41427, trivial⟩

theorem a41430 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41430 ⟨trivial, a41429, trivial⟩

theorem a41431 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1035.g41431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41432 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1035.g41432 ⟨a41431, a41430, trivial, trivial, trivial⟩

theorem a41433 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41433 ⟨trivial, a41432, trivial⟩

theorem a41434 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1035.g41434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a41435 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1035.g41435 ⟨a41434, a41433, trivial, trivial, trivial, a41425, trivial⟩

theorem a41436 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1035.g41436 ⟨a41435, a41415, a41376, trivial⟩

theorem a41437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1035.g41437 ⟨trivial, trivial, trivial⟩

theorem a41438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1035.g41438 ⟨trivial, a41437, trivial⟩

theorem a41439 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 4, 3, 1, 0, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1035.g41439 ⟨trivial, a41438, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
