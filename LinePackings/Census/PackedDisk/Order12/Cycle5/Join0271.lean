module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1084
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1085
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1086
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1087
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0270

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a43360 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1084.g43360 ⟨trivial, trivial, a43359, trivial⟩

theorem a43361 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43361 ⟨trivial, a43360, trivial⟩

theorem a43362 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1084.g43362 ⟨trivial, a43361, trivial, trivial, trivial, trivial, trivial⟩

theorem a43363 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1084.g43363 ⟨a43362, a43358, a43353, trivial⟩

theorem a43364 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43364 ⟨trivial, a43363, trivial⟩

theorem a43365 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1084.g43365 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43366 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1084.g43366 ⟨a43365, trivial⟩

theorem a43367 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1084.g43367 ⟨trivial, trivial, trivial, trivial⟩

theorem a43368 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1084.g43368 ⟨trivial, trivial, trivial, trivial⟩

theorem a43369 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1084.g43369 ⟨trivial, trivial, a43368, trivial⟩

theorem a43370 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43370 ⟨trivial, a43369, trivial⟩

theorem a43371 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1084.g43371 ⟨trivial, a43370, trivial, a43367, trivial⟩

theorem a43372 : GoodAt (mkPar 12 5) tab12 [4, 4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1084.g43372 ⟨a43371, trivial⟩

theorem a43373 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1084.g43373 ⟨trivial, a43372, a43366, trivial, trivial, trivial, trivial⟩

theorem a43374 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1084.g43374 ⟨a43373, a43364, a43349, trivial, a43347, trivial⟩

theorem a43375 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1084.g43375 ⟨a43374, a43342, trivial, trivial⟩

theorem a43376 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1084.g43376 ⟨a43375, trivial, trivial⟩

theorem a43377 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1084.g43377 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43378 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1084.g43378 ⟨a43377, trivial, trivial⟩

theorem a43379 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43379 ⟨trivial, a43378, trivial⟩

theorem a43380 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1084.g43380 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43381 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1084.g43381 ⟨a43380, a43379, trivial⟩

theorem a43382 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43382 ⟨trivial, a43381, trivial⟩

theorem a43383 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1084.g43383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43384 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block1084.g43384 ⟨a43383, a43382, trivial, trivial, trivial, trivial, trivial⟩

theorem a43385 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1084.g43385 ⟨a43384, trivial, trivial⟩

theorem a43386 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1084.g43386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1084.g43387 ⟨a43386, trivial, trivial, trivial, trivial⟩

theorem a43388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1084.g43388 ⟨a43387, trivial, trivial⟩

theorem a43389 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1084.g43389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43390 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1084.g43390 ⟨a43389, a43388, trivial⟩

theorem a43391 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1084.g43391 ⟨trivial, trivial, trivial, trivial⟩

theorem a43392 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1084.g43392 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43393 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1084.g43393 ⟨a43392, trivial, trivial, trivial, a43391, trivial⟩

theorem a43394 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1084.g43394 ⟨a43393, a43390, trivial⟩

theorem a43395 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43395 ⟨trivial, a43394, trivial⟩

theorem a43396 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1084.g43396 ⟨trivial, trivial, trivial, trivial⟩

theorem a43397 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1084.g43397 ⟨trivial, a43396, trivial⟩

theorem a43398 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1084.g43398 ⟨trivial, a43397, trivial, trivial, trivial, trivial, trivial⟩

theorem a43399 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1084.g43399 ⟨a43398, a43395, trivial, trivial⟩

theorem a43400 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43400 ⟨trivial, a43399, trivial⟩

theorem a43401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43401 ⟨trivial, trivial, trivial⟩

theorem a43402 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43402 ⟨trivial, a43401, trivial⟩

theorem a43403 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1085.g43403 ⟨trivial, a43402, trivial, trivial⟩

theorem a43404 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43404 ⟨trivial, trivial, trivial⟩

theorem a43405 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1085.g43405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43406 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1085.g43406 ⟨a43405, trivial, a43404, trivial⟩

theorem a43407 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43407 ⟨trivial, a43406, trivial⟩

theorem a43408 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1085.g43408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43409 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1085.g43409 ⟨a43408, a43407, trivial, trivial, trivial⟩

theorem a43410 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43410 ⟨trivial, a43409, trivial⟩

theorem a43411 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1085.g43411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43412 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1085.g43412 ⟨a43411, a43410, trivial, trivial, trivial, a43403, trivial⟩

theorem a43413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1085.g43413 ⟨a43412, a43400, trivial, trivial, a43385, trivial⟩

theorem a43414 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1085.g43414 ⟨a43413, a43376, trivial⟩

theorem a43415 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43415 ⟨trivial, trivial, trivial⟩

theorem a43416 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1085.g43416 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43417 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1085.g43417 ⟨a43416, trivial, trivial, trivial, trivial⟩

theorem a43418 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1085.g43418 ⟨a43417, a43415, trivial⟩

theorem a43419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1085.g43419 ⟨trivial, trivial, trivial, trivial⟩

theorem a43420 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43420 ⟨trivial, trivial, trivial⟩

theorem a43421 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43421 ⟨trivial, a43420, trivial⟩

theorem a43422 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1085.g43422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43423 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1085.g43423 ⟨a43422, a43421, trivial, trivial, a43419, trivial⟩

theorem a43424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1085.g43424 ⟨a43423, a43418, trivial⟩

theorem a43425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1085.g43425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43426 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1085.g43426 ⟨a43425, trivial, trivial⟩

theorem a43427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1085.g43427 ⟨trivial, trivial, trivial, trivial⟩

theorem a43428 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1085.g43428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43429 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1085.g43429 ⟨a43428, trivial, trivial, trivial, a43427, trivial⟩

theorem a43430 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1085.g43430 ⟨a43429, a43426, trivial⟩

theorem a43431 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43431 ⟨trivial, a43430, trivial⟩

theorem a43432 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43432 ⟨trivial, trivial, trivial⟩

theorem a43433 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43433 ⟨trivial, a43432, trivial⟩

theorem a43434 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1085.g43434 ⟨trivial, a43433, trivial⟩

theorem a43435 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1085.g43435 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43436 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1085.g43436 ⟨a43435, a43434, trivial, trivial⟩

theorem a43437 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1085.g43437 ⟨trivial, trivial, trivial⟩

theorem a43438 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1085.g43438 ⟨trivial, a43437, trivial, trivial⟩

theorem a43439 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1085.g43439 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43440 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1086.g43440 ⟨a43439, trivial, trivial, trivial⟩

theorem a43441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43441 ⟨trivial, a43440, trivial⟩

theorem a43442 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1086.g43442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43443 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1086.g43443 ⟨a43442, a43441, a43438, trivial⟩

theorem a43444 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43444 ⟨trivial, a43443, trivial⟩

theorem a43445 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43445 ⟨trivial, a43444, trivial⟩

theorem a43446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1086.g43446 ⟨trivial, trivial, trivial⟩

theorem a43447 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43447 ⟨trivial, a43446, trivial⟩

theorem a43448 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1086.g43448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43449 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1086.g43449 ⟨a43448, a43447, trivial, trivial⟩

theorem a43450 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43450 ⟨trivial, a43449, trivial⟩

theorem a43451 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1086.g43451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1086.g43452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43453 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1086.g43453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43454 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43454 ⟨trivial, a43453, trivial⟩

theorem a43455 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1086.g43455 ⟨trivial, a43454, trivial, a43452, trivial⟩

theorem a43456 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1086.g43456 ⟨a43455, trivial⟩

theorem a43457 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43457 ⟨trivial, a43456, trivial⟩

theorem a43458 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1086.g43458 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43459 : GoodAt (mkPar 12 5) tab12 [5, 5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43459 ⟨trivial, a43458, trivial⟩

theorem a43460 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 78 Block1086.g43460 ⟨trivial, a43459, a43457, trivial, trivial, trivial, a43451, trivial⟩

theorem a43461 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1086.g43461 ⟨a43460, a43450, a43445, trivial, trivial, a43436, trivial⟩

theorem a43462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1086.g43462 ⟨a43461, a43431, trivial, trivial, a43424, trivial⟩

theorem a43463 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1086.g43463 ⟨a43462, trivial, trivial⟩

theorem a43464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1086.g43464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43465 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1086.g43465 ⟨a43464, trivial, trivial⟩

theorem a43466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1086.g43466 ⟨trivial, trivial, trivial, trivial⟩

theorem a43467 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1086.g43467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43468 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1086.g43468 ⟨a43467, trivial, trivial, trivial, a43466, trivial⟩

theorem a43469 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1086.g43469 ⟨a43468, a43465, trivial⟩

theorem a43470 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43470 ⟨trivial, a43469, trivial⟩

theorem a43471 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1086.g43471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43472 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 63 Block1086.g43472 ⟨a43471, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43473 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1086.g43473 ⟨a43472, a43470, trivial, trivial⟩

theorem a43474 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1086.g43474 ⟨trivial, trivial, trivial⟩

theorem a43475 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1086.g43475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43476 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1086.g43476 ⟨a43475, trivial, trivial, trivial, trivial, trivial⟩

theorem a43477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1086.g43477 ⟨a43476, a43474, trivial⟩

theorem a43478 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1086.g43478 ⟨trivial, a43477, trivial⟩

theorem a43479 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1086.g43479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43480 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1087.g43480 ⟨a43479, a43478, trivial, trivial⟩

theorem a43481 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43481 ⟨trivial, a43480, trivial⟩

theorem a43482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43482 ⟨trivial, trivial, trivial, trivial⟩

theorem a43483 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43483 ⟨trivial, a43482, trivial⟩

theorem a43484 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1087.g43484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43485 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1087.g43485 ⟨a43484, a43483, trivial, trivial, trivial⟩

theorem a43486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43486 ⟨trivial, trivial, trivial, trivial⟩

theorem a43487 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43487 ⟨trivial, a43486, trivial⟩

theorem a43488 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1087.g43488 ⟨trivial, a43487, trivial, trivial⟩

theorem a43489 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43489 ⟨trivial, a43488, trivial⟩

theorem a43490 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43490 ⟨trivial, a43489, trivial⟩

theorem a43491 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43491 ⟨trivial, trivial, trivial, trivial⟩

theorem a43492 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43492 ⟨trivial, a43491, trivial⟩

theorem a43493 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1087.g43493 ⟨trivial, a43492, trivial, trivial, trivial⟩

theorem a43494 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43494 ⟨trivial, a43493, trivial⟩

theorem a43495 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1087.g43495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43496 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1087.g43496 ⟨a43495, a43494, a43490, trivial, trivial, trivial, a43485, trivial⟩

theorem a43497 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1087.g43497 ⟨a43496, a43481, trivial, trivial, a43473, trivial⟩

theorem a43498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1087.g43498 ⟨a43497, a43463, trivial⟩

theorem a43499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1087.g43499 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43500 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1087.g43500 ⟨a43499, trivial, trivial⟩

theorem a43501 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43501 ⟨trivial, a43500, trivial⟩

theorem a43502 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43502 ⟨trivial, a43501, trivial⟩

theorem a43503 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1087.g43503 ⟨a43502, a43498, trivial⟩

theorem a43504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43504 ⟨trivial, trivial, trivial, trivial⟩

theorem a43505 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43505 ⟨trivial, a43504, trivial⟩

theorem a43506 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43506 ⟨trivial, a43505, trivial⟩

theorem a43507 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1087.g43507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43508 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1087.g43508 ⟨a43507, a43506, trivial⟩

theorem a43509 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1087.g43509 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43510 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1087.g43510 ⟨trivial, trivial, trivial⟩

theorem a43511 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43511 ⟨trivial, a43510, trivial⟩

theorem a43512 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1087.g43512 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a43513 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1087.g43513 ⟨a43512, a43511, trivial⟩

theorem a43514 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43514 ⟨trivial, a43513, trivial⟩

theorem a43515 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43515 ⟨trivial, trivial, trivial, trivial⟩

theorem a43516 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1087.g43516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a43517 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1087.g43517 ⟨trivial, trivial, trivial, trivial⟩

theorem a43518 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1087.g43518 ⟨trivial, a43517, trivial⟩

theorem a43519 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 2, 0, 5, 4, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 182 Block1087.g43519 ⟨trivial, a43518, trivial, trivial, a43516, trivial, trivial, a43515, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
