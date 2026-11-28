module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0684
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0685
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0686
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0687
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0170

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a27360 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0684.g27360 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27361 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27362 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0684.g27362 ⟨a27361, trivial, a27360, trivial⟩

theorem a27363 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27363 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27364 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0684.g27364 ⟨a27363, trivial, trivial, trivial, trivial⟩

theorem a27365 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27366 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0684.g27366 ⟨a27365, trivial, trivial, a27364, trivial⟩

theorem a27367 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0684.g27367 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27368 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0684.g27368 ⟨a27367, a27366, trivial⟩

theorem a27369 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0684.g27369 ⟨trivial, trivial, trivial, trivial⟩

theorem a27370 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0684.g27370 ⟨trivial, trivial, trivial, trivial, a27369, trivial⟩

theorem a27371 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0684.g27371 ⟨a27370, a27368, trivial⟩

theorem a27372 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27372 ⟨trivial, a27371, trivial⟩

theorem a27373 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27373 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27374 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0684.g27374 ⟨trivial, trivial, trivial, trivial, a27373, trivial⟩

theorem a27375 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27375 ⟨trivial, a27374, trivial⟩

theorem a27376 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27376 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27377 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0684.g27377 ⟨a27376, trivial, a27375, trivial⟩

theorem a27378 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0684.g27378 ⟨trivial, trivial, trivial, trivial⟩

theorem a27379 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0684.g27379 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27380 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0684.g27380 ⟨trivial, trivial, a27379, trivial⟩

theorem a27381 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0684.g27381 ⟨trivial, trivial, a27380, trivial⟩

theorem a27382 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27382 ⟨trivial, a27381, trivial⟩

theorem a27383 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0684.g27383 ⟨trivial, trivial, trivial, trivial⟩

theorem a27384 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0684.g27384 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27383, trivial⟩

theorem a27385 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 54 Block0684.g27385 ⟨a27384, a27382, trivial, trivial, a27378, trivial, trivial, a27377, trivial⟩

theorem a27386 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0684.g27386 ⟨a27385, a27372, a27362, trivial, trivial⟩

theorem a27387 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0684.g27387 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27388 : GoodAt (mkPar 12 5) tab12 [1, 6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27388 ⟨trivial, a27387, trivial⟩

theorem a27389 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0684.g27389 ⟨a27388, a27386, trivial⟩

theorem a27390 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0684.g27390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27391 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0684.g27391 ⟨trivial, trivial, a27390, trivial⟩

theorem a27392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0684.g27392 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27393 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0684.g27393 ⟨trivial, trivial, trivial, a27392, trivial⟩

theorem a27394 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27394 ⟨trivial, a27393, trivial⟩

theorem a27395 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0684.g27395 ⟨trivial, trivial, a27394, trivial⟩

theorem a27396 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0684.g27396 ⟨trivial, a27395, trivial⟩

theorem a27397 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0684.g27397 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27398 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0684.g27398 ⟨a27397, a27396, trivial, a27391, trivial, trivial⟩

theorem a27399 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0684.g27399 ⟨trivial, trivial, trivial, trivial⟩

theorem a27400 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0685.g27400 ⟨trivial, trivial, a27399, trivial⟩

theorem a27401 : GoodAt (mkPar 12 5) tab12 [6, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0685.g27401 ⟨trivial, trivial, trivial, trivial⟩

theorem a27402 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0685.g27402 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0685.g27403 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27404 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27404 ⟨trivial, a27403, trivial⟩

theorem a27405 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0685.g27405 ⟨trivial, trivial, a27404, trivial⟩

theorem a27406 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27406 ⟨trivial, a27405, trivial⟩

theorem a27407 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0685.g27407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27408 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0685.g27408 ⟨a27407, a27406, trivial, a27402, trivial, trivial⟩

theorem a27409 : GoodAt (mkPar 12 5) tab12 [7, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27409 ⟨trivial, a27408, trivial⟩

theorem a27410 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0685.g27410 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27411 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0685.g27411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27410, trivial⟩

theorem a27412 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0685.g27412 ⟨a27411, a27409, a27401, a27400, trivial, trivial, trivial, trivial, a27398, trivial⟩

theorem a27413 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 6 Block0685.g27413 ⟨a27412, a27389, a27359, a27356, a27344, trivial, trivial, a27340, trivial⟩

theorem a27414 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0685.g27414 ⟨a27413, a27306, a27220, trivial, trivial⟩

theorem a27415 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0685.g27415 ⟨trivial, trivial, trivial, trivial⟩

theorem a27416 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0685.g27416 ⟨trivial, trivial, trivial, trivial⟩

theorem a27417 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0685.g27417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a27416, trivial⟩

theorem a27418 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0685.g27418 ⟨a27417, trivial, trivial, trivial⟩

theorem a27419 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27419 ⟨trivial, a27418, trivial⟩

theorem a27420 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0685.g27420 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27421 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0685.g27421 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27422 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27422 ⟨trivial, a27421, trivial⟩

theorem a27423 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0685.g27423 ⟨trivial, a27422, trivial, trivial, trivial, trivial, trivial, a27420, trivial⟩

theorem a27424 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0685.g27424 ⟨a27423, a27419, a27415, trivial, trivial⟩

theorem a27425 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27425 ⟨trivial, a27424, trivial⟩

theorem a27426 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0685.g27426 ⟨a27425, a27414, trivial⟩

theorem a27427 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0685.g27427 ⟨trivial, trivial, trivial, trivial⟩

theorem a27428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0685.g27428 ⟨trivial, trivial, trivial, trivial, a27427, trivial⟩

theorem a27429 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0685.g27429 ⟨trivial, trivial, trivial, trivial⟩

theorem a27430 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27430 ⟨trivial, a27429, trivial⟩

theorem a27431 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0685.g27431 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27432 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0685.g27432 ⟨a27431, a27430, trivial, a27428, trivial⟩

theorem a27433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0685.g27433 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27434 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27434 ⟨trivial, a27433, trivial⟩

theorem a27435 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27435 ⟨trivial, a27434, trivial⟩

theorem a27436 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0685.g27436 ⟨trivial, a27435, trivial⟩

theorem a27437 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0685.g27437 ⟨trivial, trivial, trivial, trivial, a27436, trivial⟩

theorem a27438 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0685.g27438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27439 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0685.g27439 ⟨a27438, a27437, trivial⟩

theorem a27440 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0686.g27440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27441 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0686.g27441 ⟨trivial, trivial, trivial, a27440, trivial⟩

theorem a27442 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27442 ⟨trivial, a27441, trivial⟩

theorem a27443 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0686.g27443 ⟨trivial, trivial, a27442, trivial⟩

theorem a27444 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0686.g27444 ⟨trivial, trivial, trivial⟩

theorem a27445 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0686.g27445 ⟨trivial, trivial, trivial⟩

theorem a27446 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27446 ⟨trivial, a27445, trivial⟩

theorem a27447 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0686.g27447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27448 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 22 Block0686.g27448 ⟨a27447, a27446, trivial, a27444, trivial, trivial, a27443, trivial⟩

theorem a27449 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0686.g27449 ⟨a27448, a27439, trivial, trivial⟩

theorem a27450 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27450 ⟨trivial, a27449, trivial⟩

theorem a27451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0686.g27451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27452 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27452 ⟨trivial, a27451, trivial⟩

theorem a27453 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0686.g27453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27454 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0686.g27454 ⟨a27453, trivial, a27452, trivial, trivial⟩

theorem a27455 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0686.g27455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27456 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0686.g27456 ⟨trivial, trivial, trivial, a27455, trivial⟩

theorem a27457 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0686.g27457 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0686.g27458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27459 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0686.g27459 ⟨trivial, trivial, a27458, trivial⟩

theorem a27460 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0686.g27460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27461 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27461 ⟨trivial, a27460, trivial⟩

theorem a27462 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27462 ⟨trivial, a27461, trivial⟩

theorem a27463 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27463 ⟨trivial, a27462, trivial⟩

theorem a27464 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0686.g27464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27465 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0686.g27465 ⟨a27464, a27463, a27459, trivial, trivial⟩

theorem a27466 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0686.g27466 ⟨trivial, a27465, trivial⟩

theorem a27467 : GoodAt (mkPar 12 5) tab12 [0, 8, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0686.g27467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27468 : GoodAt (mkPar 12 5) tab12 [8, 3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 10 1022 Block0686.g27468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a27467, trivial⟩

theorem a27469 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 78 Block0686.g27469 ⟨a27468, a27466, trivial, a27457, a27456, trivial, trivial, trivial, a27454, trivial⟩

theorem a27470 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0686.g27470 ⟨a27469, a27450, a27432, trivial, trivial⟩

theorem a27471 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0686.g27471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27472 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0686.g27472 ⟨a27471, trivial⟩

theorem a27473 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0686.g27473 ⟨a27472, trivial⟩

theorem a27474 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0686.g27474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27475 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0686.g27475 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27476 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0686.g27476 ⟨a27475, trivial⟩

theorem a27477 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0686.g27477 ⟨trivial, a27476, a27474, trivial⟩

theorem a27478 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0686.g27478 ⟨a27477, a27473, trivial⟩

theorem a27479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0686.g27479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27480 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0687.g27480 ⟨trivial, trivial, trivial, a27479, trivial⟩

theorem a27481 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0687.g27481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27482 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0687.g27482 ⟨a27481, trivial, trivial, trivial⟩

theorem a27483 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0687.g27483 ⟨trivial, trivial, a27482, trivial⟩

theorem a27484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0687.g27484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27485 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0687.g27485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27486 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0687.g27486 ⟨a27485, trivial, a27484, trivial⟩

theorem a27487 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0687.g27487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0687.g27488 ⟨trivial, trivial, trivial, trivial, a27487, trivial⟩

theorem a27489 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27489 ⟨trivial, a27488, trivial⟩

theorem a27490 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0687.g27490 ⟨trivial, trivial, a27489, trivial⟩

theorem a27491 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0687.g27491 ⟨trivial, trivial, trivial, trivial⟩

theorem a27492 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0687.g27492 ⟨trivial, trivial, trivial, trivial⟩

theorem a27493 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0687.g27493 ⟨trivial, trivial, trivial, trivial⟩

theorem a27494 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27494 ⟨trivial, a27493, trivial⟩

theorem a27495 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0687.g27495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27496 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 22 Block0687.g27496 ⟨a27495, a27494, a27492, trivial, a27491, trivial, trivial, a27490, trivial⟩

theorem a27497 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0687.g27497 ⟨a27496, trivial, a27486, trivial, trivial⟩

theorem a27498 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27498 ⟨trivial, a27497, trivial⟩

theorem a27499 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0687.g27499 ⟨trivial, trivial, trivial, trivial⟩

theorem a27500 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0687.g27500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27501 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 13 Block0687.g27501 ⟨a27500, trivial, trivial, a27499, trivial, trivial⟩

theorem a27502 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0687.g27502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27503 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0687.g27503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27504 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0687.g27504 ⟨trivial, trivial, a27503, trivial⟩

theorem a27505 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0687.g27505 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27506 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0687.g27506 ⟨trivial, trivial, trivial⟩

theorem a27507 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0687.g27507 ⟨trivial, trivial, a27506, trivial⟩

theorem a27508 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27508 ⟨trivial, a27507, trivial⟩

theorem a27509 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0687.g27509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27510 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 5 Block0687.g27510 ⟨a27509, a27508, trivial, a27505, trivial, trivial⟩

theorem a27511 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27511 ⟨trivial, a27510, trivial⟩

theorem a27512 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0687.g27512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27513 : GoodAt (mkPar 12 5) tab12 [4, 0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 46 Block0687.g27513 ⟨a27512, a27511, a27504, trivial, a27502, trivial, trivial, trivial, a27501, trivial⟩

theorem a27514 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0687.g27514 ⟨a27513, a27498, a27483, a27480, trivial, trivial⟩

theorem a27515 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0687.g27515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27516 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0687.g27516 ⟨trivial, a27515, trivial⟩

theorem a27517 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0687.g27517 ⟨a27516, a27514, trivial⟩

theorem a27518 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0687.g27518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27519 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 5, 2, 0, 0, 0, 3, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0687.g27519 ⟨trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
