module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0684
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0685
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0686
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0687
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0170

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a27360 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0684.g27360 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27361 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27361 ⟨trivial, a27360, trivial⟩

theorem a27362 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0684.g27362 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27363 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0684.g27363 ⟨a27362, a27361, a27359, trivial⟩

theorem a27364 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27364 ⟨trivial, a27363, trivial⟩

theorem a27365 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0684.g27365 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27366 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0684.g27366 ⟨trivial, trivial, a27365, trivial⟩

theorem a27367 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0684.g27367 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27368 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27368 ⟨trivial, a27367, trivial⟩

theorem a27369 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0684.g27369 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27370 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0684.g27370 ⟨a27369, a27368, trivial, trivial, trivial, trivial, a27366, trivial⟩

theorem a27371 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0684.g27371 ⟨a27370, a27364, trivial, trivial, trivial⟩

theorem a27372 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0684.g27372 ⟨a27371, a27358, trivial⟩

theorem a27373 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0684.g27373 ⟨trivial, trivial, trivial, trivial⟩

theorem a27374 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27374 ⟨trivial, a27373, trivial⟩

theorem a27375 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0684.g27375 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27376 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0684.g27376 ⟨a27375, a27374, trivial, trivial, trivial, trivial⟩

theorem a27377 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0684.g27377 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27378 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0684.g27378 ⟨a27377, a27376, trivial⟩

theorem a27379 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0684.g27379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27380 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27380 ⟨trivial, a27379, trivial⟩

theorem a27381 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0684.g27381 ⟨trivial, trivial, trivial, trivial⟩

theorem a27382 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27382 ⟨trivial, a27381, trivial⟩

theorem a27383 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0684.g27383 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27384 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0684.g27384 ⟨a27383, a27382, trivial, trivial, trivial, a27380, trivial⟩

theorem a27385 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0684.g27385 ⟨a27384, a27378, trivial⟩

theorem a27386 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0684.g27386 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27387 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0684.g27387 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27388 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27388 ⟨trivial, a27387, trivial⟩

theorem a27389 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0684.g27389 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27390 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0684.g27390 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27391 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0684.g27391 ⟨a27390, a27389, trivial⟩

theorem a27392 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27392 ⟨trivial, a27391, trivial⟩

theorem a27393 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0684.g27393 ⟨trivial, trivial, trivial, trivial⟩

theorem a27394 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27394 ⟨trivial, a27393, trivial⟩

theorem a27395 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 47 Block0684.g27395 ⟨trivial, a27394, trivial, trivial, trivial, trivial, trivial⟩

theorem a27396 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0684.g27396 ⟨a27395, a27392, a27388, trivial⟩

theorem a27397 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27397 ⟨trivial, a27396, trivial⟩

theorem a27398 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0684.g27398 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27399 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0684.g27399 ⟨trivial, a27398, trivial⟩

theorem a27400 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27400 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27401 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27401 ⟨trivial, a27400, trivial⟩

theorem a27402 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27402 ⟨trivial, a27401, trivial⟩

theorem a27403 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0685.g27403 ⟨trivial, a27402, a27399, trivial⟩

theorem a27404 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0685.g27404 ⟨trivial, trivial, trivial, trivial⟩

theorem a27405 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27405 ⟨trivial, a27404, trivial⟩

theorem a27406 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0685.g27406 ⟨trivial, a27405, trivial, trivial, trivial⟩

theorem a27407 : GoodAt (mkPar 11 4) tab11 [6, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27407 ⟨trivial, a27406, trivial⟩

theorem a27408 : GoodAt (mkPar 11 4) tab11 [7, 4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0685.g27408 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27409 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 62 Block0685.g27409 ⟨a27408, a27407, trivial, trivial, trivial, trivial, trivial, a27403, trivial⟩

theorem a27410 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 2 Block0685.g27410 ⟨a27409, a27397, a27386, trivial, a27385, trivial⟩

theorem a27411 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27411 ⟨a27410, a27372, trivial⟩

theorem a27412 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0685.g27412 ⟨trivial, trivial, trivial⟩

theorem a27413 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0685.g27413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27414 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27414 ⟨a27413, a27412, trivial⟩

theorem a27415 : GoodAt (mkPar 11 4) tab11 [1, 3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27415 ⟨trivial, a27414, trivial⟩

theorem a27416 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27416 ⟨a27415, a27411, trivial⟩

theorem a27417 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0685.g27417 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27418 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27418 ⟨trivial, a27417, trivial⟩

theorem a27419 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27420 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 62 Block0685.g27420 ⟨trivial, trivial, trivial, trivial, trivial, a27419, trivial⟩

theorem a27421 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0685.g27421 ⟨a27420, a27418, trivial, trivial, trivial, trivial⟩

theorem a27422 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27423 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27423 ⟨a27422, a27421, trivial⟩

theorem a27424 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0685.g27424 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27425 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27425 ⟨a27424, a27423, trivial⟩

theorem a27426 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0685.g27426 ⟨trivial, trivial, trivial, trivial⟩

theorem a27427 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27427 ⟨trivial, a27426, trivial⟩

theorem a27428 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27428 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27429 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0685.g27429 ⟨a27428, a27427, trivial, trivial, trivial, trivial⟩

theorem a27430 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27431 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0685.g27431 ⟨a27430, a27429, trivial⟩

theorem a27432 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27432 ⟨trivial, a27431, trivial⟩

theorem a27433 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27433 ⟨trivial, a27432, trivial⟩

theorem a27434 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0685.g27434 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27435 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27435 ⟨trivial, a27434, trivial⟩

theorem a27436 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27436 ⟨trivial, a27435, trivial⟩

theorem a27437 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0685.g27437 ⟨trivial, trivial, trivial⟩

theorem a27438 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0685.g27438 ⟨trivial, trivial, a27437, trivial⟩

theorem a27439 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0685.g27439 ⟨trivial, a27438, trivial⟩

theorem a27440 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0686.g27440 ⟨trivial, a27439, trivial, trivial, trivial, a27436, trivial⟩

theorem a27441 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0686.g27441 ⟨a27440, a27433, a27425, trivial⟩

theorem a27442 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0686.g27442 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27443 : GoodAt (mkPar 11 4) tab11 [0, 2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0686.g27443 ⟨trivial, trivial, a27442, trivial⟩

theorem a27444 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0686.g27444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27445 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0686.g27445 ⟨a27444, trivial, trivial, trivial, trivial⟩

theorem a27446 : GoodAt (mkPar 11 4) tab11 [1, 2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27446 ⟨trivial, a27445, trivial⟩

theorem a27447 : GoodAt (mkPar 11 4) tab11 [2, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 4 Block0686.g27447 ⟨trivial, a27446, a27443, trivial⟩

theorem a27448 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0686.g27448 ⟨trivial, trivial, trivial, trivial⟩

theorem a27449 : GoodAt (mkPar 11 4) tab11 [3, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0686.g27449 ⟨trivial, trivial, a27448, trivial⟩

theorem a27450 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0686.g27450 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27451 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 15 Block0686.g27451 ⟨a27450, trivial, trivial, trivial, trivial, trivial⟩

theorem a27452 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0686.g27452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27453 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0686.g27453 ⟨a27452, trivial, a27451, trivial⟩

theorem a27454 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0686.g27454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27455 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27455 ⟨trivial, a27454, trivial⟩

theorem a27456 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0686.g27456 ⟨trivial, a27455, trivial, trivial, trivial, trivial⟩

theorem a27457 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0686.g27457 ⟨a27456, a27453, trivial⟩

theorem a27458 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0686.g27458 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27459 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0686.g27459 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27460 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 2 Block0686.g27460 ⟨a27459, trivial, a27458, trivial⟩

theorem a27461 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0686.g27461 ⟨trivial, trivial, trivial, trivial⟩

theorem a27462 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0686.g27462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27463 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27463 ⟨trivial, a27462, trivial⟩

theorem a27464 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0686.g27464 ⟨trivial, a27463, trivial, trivial, trivial, a27461, trivial⟩

theorem a27465 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0686.g27465 ⟨a27464, a27460, trivial⟩

theorem a27466 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27466 ⟨trivial, a27465, trivial⟩

theorem a27467 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0686.g27467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27468 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0686.g27468 ⟨trivial, trivial, a27467, trivial⟩

theorem a27469 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27469 ⟨trivial, a27468, trivial⟩

theorem a27470 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0686.g27470 ⟨trivial, trivial, trivial, trivial⟩

theorem a27471 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27471 ⟨trivial, a27470, trivial⟩

theorem a27472 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 5 Block0686.g27472 ⟨trivial, a27471, trivial, trivial⟩

theorem a27473 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27473 ⟨trivial, a27472, trivial⟩

theorem a27474 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0686.g27474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27475 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0686.g27475 ⟨a27474, a27473, trivial, trivial, trivial, a27469, trivial⟩

theorem a27476 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 0 Block0686.g27476 ⟨a27475, a27466, a27457, trivial⟩

theorem a27477 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0686.g27477 ⟨trivial, trivial, trivial, trivial⟩

theorem a27478 : GoodAt (mkPar 11 4) tab11 [1, 4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0686.g27478 ⟨trivial, a27477, trivial⟩

theorem a27479 : GoodAt (mkPar 11 4) tab11 [4, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0686.g27479 ⟨a27478, a27476, trivial⟩

theorem a27480 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0687.g27480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27481 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0687.g27481 ⟨trivial, trivial, a27480, trivial⟩

theorem a27482 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27482 ⟨trivial, a27481, trivial⟩

theorem a27483 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0687.g27483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27484 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0687.g27484 ⟨trivial, trivial, a27483, trivial⟩

theorem a27485 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27485 ⟨trivial, a27484, trivial⟩

theorem a27486 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27486 ⟨trivial, a27485, trivial⟩

theorem a27487 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 10 Block0687.g27487 ⟨trivial, a27486, trivial, a27482, trivial⟩

theorem a27488 : GoodAt (mkPar 11 4) tab11 [2, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0687.g27488 ⟨trivial, trivial, trivial, trivial⟩

theorem a27489 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0687.g27489 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27490 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0687.g27490 ⟨trivial, trivial, a27489, trivial⟩

theorem a27491 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0687.g27491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27492 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0687.g27492 ⟨trivial, trivial, a27491, trivial⟩

theorem a27493 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27493 ⟨trivial, a27492, trivial⟩

theorem a27494 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0687.g27494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27495 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0687.g27495 ⟨a27494, a27493, trivial, a27490, trivial⟩

theorem a27496 : GoodAt (mkPar 11 4) tab11 [4, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27496 ⟨trivial, a27495, trivial⟩

theorem a27497 : GoodAt (mkPar 11 4) tab11 [5, 5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0687.g27497 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27498 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 10 Block0687.g27498 ⟨a27497, a27496, trivial, a27488, trivial, a27487, trivial⟩

theorem a27499 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 2 Block0687.g27499 ⟨a27498, a27479, a27449, a27447, trivial, a27441, trivial⟩

theorem a27500 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 1 Block0687.g27500 ⟨a27499, a27416, a27344, a27338, trivial, trivial⟩

theorem a27501 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0687.g27501 ⟨a27500, trivial, trivial⟩

theorem a27502 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0687.g27502 ⟨trivial, trivial, trivial, trivial⟩

theorem a27503 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0687.g27503 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27504 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0687.g27504 ⟨a27503, trivial, trivial, a27502, trivial⟩

theorem a27505 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0687.g27505 ⟨a27504, trivial, trivial⟩

theorem a27506 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0687.g27506 ⟨a27505, trivial⟩

theorem a27507 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0687.g27507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27508 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0687.g27508 ⟨a27507, trivial, trivial, trivial⟩

theorem a27509 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0687.g27509 ⟨a27508, a27506, trivial⟩

theorem a27510 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0687.g27510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27511 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0687.g27511 ⟨a27510, trivial, trivial, trivial⟩

theorem a27512 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0687.g27512 ⟨a27511, trivial⟩

theorem a27513 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0687.g27513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a27514 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0687.g27514 ⟨a27513, a27512, trivial⟩

theorem a27515 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0687.g27515 ⟨trivial, trivial, trivial, trivial⟩

theorem a27516 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27516 ⟨trivial, a27515, trivial⟩

theorem a27517 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0687.g27517 ⟨trivial, trivial, trivial, trivial⟩

theorem a27518 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0687.g27518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a27519 : GoodAt (mkPar 11 4) tab11 [5, 4, 1, 0, 1, 0, 1, 0, 3, 2, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0687.g27519 ⟨trivial, a27518, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
