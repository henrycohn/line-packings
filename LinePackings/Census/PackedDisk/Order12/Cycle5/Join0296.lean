module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1184
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1185
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1186
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1187
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0295

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a47360 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47360 ⟨trivial, a47359, trivial⟩

theorem a47361 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1184.g47361 ⟨trivial, a47360, trivial, trivial, trivial, trivial, trivial⟩

theorem a47362 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1184.g47362 ⟨a47361, trivial, trivial, trivial⟩

theorem a47363 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1184.g47363 ⟨a47362, trivial, trivial⟩

theorem a47364 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1184.g47364 ⟨trivial, trivial, trivial, trivial⟩

theorem a47365 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47365 ⟨trivial, a47364, trivial⟩

theorem a47366 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47366 ⟨trivial, a47365, trivial⟩

theorem a47367 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 111 Block1184.g47367 ⟨trivial, trivial, a47366, trivial, trivial, trivial, trivial, trivial⟩

theorem a47368 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1184.g47368 ⟨a47367, trivial, trivial, trivial, trivial⟩

theorem a47369 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1184.g47369 ⟨a47368, a47363, trivial⟩

theorem a47370 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1184.g47370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47371 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 15 Block1184.g47371 ⟨a47370, trivial, trivial, trivial, trivial, trivial⟩

theorem a47372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1184.g47372 ⟨a47371, a47369, trivial⟩

theorem a47373 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47373 ⟨trivial, a47372, trivial⟩

theorem a47374 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1184.g47374 ⟨trivial, trivial, trivial⟩

theorem a47375 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1184.g47375 ⟨trivial, trivial, a47374, trivial⟩

theorem a47376 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1184.g47376 ⟨trivial, trivial, trivial⟩

theorem a47377 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47377 ⟨trivial, a47376, trivial⟩

theorem a47378 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1184.g47378 ⟨trivial, a47377, trivial, trivial⟩

theorem a47379 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1184.g47379 ⟨trivial, trivial, trivial⟩

theorem a47380 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1184.g47380 ⟨trivial, trivial, a47379, trivial⟩

theorem a47381 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47381 ⟨trivial, a47380, trivial⟩

theorem a47382 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1184.g47382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47383 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1184.g47383 ⟨trivial, trivial, trivial, trivial⟩

theorem a47384 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1184.g47384 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47385 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47385 ⟨trivial, a47384, trivial⟩

theorem a47386 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1184.g47386 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47387 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 30 Block1184.g47387 ⟨a47386, a47385, a47383, trivial, trivial, trivial, trivial, a47382, trivial⟩

theorem a47388 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block1184.g47388 ⟨a47387, a47381, a47378, trivial, trivial, a47375, trivial⟩

theorem a47389 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1184.g47389 ⟨a47388, a47373, a47357, trivial⟩

theorem a47390 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1184.g47390 ⟨trivial, trivial, trivial, trivial⟩

theorem a47391 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47391 ⟨trivial, a47390, trivial⟩

theorem a47392 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1184.g47392 ⟨a47391, a47389, trivial⟩

theorem a47393 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1184.g47393 ⟨trivial, trivial, trivial⟩

theorem a47394 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1184.g47394 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47395 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1184.g47395 ⟨trivial, trivial, trivial⟩

theorem a47396 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1184.g47396 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47397 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1184.g47397 ⟨a47396, a47395, trivial⟩

theorem a47398 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1184.g47398 ⟨trivial, a47397, trivial⟩

theorem a47399 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1184.g47399 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47400 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1185.g47400 ⟨a47399, a47398, a47394, a47393, trivial⟩

theorem a47401 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1185.g47401 ⟨trivial, trivial, trivial, trivial⟩

theorem a47402 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1185.g47402 ⟨trivial, trivial, a47401, trivial⟩

theorem a47403 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1185.g47403 ⟨trivial, trivial, trivial⟩

theorem a47404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1185.g47404 ⟨trivial, trivial, trivial⟩

theorem a47405 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47405 ⟨trivial, a47404, trivial⟩

theorem a47406 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47406 ⟨trivial, a47405, trivial⟩

theorem a47407 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1185.g47407 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47408 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1185.g47408 ⟨a47407, a47406, a47403, trivial⟩

theorem a47409 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1185.g47409 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47410 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1185.g47410 ⟨a47409, trivial, trivial⟩

theorem a47411 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1185.g47411 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47412 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1185.g47412 ⟨a47411, trivial, a47410, trivial⟩

theorem a47413 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47413 ⟨trivial, a47412, trivial⟩

theorem a47414 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1185.g47414 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a47415 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47415 ⟨trivial, a47414, trivial⟩

theorem a47416 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1185.g47416 ⟨trivial, a47415, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47417 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1185.g47417 ⟨a47416, a47413, trivial, a47408, trivial⟩

theorem a47418 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47418 ⟨trivial, a47417, trivial⟩

theorem a47419 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1185.g47419 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47420 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1185.g47420 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47421 : GoodAt (mkPar 12 5) tab12 [8, 6, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47421 ⟨trivial, a47420, trivial⟩

theorem a47422 : GoodAt (mkPar 12 5) tab12 [9, 6, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1185.g47422 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47423 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 10 254 Block1185.g47423 ⟨a47422, a47421, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a47419, trivial⟩

theorem a47424 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block1185.g47424 ⟨a47423, a47418, a47402, trivial, trivial, trivial, a47400, trivial⟩

theorem a47425 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1185.g47425 ⟨a47424, a47392, a47340, a47336, trivial⟩

theorem a47426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1185.g47426 ⟨trivial, trivial, trivial, trivial⟩

theorem a47427 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1185.g47427 ⟨trivial, trivial, trivial, trivial⟩

theorem a47428 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47428 ⟨trivial, a47427, trivial⟩

theorem a47429 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1185.g47429 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47430 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1185.g47430 ⟨a47429, a47428, trivial, a47426, trivial⟩

theorem a47431 : GoodAt (mkPar 12 5) tab12 [1, 7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1185.g47431 ⟨trivial, a47430, trivial⟩

theorem a47432 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1185.g47432 ⟨a47431, a47425, trivial⟩

theorem a47433 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1185.g47433 ⟨trivial, trivial, trivial⟩

theorem a47434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1185.g47434 ⟨trivial, trivial, trivial⟩

theorem a47435 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1185.g47435 ⟨trivial, trivial, a47434, trivial⟩

theorem a47436 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1185.g47436 ⟨trivial, trivial, trivial, trivial⟩

theorem a47437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1185.g47437 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47438 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1185.g47438 ⟨trivial, trivial, a47437, trivial⟩

theorem a47439 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1185.g47439 ⟨a47438, trivial⟩

theorem a47440 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47440 ⟨trivial, a47439, trivial⟩

theorem a47441 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 19 Block1186.g47441 ⟨trivial, a47440, a47436, trivial, trivial, trivial⟩

theorem a47442 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1186.g47442 ⟨a47441, trivial, trivial⟩

theorem a47443 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47443 ⟨trivial, a47442, trivial⟩

theorem a47444 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47444 ⟨trivial, a47443, trivial⟩

theorem a47445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1186.g47445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47446 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1186.g47446 ⟨a47445, a47444, trivial⟩

theorem a47447 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47447 ⟨trivial, a47446, trivial⟩

theorem a47448 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1186.g47448 ⟨trivial, trivial, trivial, trivial⟩

theorem a47449 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47449 ⟨trivial, a47448, trivial⟩

theorem a47450 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1186.g47450 ⟨trivial, a47449, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47451 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1186.g47451 ⟨a47450, a47447, a47435, a47433, trivial⟩

theorem a47452 : GoodAt (mkPar 12 5) tab12 [2, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1186.g47452 ⟨trivial, trivial, trivial, trivial⟩

theorem a47453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1186.g47453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47454 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1186.g47454 ⟨a47453, trivial, trivial⟩

theorem a47455 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1186.g47455 ⟨trivial, trivial, trivial⟩

theorem a47456 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47456 ⟨trivial, a47455, trivial⟩

theorem a47457 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47457 ⟨trivial, a47456, trivial⟩

theorem a47458 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1186.g47458 ⟨trivial, a47457, trivial, trivial⟩

theorem a47459 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1186.g47459 ⟨trivial, trivial, trivial⟩

theorem a47460 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47460 ⟨trivial, a47459, trivial⟩

theorem a47461 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47461 ⟨trivial, a47460, trivial⟩

theorem a47462 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1186.g47462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47463 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1186.g47463 ⟨a47462, a47461, a47458, a47454, trivial⟩

theorem a47464 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47464 ⟨trivial, a47463, trivial⟩

theorem a47465 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1186.g47465 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47466 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1186.g47466 ⟨trivial, trivial, trivial, trivial⟩

theorem a47467 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block1186.g47467 ⟨trivial, trivial, trivial, trivial, a47466, trivial⟩

theorem a47468 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47468 ⟨trivial, a47467, trivial⟩

theorem a47469 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 9 382 Block1186.g47469 ⟨trivial, a47468, trivial, trivial, trivial, trivial, trivial, trivial, a47465, trivial⟩

theorem a47470 : GoodAt (mkPar 12 5) tab12 [0, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 2 Block1186.g47470 ⟨a47469, a47464, a47452, trivial, a47451, trivial⟩

theorem a47471 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1186.g47471 ⟨trivial, trivial, trivial, trivial⟩

theorem a47472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47472 ⟨trivial, a47471, trivial⟩

theorem a47473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1186.g47473 ⟨trivial, a47472, trivial, trivial⟩

theorem a47474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1186.g47474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47475 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1186.g47475 ⟨a47474, a47473, trivial⟩

theorem a47476 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1186.g47476 ⟨a47475, trivial⟩

theorem a47477 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1186.g47477 ⟨trivial, trivial, trivial, trivial⟩

theorem a47478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1186.g47478 ⟨trivial, a47477, trivial⟩

theorem a47479 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1186.g47479 ⟨trivial, a47478, trivial, trivial⟩

theorem a47480 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1187.g47480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1187.g47481 ⟨a47480, a47479, trivial⟩

theorem a47482 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1187.g47482 ⟨a47481, trivial⟩

theorem a47483 : GoodAt (mkPar 12 5) tab12 [0, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1187.g47483 ⟨trivial, a47482, a47476, trivial⟩

theorem a47484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1187.g47484 ⟨trivial, trivial, trivial, trivial⟩

theorem a47485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47485 ⟨trivial, a47484, trivial⟩

theorem a47486 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1187.g47486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47487 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1187.g47487 ⟨a47486, a47485, trivial, trivial⟩

theorem a47488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1187.g47488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47489 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1187.g47489 ⟨a47488, a47487, trivial⟩

theorem a47490 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1187.g47490 ⟨a47489, trivial⟩

theorem a47491 : GoodAt (mkPar 12 5) tab12 [1, 4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1187.g47491 ⟨trivial, a47490, trivial, trivial⟩

theorem a47492 : GoodAt (mkPar 12 5) tab12 [4, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1187.g47492 ⟨trivial, a47491, a47483, trivial⟩

theorem a47493 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1187.g47493 ⟨trivial, trivial, trivial, trivial⟩

theorem a47494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1187.g47494 ⟨trivial, trivial, trivial, trivial⟩

theorem a47495 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1187.g47495 ⟨a47494, trivial⟩

theorem a47496 : GoodAt (mkPar 12 5) tab12 [0, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1187.g47496 ⟨trivial, a47495, trivial, a47493, trivial⟩

theorem a47497 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1187.g47497 ⟨trivial, trivial, trivial, trivial⟩

theorem a47498 : GoodAt (mkPar 12 5) tab12 [1, 5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47498 ⟨trivial, a47497, trivial⟩

theorem a47499 : GoodAt (mkPar 12 5) tab12 [5, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1187.g47499 ⟨trivial, a47498, a47496, trivial⟩

theorem a47500 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1187.g47500 ⟨trivial, trivial, trivial⟩

theorem a47501 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47501 ⟨trivial, a47500, trivial⟩

theorem a47502 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1187.g47502 ⟨trivial, a47501, trivial, trivial⟩

theorem a47503 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1187.g47503 ⟨trivial, trivial, trivial, trivial⟩

theorem a47504 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47504 ⟨trivial, a47503, trivial⟩

theorem a47505 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1187.g47505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47506 : GoodAt (mkPar 12 5) tab12 [0, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1187.g47506 ⟨a47505, a47504, trivial, a47502, trivial⟩

theorem a47507 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1187.g47507 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47508 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1187.g47508 ⟨a47507, trivial, trivial⟩

theorem a47509 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1187.g47509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1187.g47510 ⟨a47509, a47508, trivial⟩

theorem a47511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47511 ⟨trivial, a47510, trivial⟩

theorem a47512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1187.g47512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47513 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1187.g47513 ⟨a47512, a47511, trivial, trivial⟩

theorem a47514 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1187.g47514 ⟨trivial, trivial, trivial⟩

theorem a47515 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47515 ⟨trivial, a47514, trivial⟩

theorem a47516 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1187.g47516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a47517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1187.g47517 ⟨a47516, trivial, a47515, trivial⟩

theorem a47518 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1187.g47518 ⟨trivial, a47517, trivial⟩

theorem a47519 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 2, 6, 8, 6, 2, 0, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1187.g47519 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
