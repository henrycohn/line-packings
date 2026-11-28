module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1484
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1485
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1486
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1487
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0369
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0370

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a59360 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59360 ⟨trivial, a59359, trivial⟩

theorem a59361 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1484.g59361 ⟨trivial, a59360, trivial, trivial, trivial⟩

theorem a59362 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1484.g59362 ⟨trivial, trivial, trivial, trivial⟩

theorem a59363 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59363 ⟨trivial, a59362, trivial⟩

theorem a59364 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1484.g59364 ⟨trivial, a59363, trivial, trivial, trivial⟩

theorem a59365 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1484.g59365 ⟨trivial, trivial, trivial⟩

theorem a59366 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1484.g59366 ⟨trivial, a59365, trivial, trivial, trivial⟩

theorem a59367 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59367 ⟨trivial, a59366, trivial⟩

theorem a59368 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1484.g59368 ⟨trivial, a59367, trivial, a59364, trivial⟩

theorem a59369 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59369 ⟨trivial, a59368, trivial⟩

theorem a59370 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1484.g59370 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59371 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1484.g59371 ⟨a59370, a59369, trivial, trivial, trivial, a59361, trivial⟩

theorem a59372 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1484.g59372 ⟨a59371, a59358, a59333, trivial⟩

theorem a59373 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1484.g59373 ⟨a59372, trivial⟩

theorem a59374 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1484.g59374 ⟨trivial, trivial, trivial, trivial⟩

theorem a59375 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59375 ⟨trivial, a59374, trivial⟩

theorem a59376 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59376 ⟨trivial, a59375, trivial⟩

theorem a59377 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1484.g59377 ⟨trivial, a59376, trivial, trivial⟩

theorem a59378 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59378 ⟨trivial, a59377, trivial⟩

theorem a59379 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1484.g59379 ⟨trivial, a59378, trivial, trivial⟩

theorem a59380 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1484.g59380 ⟨trivial, trivial, trivial, trivial⟩

theorem a59381 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1484.g59381 ⟨trivial, trivial, a59380, trivial⟩

theorem a59382 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59382 ⟨trivial, a59381, trivial⟩

theorem a59383 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1484.g59383 ⟨trivial, a59382, trivial, a59379, trivial⟩

theorem a59384 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1484.g59384 ⟨a59383, trivial⟩

theorem a59385 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1484.g59385 ⟨a59384, a59373, trivial, trivial, trivial, a59303, trivial⟩

theorem a59386 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 2 Block1484.g59386 ⟨a59385, a59288, a59179, trivial, a59130, trivial⟩

theorem a59387 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1484.g59387 ⟨a59386, trivial, trivial⟩

theorem a59388 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1484.g59388 ⟨a59387, trivial, trivial⟩

theorem a59389 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1484.g59389 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59390 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1484.g59390 ⟨a59389, trivial⟩

theorem a59391 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1484.g59391 ⟨trivial, a59390, trivial⟩

theorem a59392 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1484.g59392 ⟨trivial, a59391, trivial, trivial, trivial, trivial, trivial⟩

theorem a59393 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1484.g59393 ⟨a59392, trivial, trivial⟩

theorem a59394 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1484.g59394 ⟨a59393, trivial, trivial⟩

theorem a59395 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1484.g59395 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59396 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1484.g59396 ⟨a59395, a59394, trivial⟩

theorem a59397 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1484.g59397 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59398 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1484.g59398 ⟨a59397, trivial, a59396, trivial⟩

theorem a59399 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1484.g59399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59400 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59400 ⟨trivial, a59399, trivial⟩

theorem a59401 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59401 ⟨trivial, a59400, trivial⟩

theorem a59402 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1485.g59402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59403 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1485.g59403 ⟨a59402, a59401, trivial, trivial, trivial⟩

theorem a59404 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1485.g59404 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59405 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1485.g59405 ⟨a59404, a59403, trivial⟩

theorem a59406 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59406 ⟨trivial, a59405, trivial⟩

theorem a59407 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1485.g59407 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59408 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1485.g59408 ⟨trivial, trivial, a59407, trivial⟩

theorem a59409 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59409 ⟨trivial, a59408, trivial⟩

theorem a59410 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1485.g59410 ⟨trivial, a59409, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59411 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1485.g59411 ⟨a59410, a59406, trivial, trivial, trivial⟩

theorem a59412 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1485.g59412 ⟨a59411, trivial, trivial⟩

theorem a59413 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1485.g59413 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59414 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1485.g59414 ⟨a59413, a59412, trivial⟩

theorem a59415 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1485.g59415 ⟨trivial, trivial, trivial⟩

theorem a59416 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59416 ⟨trivial, a59415, trivial⟩

theorem a59417 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1485.g59417 ⟨trivial, a59416, trivial, trivial⟩

theorem a59418 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59418 ⟨trivial, a59417, trivial⟩

theorem a59419 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59419 ⟨trivial, a59418, trivial⟩

theorem a59420 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1485.g59420 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59421 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1485.g59421 ⟨a59420, a59419, trivial, trivial, trivial, trivial⟩

theorem a59422 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1485.g59422 ⟨a59421, a59414, trivial⟩

theorem a59423 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59423 ⟨trivial, a59422, trivial⟩

theorem a59424 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1485.g59424 ⟨trivial, trivial, trivial, trivial⟩

theorem a59425 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1485.g59425 ⟨trivial, trivial, trivial, a59424, trivial⟩

theorem a59426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1485.g59426 ⟨trivial, trivial, trivial, trivial⟩

theorem a59427 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59427 ⟨trivial, a59426, trivial⟩

theorem a59428 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1485.g59428 ⟨a59427, trivial⟩

theorem a59429 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1485.g59429 ⟨trivial, a59428, trivial, trivial⟩

theorem a59430 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59430 ⟨trivial, a59429, trivial⟩

theorem a59431 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1485.g59431 ⟨trivial, trivial, a59430, trivial⟩

theorem a59432 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1485.g59432 ⟨trivial, trivial, trivial⟩

theorem a59433 : GoodAt (mkPar 12 5) tab12 [1, 5, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59433 ⟨trivial, a59432, trivial⟩

theorem a59434 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1485.g59434 ⟨trivial, a59433, trivial, trivial⟩

theorem a59435 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1485.g59435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59436 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59436 ⟨trivial, a59435, trivial⟩

theorem a59437 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1485.g59437 ⟨trivial, a59436, trivial⟩

theorem a59438 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1485.g59438 ⟨trivial, a59437, trivial, trivial, trivial, trivial⟩

theorem a59439 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1485.g59439 ⟨a59438, trivial, trivial⟩

theorem a59440 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59440 ⟨trivial, a59439, trivial⟩

theorem a59441 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1486.g59441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59442 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1486.g59442 ⟨a59441, trivial, a59440, trivial⟩

theorem a59443 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59443 ⟨trivial, a59442, trivial⟩

theorem a59444 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59444 ⟨trivial, trivial, trivial, trivial⟩

theorem a59445 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59445 ⟨trivial, a59444, trivial⟩

theorem a59446 : GoodAt (mkPar 12 5) tab12 [6, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1486.g59446 ⟨trivial, a59445, trivial, trivial⟩

theorem a59447 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59447 ⟨trivial, trivial, trivial, trivial⟩

theorem a59448 : GoodAt (mkPar 12 5) tab12 [0, 8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1486.g59448 ⟨trivial, trivial, trivial, a59447, trivial⟩

theorem a59449 : GoodAt (mkPar 12 5) tab12 [8, 8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59449 ⟨trivial, a59448, trivial⟩

theorem a59450 : GoodAt (mkPar 12 5) tab12 [8, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 703 Block1486.g59450 ⟨trivial, a59449, trivial, a59446, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 78 Block1486.g59451 ⟨a59450, a59443, trivial, a59434, a59431, trivial, trivial, trivial, a59425, trivial⟩

theorem a59452 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1486.g59452 ⟨a59451, a59423, trivial, trivial, a59398, trivial⟩

theorem a59453 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1486.g59453 ⟨a59452, trivial, trivial⟩

theorem a59454 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1486.g59454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59455 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1486.g59455 ⟨a59454, trivial, trivial⟩

theorem a59456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1486.g59456 ⟨a59455, trivial, trivial⟩

theorem a59457 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1486.g59457 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59458 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1486.g59458 ⟨a59457, a59456, trivial⟩

theorem a59459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1486.g59459 ⟨trivial, trivial, a59458, trivial⟩

theorem a59460 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59460 ⟨trivial, trivial, trivial, trivial⟩

theorem a59461 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59461 ⟨trivial, a59460, trivial⟩

theorem a59462 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59462 ⟨trivial, a59461, trivial⟩

theorem a59463 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1486.g59463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1486.g59464 ⟨a59463, a59462, trivial, trivial, trivial⟩

theorem a59465 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1486.g59465 ⟨a59464, trivial, trivial⟩

theorem a59466 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59466 ⟨trivial, trivial, trivial, trivial⟩

theorem a59467 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59467 ⟨trivial, a59466, trivial⟩

theorem a59468 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1486.g59468 ⟨trivial, a59467, trivial, trivial, trivial, trivial⟩

theorem a59469 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1486.g59469 ⟨a59468, a59465, trivial⟩

theorem a59470 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59470 ⟨trivial, trivial, trivial, trivial⟩

theorem a59471 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59471 ⟨trivial, a59470, trivial⟩

theorem a59472 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1486.g59472 ⟨trivial, a59471, trivial, trivial, trivial, trivial⟩

theorem a59473 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1486.g59473 ⟨a59472, a59469, trivial⟩

theorem a59474 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59474 ⟨trivial, a59473, trivial⟩

theorem a59475 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59475 ⟨trivial, trivial, trivial, trivial⟩

theorem a59476 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1486.g59476 ⟨trivial, trivial, trivial, a59475, trivial⟩

theorem a59477 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1486.g59477 ⟨trivial, trivial, trivial, trivial⟩

theorem a59478 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1486.g59478 ⟨trivial, trivial, a59477, trivial⟩

theorem a59479 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1486.g59479 ⟨trivial, a59478, trivial⟩

theorem a59480 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1487.g59480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59481 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59481 ⟨trivial, a59480, trivial⟩

theorem a59482 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 9 383 Block1487.g59482 ⟨trivial, a59481, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 62 Block1487.g59483 ⟨a59482, a59479, trivial, trivial, trivial, trivial, trivial, a59476, trivial⟩

theorem a59484 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1487.g59484 ⟨a59483, a59474, trivial, trivial, a59459, trivial⟩

theorem a59485 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1487.g59485 ⟨a59484, trivial, trivial⟩

theorem a59486 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59486 ⟨trivial, a59485, trivial⟩

theorem a59487 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1487.g59487 ⟨trivial, trivial, trivial⟩

theorem a59488 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1487.g59488 ⟨trivial, trivial, trivial, trivial⟩

theorem a59489 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1487.g59489 ⟨a59488, trivial⟩

theorem a59490 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59490 ⟨trivial, a59489, trivial⟩

theorem a59491 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1487.g59491 ⟨trivial, trivial, a59490, trivial, trivial, trivial, a59487, trivial⟩

theorem a59492 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1487.g59492 ⟨a59491, trivial, trivial, trivial⟩

theorem a59493 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1487.g59493 ⟨a59492, trivial, trivial⟩

theorem a59494 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1487.g59494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59495 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1487.g59495 ⟨a59494, a59493, trivial⟩

theorem a59496 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1487.g59496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59497 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 15 Block1487.g59497 ⟨a59496, trivial, trivial, trivial, trivial, trivial⟩

theorem a59498 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1487.g59498 ⟨a59497, a59495, trivial⟩

theorem a59499 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59499 ⟨trivial, a59498, trivial⟩

theorem a59500 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1487.g59500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59501 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1487.g59501 ⟨a59500, trivial, trivial⟩

theorem a59502 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59502 ⟨trivial, a59501, trivial⟩

theorem a59503 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1487.g59503 ⟨trivial, trivial, a59502, trivial⟩

theorem a59504 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59504 ⟨trivial, a59503, trivial⟩

theorem a59505 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 10 1023 Block1487.g59505 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a59506 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 15 Block1487.g59506 ⟨a59505, a59504, trivial, trivial, trivial, trivial, trivial⟩

theorem a59507 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1487.g59507 ⟨a59506, a59499, trivial, trivial⟩

theorem a59508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1487.g59508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59509 ⟨trivial, a59508, trivial⟩

theorem a59510 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59510 ⟨trivial, a59509, trivial⟩

theorem a59511 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59511 ⟨trivial, a59510, trivial⟩

theorem a59512 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1487.g59512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a59513 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59513 ⟨trivial, a59512, trivial⟩

theorem a59514 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1487.g59514 ⟨trivial, trivial, trivial, trivial⟩

theorem a59515 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1487.g59515 ⟨a59514, trivial⟩

theorem a59516 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1487.g59516 ⟨trivial, a59515, trivial⟩

theorem a59517 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 110 Block1487.g59517 ⟨trivial, trivial, a59516, trivial, trivial, trivial, a59513, trivial⟩

theorem a59518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 3 Block1487.g59518 ⟨a59517, a59511, trivial, trivial, trivial⟩

theorem a59519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 4, 4, 1, 0, 0, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1487.g59519 ⟨a59518, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
