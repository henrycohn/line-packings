module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1384
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1385
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1386
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1387
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0344
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0345

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a55360 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1384.g55360 ⟨a55359, a55295, a55243, a55202, trivial⟩

theorem a55361 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1384.g55361 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55362 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1384.g55362 ⟨a55361, trivial, trivial⟩

theorem a55363 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1384.g55363 ⟨trivial, trivial, trivial, trivial⟩

theorem a55364 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1384.g55364 ⟨trivial, trivial, trivial⟩

theorem a55365 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1384.g55365 ⟨a55364, trivial⟩

theorem a55366 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1384.g55366 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55367 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block1384.g55367 ⟨a55366, a55365, a55363, a55362, trivial⟩

theorem a55368 : GoodAt (mkPar 12 5) tab12 [1, 3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55368 ⟨trivial, a55367, trivial⟩

theorem a55369 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1384.g55369 ⟨a55368, a55360, trivial⟩

theorem a55370 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1384.g55370 ⟨trivial, trivial, trivial, trivial⟩

theorem a55371 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1384.g55371 ⟨a55370, trivial, trivial⟩

theorem a55372 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1384.g55372 ⟨trivial, trivial, trivial⟩

theorem a55373 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1384.g55373 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55374 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1384.g55374 ⟨trivial, trivial, trivial, a55373, trivial, trivial⟩

theorem a55375 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1384.g55375 ⟨trivial, trivial, trivial, trivial⟩

theorem a55376 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55376 ⟨trivial, a55375, trivial⟩

theorem a55377 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55377 ⟨trivial, a55376, trivial⟩

theorem a55378 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55378 ⟨trivial, a55377, trivial⟩

theorem a55379 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1384.g55379 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55380 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1384.g55380 ⟨a55379, a55378, trivial, a55374, trivial, trivial, a55372, trivial⟩

theorem a55381 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1384.g55381 ⟨a55380, a55371, trivial⟩

theorem a55382 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1384.g55382 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55383 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1384.g55383 ⟨trivial, trivial, trivial, a55382, trivial, trivial⟩

theorem a55384 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1384.g55384 ⟨trivial, trivial, trivial⟩

theorem a55385 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1384.g55385 ⟨trivial, trivial, trivial⟩

theorem a55386 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55386 ⟨trivial, a55385, trivial⟩

theorem a55387 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1384.g55387 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55388 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1384.g55388 ⟨a55387, a55386, trivial⟩

theorem a55389 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55389 ⟨trivial, a55388, trivial⟩

theorem a55390 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1384.g55390 ⟨trivial, a55389, trivial, a55384, trivial⟩

theorem a55391 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1384.g55391 ⟨trivial, trivial, trivial⟩

theorem a55392 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1384.g55392 ⟨trivial, a55391, trivial⟩

theorem a55393 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1384.g55393 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55394 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1384.g55394 ⟨trivial, a55393, trivial, trivial, trivial, trivial⟩

theorem a55395 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1384.g55395 ⟨a55394, a55392, trivial⟩

theorem a55396 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1384.g55396 ⟨trivial, trivial, trivial, trivial⟩

theorem a55397 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1384.g55397 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55398 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1384.g55398 ⟨trivial, trivial, trivial, a55397, trivial, trivial⟩

theorem a55399 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1384.g55399 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55400 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1385.g55400 ⟨trivial, trivial, trivial⟩

theorem a55401 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55401 ⟨trivial, a55400, trivial⟩

theorem a55402 : GoodAt (mkPar 12 5) tab12 [6, 1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1385.g55402 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55403 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 6 Block1385.g55403 ⟨a55402, a55401, a55399, a55398, trivial, trivial, a55396, trivial⟩

theorem a55404 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1385.g55404 ⟨a55403, a55395, trivial⟩

theorem a55405 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55405 ⟨trivial, a55404, trivial⟩

theorem a55406 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55406 ⟨trivial, trivial, trivial, trivial⟩

theorem a55407 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1385.g55407 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55408 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 29 Block1385.g55408 ⟨trivial, trivial, trivial, a55407, trivial, trivial⟩

theorem a55409 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1385.g55409 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55410 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55410 ⟨trivial, trivial, trivial, trivial⟩

theorem a55411 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55411 ⟨trivial, a55410, trivial⟩

theorem a55412 : GoodAt (mkPar 12 5) tab12 [8, 4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 1023 Block1385.g55412 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55413 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 78 Block1385.g55413 ⟨a55412, a55411, trivial, a55409, a55408, trivial, trivial, trivial, a55406, trivial⟩

theorem a55414 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1385.g55414 ⟨a55413, a55405, a55390, a55383, a55381, trivial⟩

theorem a55415 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55415 ⟨trivial, trivial, trivial, trivial⟩

theorem a55416 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1385.g55416 ⟨trivial, trivial, a55415, trivial⟩

theorem a55417 : GoodAt (mkPar 12 5) tab12 [2, 4, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1385.g55417 ⟨trivial, trivial, trivial⟩

theorem a55418 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 9 Block1385.g55418 ⟨trivial, a55417, a55416, trivial, trivial⟩

theorem a55419 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1385.g55419 ⟨trivial, trivial, trivial⟩

theorem a55420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55420 ⟨trivial, a55419, trivial⟩

theorem a55421 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1385.g55421 ⟨trivial, a55420, trivial, trivial⟩

theorem a55422 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55422 ⟨trivial, trivial, trivial, trivial⟩

theorem a55423 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55423 ⟨trivial, a55422, trivial⟩

theorem a55424 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1385.g55424 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55425 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1385.g55425 ⟨a55424, a55423, trivial, a55421, trivial⟩

theorem a55426 : GoodAt (mkPar 12 5) tab12 [5, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1385.g55426 ⟨trivial, trivial, a55425, trivial⟩

theorem a55427 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1385.g55427 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55428 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1385.g55428 ⟨a55427, trivial, trivial⟩

theorem a55429 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1385.g55429 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55430 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1385.g55430 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55431 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block1385.g55431 ⟨a55430, trivial, a55429, trivial⟩

theorem a55432 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1385.g55432 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55433 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1385.g55433 ⟨a55432, a55431, trivial⟩

theorem a55434 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55434 ⟨trivial, trivial, trivial, trivial⟩

theorem a55435 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1385.g55435 ⟨trivial, trivial, trivial, trivial⟩

theorem a55436 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1385.g55436 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55437 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 22 Block1385.g55437 ⟨a55436, trivial, a55435, trivial, trivial, a55434, trivial⟩

theorem a55438 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1385.g55438 ⟨a55437, a55433, trivial⟩

theorem a55439 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1385.g55439 ⟨trivial, a55438, trivial⟩

theorem a55440 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1386.g55440 ⟨trivial, trivial, trivial⟩

theorem a55441 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1386.g55441 ⟨trivial, trivial, trivial⟩

theorem a55442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1386.g55442 ⟨trivial, trivial, trivial⟩

theorem a55443 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55443 ⟨trivial, a55442, trivial⟩

theorem a55444 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1386.g55444 ⟨trivial, a55443, a55441, trivial⟩

theorem a55445 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55445 ⟨trivial, a55444, trivial⟩

theorem a55446 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1386.g55446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55447 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1386.g55447 ⟨a55446, a55445, trivial, trivial, trivial, trivial, a55440, trivial⟩

theorem a55448 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1386.g55448 ⟨a55447, a55439, a55428, trivial⟩

theorem a55449 : GoodAt (mkPar 12 5) tab12 [1, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1386.g55449 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1386.g55450 ⟨trivial, trivial, trivial⟩

theorem a55451 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1386.g55451 ⟨trivial, trivial, a55450, trivial⟩

theorem a55452 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1386.g55452 ⟨trivial, trivial, trivial⟩

theorem a55453 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1386.g55453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55454 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1386.g55454 ⟨a55453, a55452, trivial⟩

theorem a55455 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1386.g55455 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55456 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block1386.g55456 ⟨a55455, trivial, trivial, trivial⟩

theorem a55457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55457 ⟨trivial, a55456, trivial⟩

theorem a55458 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1386.g55458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1386.g55459 ⟨a55458, a55457, trivial⟩

theorem a55460 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55460 ⟨trivial, a55459, trivial⟩

theorem a55461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1386.g55461 ⟨trivial, trivial, trivial, trivial⟩

theorem a55462 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1386.g55462 ⟨trivial, trivial, trivial, trivial⟩

theorem a55463 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1386.g55463 ⟨trivial, trivial, a55462, trivial, trivial⟩

theorem a55464 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1386.g55464 ⟨trivial, trivial, trivial, trivial⟩

theorem a55465 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55465 ⟨trivial, a55464, trivial⟩

theorem a55466 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1386.g55466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55467 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block1386.g55467 ⟨a55466, a55465, trivial, a55463, trivial, trivial, a55461, trivial⟩

theorem a55468 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1386.g55468 ⟨a55467, a55460, a55454, trivial⟩

theorem a55469 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55469 ⟨trivial, a55468, trivial⟩

theorem a55470 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1386.g55470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55471 : GoodAt (mkPar 12 5) tab12 [4, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1386.g55471 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55472 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1386.g55472 ⟨trivial, trivial, trivial, trivial⟩

theorem a55473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1386.g55473 ⟨trivial, trivial, trivial, trivial⟩

theorem a55474 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55474 ⟨trivial, a55473, trivial⟩

theorem a55475 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1386.g55475 ⟨trivial, a55474, trivial, a55472, trivial⟩

theorem a55476 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1386.g55476 ⟨trivial, a55475, trivial⟩

theorem a55477 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1386.g55477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55478 : GoodAt (mkPar 12 5) tab12 [4, 0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 46 Block1386.g55478 ⟨a55477, a55476, trivial, a55471, trivial, trivial, trivial, a55470, trivial⟩

theorem a55479 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1386.g55479 ⟨a55478, a55469, a55451, a55449, a55448, trivial⟩

theorem a55480 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1387.g55480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55481 : GoodAt (mkPar 12 5) tab12 [1, 6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55481 ⟨trivial, a55480, trivial⟩

theorem a55482 : GoodAt (mkPar 12 5) tab12 [6, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1387.g55482 ⟨a55481, a55479, trivial⟩

theorem a55483 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1387.g55483 ⟨trivial, trivial, trivial⟩

theorem a55484 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55484 ⟨trivial, a55483, trivial⟩

theorem a55485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55485 ⟨trivial, a55484, trivial⟩

theorem a55486 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block1387.g55486 ⟨trivial, a55485, trivial, trivial⟩

theorem a55487 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1387.g55487 ⟨trivial, trivial, trivial, trivial⟩

theorem a55488 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55488 ⟨trivial, a55487, trivial⟩

theorem a55489 : GoodAt (mkPar 12 5) tab12 [0, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1387.g55489 ⟨trivial, a55488, trivial, trivial, trivial, a55486, trivial⟩

theorem a55490 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1387.g55490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a55491 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1387.g55491 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55492 : GoodAt (mkPar 12 5) tab12 [7, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block1387.g55492 ⟨trivial, trivial, a55491, trivial⟩

theorem a55493 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1387.g55493 ⟨trivial, trivial, trivial⟩

theorem a55494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55494 ⟨trivial, a55493, trivial⟩

theorem a55495 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55495 ⟨trivial, a55494, trivial⟩

theorem a55496 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1387.g55496 ⟨trivial, a55495, trivial, trivial, trivial⟩

theorem a55497 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1387.g55497 ⟨trivial, trivial, trivial, trivial⟩

theorem a55498 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 13 Block1387.g55498 ⟨trivial, trivial, a55497, trivial, trivial⟩

theorem a55499 : GoodAt (mkPar 12 5) tab12 [4, 0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55499 ⟨trivial, a55498, trivial⟩

theorem a55500 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block1387.g55500 ⟨trivial, a55499, trivial, trivial, trivial, a55496, trivial⟩

theorem a55501 : GoodAt (mkPar 12 5) tab12 [8, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55501 ⟨trivial, a55500, trivial⟩

theorem a55502 : GoodAt (mkPar 12 5) tab12 [0, 9, 9, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1387.g55502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55503 : GoodAt (mkPar 12 5) tab12 [9, 9, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1387.g55503 ⟨a55502, trivial⟩

theorem a55504 : GoodAt (mkPar 12 5) tab12 [9, 7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 511 Block1387.g55504 ⟨a55503, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55505 : GoodAt (mkPar 12 5) tab12 [7, 4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 10 62 Block1387.g55505 ⟨a55504, a55501, a55492, a55490, trivial, trivial, trivial, trivial, trivial, a55489, trivial⟩

theorem a55506 : GoodAt (mkPar 12 5) tab12 [4, 0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 14 Block1387.g55506 ⟨a55505, a55482, a55426, a55418, trivial, trivial, trivial, a55414, trivial⟩

theorem a55507 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block1387.g55507 ⟨a55506, a55369, a55128, a55111, a55103, trivial⟩

theorem a55508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1387.g55508 ⟨trivial, trivial, trivial⟩

theorem a55509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55509 ⟨trivial, a55508, trivial⟩

theorem a55510 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1387.g55510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1387.g55511 ⟨a55510, a55509, trivial⟩

theorem a55512 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55512 ⟨trivial, a55511, trivial⟩

theorem a55513 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1387.g55513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block1387.g55514 ⟨a55513, a55512, trivial, trivial, trivial⟩

theorem a55515 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1387.g55515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a55516 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1387.g55516 ⟨a55515, trivial, trivial⟩

theorem a55517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1387.g55517 ⟨trivial, trivial, trivial⟩

theorem a55518 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1387.g55518 ⟨trivial, a55517, trivial⟩

theorem a55519 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 7, 7, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1387.g55519 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
