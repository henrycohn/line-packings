module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2460
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2461
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2462
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2463
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0614

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a98400 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2460.g98400 ⟨a98399, a98394, trivial⟩

theorem a98401 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98401 ⟨trivial, trivial, trivial, trivial⟩

theorem a98402 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98402 ⟨trivial, a98401, trivial⟩

theorem a98403 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2460.g98403 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98404 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2460.g98404 ⟨a98403, a98402, trivial, trivial⟩

theorem a98405 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2460.g98405 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98406 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2460.g98406 ⟨a98405, a98404, trivial⟩

theorem a98407 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98407 ⟨trivial, a98406, trivial⟩

theorem a98408 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2460.g98408 ⟨trivial, trivial, trivial⟩

theorem a98409 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2460.g98409 ⟨trivial, a98408, trivial, trivial⟩

theorem a98410 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98410 ⟨trivial, trivial, trivial, trivial⟩

theorem a98411 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98411 ⟨trivial, a98410, trivial⟩

theorem a98412 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2460.g98412 ⟨trivial, a98411, a98409, trivial⟩

theorem a98413 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2460.g98413 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98414 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98414 ⟨trivial, trivial, trivial, trivial⟩

theorem a98415 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2460.g98415 ⟨trivial, trivial, a98414, trivial⟩

theorem a98416 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98416 ⟨trivial, a98415, trivial⟩

theorem a98417 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2460.g98417 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98418 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block2460.g98418 ⟨a98417, a98416, trivial, a98413, trivial, trivial, a98412, trivial⟩

theorem a98419 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2460.g98419 ⟨a98418, a98407, a98400, trivial⟩

theorem a98420 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98420 ⟨trivial, trivial, trivial, trivial⟩

theorem a98421 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98421 ⟨trivial, a98420, trivial⟩

theorem a98422 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2460.g98422 ⟨trivial, trivial, a98421, trivial⟩

theorem a98423 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2460.g98423 ⟨trivial, trivial, a98422, trivial, trivial⟩

theorem a98424 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2460.g98424 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98425 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2460.g98425 ⟨a98424, trivial, trivial⟩

theorem a98426 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2460.g98426 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98427 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2460.g98427 ⟨a98426, a98425, trivial⟩

theorem a98428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2460.g98428 ⟨trivial, trivial, trivial⟩

theorem a98429 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98429 ⟨trivial, a98428, trivial⟩

theorem a98430 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2460.g98430 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98431 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2460.g98431 ⟨a98430, a98429, a98427, trivial⟩

theorem a98432 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98432 ⟨trivial, trivial, trivial, trivial⟩

theorem a98433 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2460.g98433 ⟨trivial, trivial, a98432, trivial⟩

theorem a98434 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98434 ⟨trivial, trivial, trivial, trivial⟩

theorem a98435 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2460.g98435 ⟨trivial, a98434, trivial⟩

theorem a98436 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2460.g98436 ⟨trivial, a98435, trivial, trivial, trivial, trivial, trivial⟩

theorem a98437 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2460.g98437 ⟨a98436, a98433, trivial, trivial⟩

theorem a98438 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2460.g98438 ⟨trivial, trivial, trivial, trivial⟩

theorem a98439 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2460.g98439 ⟨trivial, trivial, trivial⟩

theorem a98440 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2461.g98440 ⟨trivial, a98439, trivial, trivial, trivial⟩

theorem a98441 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98441 ⟨trivial, a98440, trivial⟩

theorem a98442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2461.g98442 ⟨trivial, a98441, trivial, trivial, trivial, a98438, trivial⟩

theorem a98443 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2461.g98443 ⟨a98442, a98437, trivial⟩

theorem a98444 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98444 ⟨trivial, trivial, trivial, trivial⟩

theorem a98445 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98445 ⟨trivial, a98444, trivial⟩

theorem a98446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98446 ⟨trivial, a98445, trivial⟩

theorem a98447 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98447 ⟨trivial, a98446, trivial⟩

theorem a98448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98448 ⟨trivial, trivial, trivial, trivial⟩

theorem a98449 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98449 ⟨trivial, trivial, trivial, trivial⟩

theorem a98450 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98450 ⟨trivial, a98449, trivial⟩

theorem a98451 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block2461.g98451 ⟨trivial, a98450, trivial, trivial, trivial, trivial, trivial, a98448, trivial⟩

theorem a98452 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2461.g98452 ⟨a98451, a98447, trivial, trivial⟩

theorem a98453 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2461.g98453 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98454 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2461.g98454 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98455 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98455 ⟨trivial, a98454, trivial⟩

theorem a98456 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2461.g98456 ⟨trivial, a98455, trivial, trivial, trivial, a98453, trivial⟩

theorem a98457 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2461.g98457 ⟨a98456, a98452, trivial⟩

theorem a98458 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98458 ⟨trivial, a98457, trivial⟩

theorem a98459 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98459 ⟨trivial, trivial, trivial, trivial⟩

theorem a98460 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2461.g98460 ⟨trivial, trivial, a98459, trivial⟩

theorem a98461 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2461.g98461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2461.g98462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98463 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98463 ⟨trivial, a98462, trivial⟩

theorem a98464 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2461.g98464 ⟨trivial, a98463, a98461, trivial⟩

theorem a98465 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98465 ⟨trivial, a98464, trivial⟩

theorem a98466 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2461.g98466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98467 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2461.g98467 ⟨a98466, a98465, trivial, trivial, trivial, a98460, trivial⟩

theorem a98468 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2461.g98468 ⟨a98467, a98458, a98443, trivial⟩

theorem a98469 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98469 ⟨trivial, a98468, trivial⟩

theorem a98470 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98470 ⟨trivial, trivial, trivial, trivial⟩

theorem a98471 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2461.g98471 ⟨trivial, trivial, a98470, trivial⟩

theorem a98472 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2461.g98472 ⟨a98471, a98469, a98431, trivial⟩

theorem a98473 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2461.g98473 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98474 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2461.g98474 ⟨a98473, trivial, trivial, trivial⟩

theorem a98475 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98475 ⟨trivial, a98474, trivial⟩

theorem a98476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2461.g98476 ⟨trivial, a98475, trivial, trivial, trivial⟩

theorem a98477 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2461.g98477 ⟨trivial, trivial, trivial, trivial⟩

theorem a98478 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2461.g98478 ⟨trivial, a98477, trivial⟩

theorem a98479 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2461.g98479 ⟨trivial, a98478, a98476, trivial⟩

theorem a98480 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2462.g98480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98481 : GoodAt (mkPar 12 5) tab12 [2, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2462.g98481 ⟨trivial, trivial, trivial, a98480, trivial⟩

theorem a98482 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2462.g98482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98483 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2462.g98483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98484 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2462.g98484 ⟨a98483, trivial, trivial, trivial⟩

theorem a98485 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98485 ⟨trivial, a98484, trivial⟩

theorem a98486 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2462.g98486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98487 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 3 Block2462.g98487 ⟨a98486, a98485, a98482, a98481, trivial, trivial, trivial⟩

theorem a98488 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2462.g98488 ⟨a98487, a98479, trivial, trivial⟩

theorem a98489 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98489 ⟨trivial, trivial, trivial, trivial⟩

theorem a98490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2462.g98490 ⟨trivial, a98489, trivial, trivial, trivial, trivial⟩

theorem a98491 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2462.g98491 ⟨a98490, a98488, trivial⟩

theorem a98492 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98492 ⟨trivial, trivial, trivial, trivial⟩

theorem a98493 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2462.g98493 ⟨trivial, trivial, a98492, trivial⟩

theorem a98494 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 4, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98494 ⟨trivial, trivial, trivial, trivial⟩

theorem a98495 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98495 ⟨trivial, a98494, trivial⟩

theorem a98496 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2462.g98496 ⟨trivial, a98495, trivial, trivial, trivial⟩

theorem a98497 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98497 ⟨trivial, a98496, trivial⟩

theorem a98498 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98498 ⟨trivial, a98497, trivial⟩

theorem a98499 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2462.g98499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98500 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2462.g98500 ⟨a98499, a98498, trivial, trivial, trivial, a98493, trivial⟩

theorem a98501 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2462.g98501 ⟨a98500, a98491, trivial⟩

theorem a98502 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98502 ⟨trivial, a98501, trivial⟩

theorem a98503 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98503 ⟨trivial, trivial, trivial, trivial⟩

theorem a98504 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2462.g98504 ⟨trivial, a98503, trivial, trivial⟩

theorem a98505 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98505 ⟨trivial, trivial, trivial, trivial⟩

theorem a98506 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98506 ⟨trivial, a98505, trivial⟩

theorem a98507 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2462.g98507 ⟨trivial, a98506, a98504, trivial⟩

theorem a98508 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98508 ⟨trivial, trivial, trivial, trivial⟩

theorem a98509 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2462.g98509 ⟨trivial, trivial, a98508, trivial⟩

theorem a98510 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98510 ⟨trivial, a98509, trivial⟩

theorem a98511 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2462.g98511 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98512 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2462.g98512 ⟨a98511, a98510, trivial, a98507, trivial⟩

theorem a98513 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2462.g98513 ⟨trivial, trivial, trivial, trivial⟩

theorem a98514 : GoodAt (mkPar 12 5) tab12 [1, 5, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2462.g98514 ⟨trivial, trivial, a98513, trivial⟩

theorem a98515 : GoodAt (mkPar 12 5) tab12 [5, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 13 Block2462.g98515 ⟨trivial, trivial, a98514, trivial, trivial⟩

theorem a98516 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2462.g98516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98517 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2462.g98517 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2462.g98518 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98519 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2462.g98519 ⟨trivial, a98518, trivial⟩

theorem a98520 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2463.g98520 ⟨trivial, a98519, a98517, trivial⟩

theorem a98521 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2463.g98521 ⟨trivial, trivial, trivial, trivial⟩

theorem a98522 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2463.g98522 ⟨trivial, a98521, trivial, trivial, trivial⟩

theorem a98523 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2463.g98523 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98524 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98524 ⟨trivial, a98523, trivial⟩

theorem a98525 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2463.g98525 ⟨trivial, a98524, a98522, trivial⟩

theorem a98526 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98526 ⟨trivial, a98525, trivial⟩

theorem a98527 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2463.g98527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98528 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2463.g98528 ⟨a98527, a98526, trivial, a98520, trivial⟩

theorem a98529 : GoodAt (mkPar 12 5) tab12 [1, 6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98529 ⟨trivial, a98528, trivial⟩

theorem a98530 : GoodAt (mkPar 12 5) tab12 [6, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2463.g98530 ⟨trivial, a98529, a98516, trivial⟩

theorem a98531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2463.g98531 ⟨trivial, trivial, trivial, trivial⟩

theorem a98532 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98532 ⟨trivial, a98531, trivial⟩

theorem a98533 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2463.g98533 ⟨trivial, trivial, trivial, trivial⟩

theorem a98534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98534 ⟨trivial, a98533, trivial⟩

theorem a98535 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98535 ⟨trivial, a98534, trivial⟩

theorem a98536 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2463.g98536 ⟨trivial, a98535, a98532, trivial⟩

theorem a98537 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98537 ⟨trivial, a98536, trivial⟩

theorem a98538 : GoodAt (mkPar 12 5) tab12 [0, 1, 7, 8, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2463.g98538 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98539 : GoodAt (mkPar 12 5) tab12 [1, 7, 8, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2463.g98539 ⟨a98538, trivial⟩

theorem a98540 : GoodAt (mkPar 12 5) tab12 [7, 8, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2463.g98540 ⟨a98539, trivial, trivial⟩

theorem a98541 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 383 Block2463.g98541 ⟨trivial, a98540, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98542 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 9 30 Block2463.g98542 ⟨a98541, a98537, a98530, a98515, trivial, trivial, trivial, trivial, a98512, trivial⟩

theorem a98543 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block2463.g98543 ⟨a98542, a98502, a98472, a98423, trivial, trivial, a98419, trivial⟩

theorem a98544 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2463.g98544 ⟨a98543, a98382, a98253, trivial⟩

theorem a98545 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2463.g98545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a98546 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2463.g98546 ⟨a98545, trivial, trivial⟩

theorem a98547 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98547 ⟨trivial, a98546, trivial⟩

theorem a98548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2463.g98548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a98549 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2463.g98549 ⟨a98548, a98547, trivial⟩

theorem a98550 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2463.g98550 ⟨trivial, trivial, trivial⟩

theorem a98551 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2463.g98551 ⟨trivial, a98550, trivial, trivial⟩

theorem a98552 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98552 ⟨trivial, a98551, trivial⟩

theorem a98553 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98553 ⟨trivial, a98552, trivial⟩

theorem a98554 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2463.g98554 ⟨trivial, a98553, trivial⟩

theorem a98555 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2463.g98555 ⟨trivial, a98554, trivial, trivial⟩

theorem a98556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2463.g98556 ⟨trivial, trivial, trivial, trivial⟩

theorem a98557 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2463.g98557 ⟨trivial, trivial, trivial, trivial⟩

theorem a98558 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 7 110 Block2463.g98558 ⟨trivial, trivial, a98557, trivial, trivial, trivial, a98556, trivial⟩

theorem a98559 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 0, 0, 7, 6, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2463.g98559 ⟨a98558, a98555, a98549, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
