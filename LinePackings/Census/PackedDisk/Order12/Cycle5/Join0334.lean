module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1336
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1337
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1338
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1339
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0333

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a53440 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1336.g53440 ⟨a53439, trivial, trivial⟩

theorem a53441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1336.g53441 ⟨trivial, trivial, trivial, trivial⟩

theorem a53442 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1336.g53442 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53443 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1336.g53443 ⟨a53442, trivial, trivial, trivial, a53441, trivial⟩

theorem a53444 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1336.g53444 ⟨a53443, a53440, trivial⟩

theorem a53445 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53445 ⟨trivial, a53444, trivial⟩

theorem a53446 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1336.g53446 ⟨trivial, trivial, trivial⟩

theorem a53447 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53447 ⟨trivial, a53446, trivial⟩

theorem a53448 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1336.g53448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53449 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1336.g53449 ⟨a53448, a53447, trivial, trivial⟩

theorem a53450 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1336.g53450 ⟨trivial, trivial, trivial⟩

theorem a53451 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53451 ⟨trivial, a53450, trivial⟩

theorem a53452 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1336.g53452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53453 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1336.g53453 ⟨a53452, a53451, trivial, trivial⟩

theorem a53454 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53454 ⟨trivial, a53453, trivial⟩

theorem a53455 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1336.g53455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53456 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1336.g53456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53457 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53457 ⟨trivial, a53456, trivial⟩

theorem a53458 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block1336.g53458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53459 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 126 Block1336.g53459 ⟨a53458, a53457, trivial, trivial, trivial, trivial, trivial, trivial, a53455, trivial⟩

theorem a53460 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block1336.g53460 ⟨a53459, a53454, trivial, trivial, trivial, trivial, a53449, trivial⟩

theorem a53461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1336.g53461 ⟨a53460, a53445, a53436, trivial⟩

theorem a53462 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1336.g53462 ⟨trivial, trivial, trivial, trivial⟩

theorem a53463 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1336.g53463 ⟨a53462, trivial, trivial⟩

theorem a53464 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1336.g53464 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53465 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1336.g53465 ⟨a53464, a53463, trivial⟩

theorem a53466 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1336.g53466 ⟨trivial, trivial, trivial, trivial⟩

theorem a53467 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1336.g53467 ⟨trivial, trivial, trivial, trivial⟩

theorem a53468 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53468 ⟨trivial, a53467, trivial⟩

theorem a53469 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1336.g53469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53470 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1336.g53470 ⟨a53469, a53468, trivial, trivial, a53466, trivial⟩

theorem a53471 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1336.g53471 ⟨a53470, a53465, trivial⟩

theorem a53472 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1336.g53472 ⟨trivial, trivial, trivial⟩

theorem a53473 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53473 ⟨trivial, a53472, trivial⟩

theorem a53474 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1336.g53474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53475 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1336.g53475 ⟨a53474, a53473, trivial, trivial⟩

theorem a53476 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1336.g53476 ⟨a53475, trivial, trivial⟩

theorem a53477 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1336.g53477 ⟨trivial, trivial, trivial, trivial⟩

theorem a53478 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1336.g53478 ⟨trivial, a53477, trivial⟩

theorem a53479 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1336.g53479 ⟨trivial, a53478, trivial, trivial, trivial, trivial⟩

theorem a53480 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1337.g53480 ⟨a53479, a53476, trivial⟩

theorem a53481 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53481 ⟨trivial, trivial, trivial, trivial⟩

theorem a53482 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53482 ⟨trivial, trivial, trivial, trivial⟩

theorem a53483 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53483 ⟨trivial, trivial, trivial, trivial⟩

theorem a53484 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53484 ⟨trivial, a53483, trivial⟩

theorem a53485 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1337.g53485 ⟨trivial, a53484, a53482, trivial⟩

theorem a53486 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53486 ⟨trivial, a53485, trivial⟩

theorem a53487 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1337.g53487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1337.g53488 ⟨a53487, a53486, trivial, trivial, a53481, trivial⟩

theorem a53489 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1337.g53489 ⟨a53488, a53480, trivial⟩

theorem a53490 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53490 ⟨trivial, a53489, trivial⟩

theorem a53491 : GoodAt (mkPar 12 5) tab12 [2, 3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53491 ⟨trivial, trivial, trivial, trivial⟩

theorem a53492 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1337.g53492 ⟨a53491, a53490, a53471, trivial⟩

theorem a53493 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53493 ⟨trivial, trivial, trivial, trivial⟩

theorem a53494 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1337.g53494 ⟨a53493, trivial⟩

theorem a53495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block1337.g53495 ⟨trivial, a53494, trivial, trivial, trivial⟩

theorem a53496 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1337.g53496 ⟨a53495, trivial, trivial⟩

theorem a53497 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1337.g53497 ⟨a53496, trivial⟩

theorem a53498 : GoodAt (mkPar 12 5) tab12 [3, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53498 ⟨trivial, trivial, trivial, trivial⟩

theorem a53499 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53499 ⟨trivial, trivial, trivial, trivial⟩

theorem a53500 : GoodAt (mkPar 12 5) tab12 [4, 1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53500 ⟨trivial, a53499, trivial⟩

theorem a53501 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 39 Block1337.g53501 ⟨trivial, a53500, a53498, trivial, trivial, trivial, trivial⟩

theorem a53502 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1337.g53502 ⟨a53501, trivial, trivial⟩

theorem a53503 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1337.g53503 ⟨a53502, a53497, trivial⟩

theorem a53504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1337.g53504 ⟨trivial, trivial, trivial⟩

theorem a53505 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1337.g53505 ⟨trivial, trivial, trivial⟩

theorem a53506 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53506 ⟨trivial, a53505, trivial⟩

theorem a53507 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53507 ⟨trivial, trivial, trivial, trivial⟩

theorem a53508 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53508 ⟨trivial, a53507, trivial⟩

theorem a53509 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1337.g53509 ⟨trivial, a53508, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53510 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block1337.g53510 ⟨a53509, a53506, trivial, trivial, a53504, trivial⟩

theorem a53511 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1337.g53511 ⟨a53510, a53503, trivial⟩

theorem a53512 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block1337.g53512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53513 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block1337.g53513 ⟨a53512, trivial, trivial, trivial, trivial⟩

theorem a53514 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1337.g53514 ⟨a53513, trivial, trivial⟩

theorem a53515 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1337.g53515 ⟨trivial, trivial, trivial, trivial⟩

theorem a53516 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block1337.g53516 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53517 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block1337.g53517 ⟨a53516, trivial, trivial, trivial, a53515, trivial⟩

theorem a53518 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1337.g53518 ⟨a53517, a53514, trivial⟩

theorem a53519 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1337.g53519 ⟨trivial, a53518, trivial⟩

theorem a53520 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1338.g53520 ⟨trivial, trivial, trivial, trivial⟩

theorem a53521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53521 ⟨trivial, trivial, trivial⟩

theorem a53522 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53522 ⟨trivial, a53521, trivial⟩

theorem a53523 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53523 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53524 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1338.g53524 ⟨a53523, a53522, trivial, trivial⟩

theorem a53525 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53525 ⟨trivial, a53524, trivial⟩

theorem a53526 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1338.g53526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53527 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53527 ⟨trivial, a53526, trivial⟩

theorem a53528 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1338.g53528 ⟨trivial, a53527, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53529 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block1338.g53529 ⟨a53528, a53525, trivial, trivial, trivial, a53520, trivial⟩

theorem a53530 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1338.g53530 ⟨a53529, a53519, a53511, trivial⟩

theorem a53531 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53531 ⟨trivial, a53530, trivial⟩

theorem a53532 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53532 ⟨trivial, trivial, trivial⟩

theorem a53533 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1338.g53533 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53534 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block1338.g53534 ⟨a53533, a53532, trivial⟩

theorem a53535 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53535 ⟨trivial, a53534, trivial⟩

theorem a53536 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53537 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1338.g53537 ⟨a53536, a53535, trivial, trivial⟩

theorem a53538 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53538 ⟨trivial, trivial, trivial⟩

theorem a53539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53539 ⟨trivial, trivial, trivial⟩

theorem a53540 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53540 ⟨trivial, a53539, trivial⟩

theorem a53541 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53542 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1338.g53542 ⟨a53541, a53540, a53538, trivial⟩

theorem a53543 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53543 ⟨trivial, a53542, trivial⟩

theorem a53544 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1338.g53544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53545 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53545 ⟨trivial, a53544, trivial⟩

theorem a53546 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1338.g53546 ⟨trivial, a53545, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53547 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1338.g53547 ⟨a53546, a53543, trivial, a53537, trivial⟩

theorem a53548 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1338.g53548 ⟨trivial, trivial, trivial, trivial⟩

theorem a53549 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1338.g53549 ⟨trivial, trivial, trivial, trivial⟩

theorem a53550 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53550 ⟨trivial, trivial, trivial⟩

theorem a53551 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53552 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1338.g53552 ⟨a53551, a53550, a53549, trivial⟩

theorem a53553 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53553 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53554 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1338.g53554 ⟨a53553, trivial, trivial⟩

theorem a53555 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1338.g53555 ⟨trivial, a53554, trivial⟩

theorem a53556 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1338.g53556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53557 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1338.g53557 ⟨a53556, a53555, trivial, trivial⟩

theorem a53558 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53558 ⟨trivial, trivial, trivial⟩

theorem a53559 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1338.g53559 ⟨trivial, trivial, trivial⟩

theorem a53560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53560 ⟨trivial, a53559, trivial⟩

theorem a53561 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1339.g53561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53562 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1339.g53562 ⟨a53561, a53560, a53558, trivial⟩

theorem a53563 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53563 ⟨trivial, a53562, trivial⟩

theorem a53564 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53564 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53565 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53565 ⟨trivial, a53564, trivial⟩

theorem a53566 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block1339.g53566 ⟨trivial, a53565, trivial, trivial, trivial, trivial, trivial⟩

theorem a53567 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block1339.g53567 ⟨a53566, a53563, a53557, trivial⟩

theorem a53568 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53568 ⟨trivial, a53567, trivial⟩

theorem a53569 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1339.g53569 ⟨trivial, a53568, a53552, trivial⟩

theorem a53570 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1339.g53570 ⟨trivial, trivial, trivial⟩

theorem a53571 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53571 ⟨trivial, a53570, trivial⟩

theorem a53572 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1339.g53572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53573 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1339.g53573 ⟨a53572, a53571, trivial, trivial⟩

theorem a53574 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1339.g53574 ⟨trivial, trivial, trivial⟩

theorem a53575 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53575 ⟨trivial, a53574, trivial⟩

theorem a53576 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block1339.g53576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53577 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block1339.g53577 ⟨a53576, a53575, trivial, trivial⟩

theorem a53578 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53578 ⟨trivial, a53577, trivial⟩

theorem a53579 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53579 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53580 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53580 ⟨trivial, a53579, trivial⟩

theorem a53581 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block1339.g53581 ⟨trivial, a53580, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53582 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block1339.g53582 ⟨a53581, a53578, trivial, a53573, trivial⟩

theorem a53583 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53583 ⟨trivial, a53582, trivial⟩

theorem a53584 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block1339.g53584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a53585 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block1339.g53585 ⟨trivial, trivial, trivial, trivial⟩

theorem a53586 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53587 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53587 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53588 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53588 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53589 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53589 ⟨trivial, a53588, trivial⟩

theorem a53590 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block1339.g53590 ⟨trivial, a53589, trivial, a53587, trivial⟩

theorem a53591 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53591 ⟨trivial, a53590, trivial⟩

theorem a53592 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block1339.g53592 ⟨trivial, a53591, a53586, trivial⟩

theorem a53593 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block1339.g53593 ⟨trivial, trivial, trivial⟩

theorem a53594 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block1339.g53594 ⟨trivial, a53593, trivial, trivial, trivial, trivial⟩

theorem a53595 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block1339.g53595 ⟨trivial, a53594, trivial⟩

theorem a53596 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block1339.g53596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a53597 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block1339.g53597 ⟨a53596, trivial⟩

theorem a53598 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block1339.g53598 ⟨a53597, trivial, trivial⟩

theorem a53599 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 2, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block1339.g53599 ⟨trivial, a53598, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
