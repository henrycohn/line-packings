module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1736
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1737
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1738
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1739
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0433

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a69440 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1736.g69440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69441 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block1736.g69441 ⟨a69440, trivial, trivial, trivial, a69439, trivial⟩

theorem a69442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1736.g69442 ⟨a69441, a69437, trivial⟩

theorem a69443 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69443 ⟨trivial, a69442, trivial⟩

theorem a69444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1736.g69444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69445 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1736.g69445 ⟨a69444, trivial, trivial⟩

theorem a69446 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1736.g69446 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1736.g69447 ⟨a69446, trivial, trivial⟩

theorem a69448 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69448 ⟨trivial, a69447, trivial⟩

theorem a69449 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1736.g69449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1736.g69450 ⟨a69449, a69448, a69445, trivial⟩

theorem a69451 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1736.g69451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69452 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1736.g69452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69453 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1736.g69453 ⟨a69452, trivial, trivial⟩

theorem a69454 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1736.g69454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1736.g69455 ⟨a69454, trivial, trivial⟩

theorem a69456 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69456 ⟨trivial, a69455, trivial⟩

theorem a69457 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1736.g69457 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69458 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1736.g69458 ⟨a69457, a69456, a69453, trivial⟩

theorem a69459 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69459 ⟨trivial, a69458, trivial⟩

theorem a69460 : GoodAt (mkPar 12 5) tab12 [0, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1736.g69460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69461 : GoodAt (mkPar 12 5) tab12 [0, 7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1736.g69461 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69462 : GoodAt (mkPar 12 5) tab12 [7, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69462 ⟨trivial, a69461, trivial⟩

theorem a69463 : GoodAt (mkPar 12 5) tab12 [8, 6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block1736.g69463 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69464 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 9 126 Block1736.g69464 ⟨a69463, a69462, trivial, trivial, trivial, trivial, trivial, trivial, a69460, trivial⟩

theorem a69465 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1736.g69465 ⟨a69464, a69459, trivial, a69451, trivial, trivial, a69450, trivial⟩

theorem a69466 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1736.g69466 ⟨a69465, a69443, a69425, trivial⟩

theorem a69467 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1736.g69467 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69468 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1736.g69468 ⟨a69467, trivial, trivial⟩

theorem a69469 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1736.g69469 ⟨trivial, a69468, trivial⟩

theorem a69470 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1736.g69470 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69471 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1736.g69471 ⟨a69470, a69469, trivial⟩

theorem a69472 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1736.g69472 ⟨trivial, trivial, a69471, trivial⟩

theorem a69473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1736.g69473 ⟨trivial, trivial, trivial, trivial⟩

theorem a69474 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1736.g69474 ⟨a69473, trivial⟩

theorem a69475 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1736.g69475 ⟨trivial, trivial, trivial, trivial⟩

theorem a69476 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1736.g69476 ⟨a69475, trivial⟩

theorem a69477 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1736.g69477 ⟨trivial, a69476, a69474, trivial⟩

theorem a69478 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1736.g69478 ⟨trivial, trivial, a69477, trivial⟩

theorem a69479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1736.g69479 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69480 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1737.g69480 ⟨trivial, trivial, a69479, trivial⟩

theorem a69481 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1737.g69481 ⟨trivial, trivial, a69480, trivial⟩

theorem a69482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1737.g69482 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69483 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69483 ⟨trivial, trivial, trivial, trivial⟩

theorem a69484 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69484 ⟨trivial, a69483, trivial⟩

theorem a69485 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block1737.g69485 ⟨trivial, a69484, trivial, trivial, trivial, a69482, trivial⟩

theorem a69486 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1737.g69486 ⟨a69485, a69481, trivial⟩

theorem a69487 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69487 ⟨trivial, a69486, trivial⟩

theorem a69488 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69488 ⟨trivial, trivial, trivial, trivial⟩

theorem a69489 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69489 ⟨trivial, a69488, trivial⟩

theorem a69490 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69490 ⟨trivial, trivial, trivial, trivial⟩

theorem a69491 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69491 ⟨trivial, trivial, trivial, trivial⟩

theorem a69492 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69492 ⟨trivial, trivial, trivial, trivial⟩

theorem a69493 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69493 ⟨trivial, a69492, trivial⟩

theorem a69494 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1737.g69494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69495 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1737.g69495 ⟨a69494, a69493, a69491, trivial⟩

theorem a69496 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69496 ⟨trivial, a69495, trivial⟩

theorem a69497 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1737.g69497 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69498 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block1737.g69498 ⟨a69497, a69496, trivial, a69490, trivial, trivial, a69489, trivial⟩

theorem a69499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block1737.g69499 ⟨a69498, a69487, a69478, trivial, trivial⟩

theorem a69500 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1737.g69500 ⟨a69499, trivial, trivial⟩

theorem a69501 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1737.g69501 ⟨trivial, trivial, trivial⟩

theorem a69502 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69502 ⟨trivial, a69501, trivial⟩

theorem a69503 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1737.g69503 ⟨trivial, a69502, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69504 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1737.g69504 ⟨a69503, trivial, trivial⟩

theorem a69505 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69505 ⟨trivial, trivial, trivial, trivial⟩

theorem a69506 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1737.g69506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1737.g69507 ⟨a69506, a69505, trivial⟩

theorem a69508 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69508 ⟨trivial, a69507, trivial⟩

theorem a69509 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69509 ⟨trivial, trivial, trivial, trivial⟩

theorem a69510 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69510 ⟨trivial, a69509, trivial⟩

theorem a69511 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1737.g69511 ⟨trivial, a69510, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69512 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1737.g69512 ⟨a69511, a69508, trivial, trivial⟩

theorem a69513 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69513 ⟨trivial, a69512, trivial⟩

theorem a69514 : GoodAt (mkPar 12 5) tab12 [3, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69514 ⟨trivial, trivial, trivial, trivial⟩

theorem a69515 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1737.g69515 ⟨trivial, trivial, trivial, trivial⟩

theorem a69516 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69516 ⟨trivial, a69515, trivial⟩

theorem a69517 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1737.g69517 ⟨trivial, a69516, trivial, trivial, trivial⟩

theorem a69518 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1737.g69518 ⟨trivial, a69517, trivial⟩

theorem a69519 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 87 Block1737.g69519 ⟨trivial, a69518, trivial, a69514, trivial, trivial, trivial, trivial⟩

theorem a69520 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1738.g69520 ⟨a69519, a69513, trivial, trivial, a69504, trivial⟩

theorem a69521 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1738.g69521 ⟨a69520, a69500, trivial⟩

theorem a69522 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1738.g69522 ⟨trivial, trivial, trivial, trivial⟩

theorem a69523 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1738.g69523 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69524 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1738.g69524 ⟨a69523, a69522, trivial⟩

theorem a69525 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1738.g69525 ⟨trivial, trivial, trivial, trivial⟩

theorem a69526 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1738.g69526 ⟨a69525, trivial⟩

theorem a69527 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69527 ⟨trivial, a69526, trivial⟩

theorem a69528 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69528 ⟨trivial, a69527, trivial⟩

theorem a69529 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69529 ⟨trivial, a69528, trivial⟩

theorem a69530 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1738.g69530 ⟨trivial, trivial, trivial, trivial⟩

theorem a69531 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69531 ⟨trivial, a69530, trivial⟩

theorem a69532 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69532 ⟨trivial, a69531, trivial⟩

theorem a69533 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1738.g69533 ⟨trivial, trivial, trivial, trivial⟩

theorem a69534 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1738.g69534 ⟨a69533, trivial⟩

theorem a69535 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69535 ⟨trivial, a69534, trivial⟩

theorem a69536 : GoodAt (mkPar 12 5) tab12 [4, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69536 ⟨trivial, a69535, trivial⟩

theorem a69537 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1738.g69537 ⟨trivial, trivial, trivial⟩

theorem a69538 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69538 ⟨trivial, a69537, trivial⟩

theorem a69539 : GoodAt (mkPar 12 5) tab12 [5, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69539 ⟨trivial, a69538, trivial⟩

theorem a69540 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1738.g69540 ⟨trivial, trivial, trivial, trivial⟩

theorem a69541 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69541 ⟨trivial, a69540, trivial⟩

theorem a69542 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 143 Block1738.g69542 ⟨trivial, a69541, a69539, a69536, trivial, trivial, trivial, trivial, trivial⟩

theorem a69543 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1738.g69543 ⟨a69542, a69532, a69529, trivial, trivial, a69524, trivial⟩

theorem a69544 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1738.g69544 ⟨a69543, trivial, trivial⟩

theorem a69545 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1738.g69545 ⟨trivial, trivial, trivial⟩

theorem a69546 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69546 ⟨trivial, a69545, trivial⟩

theorem a69547 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1738.g69547 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1738.g69548 ⟨a69547, a69546, trivial, trivial⟩

theorem a69549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1738.g69549 ⟨trivial, trivial, trivial⟩

theorem a69550 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69550 ⟨trivial, a69549, trivial⟩

theorem a69551 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1738.g69551 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69552 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1738.g69552 ⟨a69551, a69550, trivial, trivial⟩

theorem a69553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69553 ⟨trivial, a69552, trivial⟩

theorem a69554 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1738.g69554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69555 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1738.g69555 ⟨a69554, a69553, trivial, trivial, a69548, trivial⟩

theorem a69556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1738.g69556 ⟨a69555, a69544, trivial⟩

theorem a69557 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1738.g69557 ⟨trivial, a69556, trivial⟩

theorem a69558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1738.g69558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69559 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1738.g69559 ⟨a69558, trivial, trivial⟩

theorem a69560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1739.g69560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1739.g69561 ⟨a69560, trivial, trivial⟩

theorem a69562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69562 ⟨trivial, a69561, trivial⟩

theorem a69563 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1739.g69563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1739.g69564 ⟨a69563, a69562, a69559, trivial⟩

theorem a69565 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1739.g69565 ⟨trivial, trivial, trivial, trivial⟩

theorem a69566 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1739.g69566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69567 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1739.g69567 ⟨a69566, a69565, trivial⟩

theorem a69568 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69568 ⟨trivial, a69567, trivial⟩

theorem a69569 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1739.g69569 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69570 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1739.g69570 ⟨a69569, a69568, trivial, trivial⟩

theorem a69571 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1739.g69571 ⟨trivial, trivial, trivial, trivial⟩

theorem a69572 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1739.g69572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69573 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1739.g69573 ⟨a69572, a69571, trivial⟩

theorem a69574 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69574 ⟨trivial, a69573, trivial⟩

theorem a69575 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1739.g69575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69576 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1739.g69576 ⟨a69575, a69574, trivial, trivial⟩

theorem a69577 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69577 ⟨trivial, a69576, trivial⟩

theorem a69578 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1739.g69578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69579 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1739.g69579 ⟨a69578, a69577, a69570, trivial⟩

theorem a69580 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69580 ⟨trivial, a69579, trivial⟩

theorem a69581 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1739.g69581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69582 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1739.g69582 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69583 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1739.g69583 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a69584 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69584 ⟨trivial, a69583, trivial⟩

theorem a69585 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 10 Block1739.g69585 ⟨trivial, a69584, trivial, a69582, trivial⟩

theorem a69586 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69586 ⟨trivial, a69585, trivial⟩

theorem a69587 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block1739.g69587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a69588 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block1739.g69588 ⟨a69587, a69586, trivial, trivial, trivial, trivial, trivial, a69581, trivial⟩

theorem a69589 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block1739.g69589 ⟨a69588, a69580, trivial, trivial, trivial, a69564, trivial⟩

theorem a69590 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1739.g69590 ⟨a69589, a69557, a69521, trivial⟩

theorem a69591 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1739.g69591 ⟨trivial, trivial, trivial⟩

theorem a69592 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1739.g69592 ⟨trivial, trivial, a69591, trivial⟩

theorem a69593 : GoodAt (mkPar 12 5) tab12 [1, 4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69593 ⟨trivial, a69592, trivial⟩

theorem a69594 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1739.g69594 ⟨a69593, a69590, trivial⟩

theorem a69595 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1739.g69595 ⟨trivial, trivial, trivial⟩

theorem a69596 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1739.g69596 ⟨trivial, a69595, trivial⟩

theorem a69597 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1739.g69597 ⟨trivial, a69596, trivial, trivial, trivial⟩

theorem a69598 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1739.g69598 ⟨a69597, trivial, trivial⟩

theorem a69599 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 2, 0, 4, 2, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1739.g69599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
