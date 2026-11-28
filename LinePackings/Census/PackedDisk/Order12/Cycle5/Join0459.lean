module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1836
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1837
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1838
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1839
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0458

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a73440 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73440 ⟨trivial, a73439, trivial⟩

theorem a73441 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73441 ⟨trivial, a73440, trivial⟩

theorem a73442 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73442 ⟨trivial, a73441, trivial⟩

theorem a73443 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1836.g73443 ⟨trivial, trivial, trivial, trivial⟩

theorem a73444 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73444 ⟨trivial, a73443, trivial⟩

theorem a73445 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1836.g73445 ⟨trivial, a73444, trivial, trivial, trivial, trivial, trivial⟩

theorem a73446 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1836.g73446 ⟨a73445, a73442, trivial, trivial⟩

theorem a73447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1836.g73447 ⟨trivial, trivial, trivial⟩

theorem a73448 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73448 ⟨trivial, a73447, trivial⟩

theorem a73449 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1836.g73449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73450 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1836.g73450 ⟨a73449, a73448, trivial, trivial⟩

theorem a73451 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73451 ⟨trivial, a73450, trivial⟩

theorem a73452 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1836.g73452 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73453 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73453 ⟨trivial, a73452, trivial⟩

theorem a73454 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 95 Block1836.g73454 ⟨trivial, a73453, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73455 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block1836.g73455 ⟨a73454, a73451, trivial, a73446, trivial⟩

theorem a73456 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73456 ⟨trivial, a73455, trivial⟩

theorem a73457 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1836.g73457 ⟨trivial, trivial, trivial, trivial⟩

theorem a73458 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1836.g73458 ⟨trivial, trivial, trivial, trivial, a73457, trivial⟩

theorem a73459 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1836.g73459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73460 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1836.g73460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73461 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73461 ⟨trivial, a73460, trivial⟩

theorem a73462 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block1836.g73462 ⟨trivial, a73461, trivial, trivial, a73459, trivial⟩

theorem a73463 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73463 ⟨trivial, a73462, trivial⟩

theorem a73464 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block1836.g73464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73465 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 10 254 Block1836.g73465 ⟨a73464, a73463, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a73458, trivial⟩

theorem a73466 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block1836.g73466 ⟨a73465, a73456, a73437, trivial, trivial, trivial, trivial, a73435, trivial⟩

theorem a73467 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block1836.g73467 ⟨a73466, a73427, a73380, a73375, trivial⟩

theorem a73468 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1836.g73468 ⟨trivial, trivial, trivial⟩

theorem a73469 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1836.g73469 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73470 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1836.g73470 ⟨a73469, a73468, trivial⟩

theorem a73471 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1836.g73471 ⟨trivial, trivial, a73470, trivial⟩

theorem a73472 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1836.g73472 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73473 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1836.g73473 ⟨a73472, trivial, trivial⟩

theorem a73474 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73474 ⟨trivial, a73473, trivial⟩

theorem a73475 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1836.g73475 ⟨trivial, a73474, a73471, trivial⟩

theorem a73476 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1836.g73476 ⟨trivial, trivial, trivial⟩

theorem a73477 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1836.g73477 ⟨trivial, a73476, trivial⟩

theorem a73478 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1836.g73478 ⟨trivial, a73477, trivial, trivial, trivial⟩

theorem a73479 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1836.g73479 ⟨a73478, trivial, trivial⟩

theorem a73480 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block1837.g73480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73481 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1837.g73481 ⟨a73480, a73479, trivial⟩

theorem a73482 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1837.g73482 ⟨trivial, trivial, trivial⟩

theorem a73483 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1837.g73483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block1837.g73484 ⟨a73483, trivial, trivial, trivial, trivial, a73482, trivial⟩

theorem a73485 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1837.g73485 ⟨a73484, trivial, trivial⟩

theorem a73486 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1837.g73486 ⟨trivial, trivial, trivial, trivial⟩

theorem a73487 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block1837.g73487 ⟨trivial, trivial, trivial, trivial, a73486, trivial⟩

theorem a73488 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1837.g73488 ⟨a73487, a73485, trivial⟩

theorem a73489 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73489 ⟨trivial, a73488, trivial⟩

theorem a73490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1837.g73490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73491 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1837.g73491 ⟨a73490, trivial, trivial⟩

theorem a73492 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1837.g73492 ⟨trivial, trivial, a73491, trivial⟩

theorem a73493 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1837.g73493 ⟨trivial, trivial, trivial, trivial⟩

theorem a73494 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1837.g73494 ⟨trivial, trivial, trivial⟩

theorem a73495 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73495 ⟨trivial, a73494, trivial⟩

theorem a73496 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1837.g73496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73497 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1837.g73497 ⟨a73496, a73495, trivial, trivial⟩

theorem a73498 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1837.g73498 ⟨trivial, trivial, a73497, trivial⟩

theorem a73499 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73499 ⟨trivial, a73498, trivial⟩

theorem a73500 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1837.g73500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73501 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73501 ⟨trivial, a73500, trivial⟩

theorem a73502 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block1837.g73502 ⟨trivial, a73501, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73503 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1837.g73503 ⟨a73502, a73499, a73493, trivial, trivial, a73492, trivial⟩

theorem a73504 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1837.g73504 ⟨a73503, a73489, a73481, trivial⟩

theorem a73505 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1837.g73505 ⟨trivial, trivial, trivial⟩

theorem a73506 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1837.g73506 ⟨a73505, trivial⟩

theorem a73507 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1837.g73507 ⟨trivial, a73506, trivial, trivial, trivial⟩

theorem a73508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1837.g73508 ⟨a73507, trivial, trivial⟩

theorem a73509 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1837.g73509 ⟨a73508, trivial⟩

theorem a73510 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1837.g73510 ⟨trivial, trivial, trivial, trivial⟩

theorem a73511 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73511 ⟨trivial, a73510, trivial⟩

theorem a73512 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1837.g73512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73513 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1837.g73513 ⟨a73512, a73511, trivial⟩

theorem a73514 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73514 ⟨trivial, a73513, trivial⟩

theorem a73515 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1837.g73515 ⟨trivial, trivial, trivial, trivial⟩

theorem a73516 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1837.g73516 ⟨trivial, a73515, trivial⟩

theorem a73517 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block1837.g73517 ⟨trivial, a73516, trivial, trivial, trivial, trivial, trivial⟩

theorem a73518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block1837.g73518 ⟨a73517, a73514, trivial, trivial, trivial⟩

theorem a73519 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1837.g73519 ⟨a73518, a73509, trivial⟩

theorem a73520 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1838.g73520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73521 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1838.g73521 ⟨a73520, trivial, trivial⟩

theorem a73522 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1838.g73522 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73523 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1838.g73523 ⟨a73522, trivial, trivial⟩

theorem a73524 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73524 ⟨trivial, a73523, trivial⟩

theorem a73525 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1838.g73525 ⟨trivial, a73524, trivial, trivial⟩

theorem a73526 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73526 ⟨trivial, a73525, trivial⟩

theorem a73527 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1838.g73527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73528 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1838.g73528 ⟨a73527, a73526, trivial, trivial, a73521, trivial⟩

theorem a73529 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1838.g73529 ⟨a73528, a73519, trivial⟩

theorem a73530 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1838.g73530 ⟨trivial, trivial, trivial⟩

theorem a73531 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73531 ⟨trivial, a73530, trivial⟩

theorem a73532 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73532 ⟨trivial, a73531, trivial⟩

theorem a73533 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1838.g73533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1838.g73534 ⟨a73533, a73532, trivial, trivial⟩

theorem a73535 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1838.g73535 ⟨a73534, trivial, trivial⟩

theorem a73536 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1838.g73536 ⟨trivial, trivial, trivial⟩

theorem a73537 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1838.g73537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73538 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1838.g73538 ⟨a73537, a73536, trivial⟩

theorem a73539 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1838.g73539 ⟨trivial, trivial, trivial⟩

theorem a73540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73540 ⟨trivial, a73539, trivial⟩

theorem a73541 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1838.g73541 ⟨trivial, a73540, trivial, trivial⟩

theorem a73542 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73542 ⟨trivial, a73541, trivial⟩

theorem a73543 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73543 ⟨trivial, a73542, trivial⟩

theorem a73544 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1838.g73544 ⟨trivial, trivial, trivial⟩

theorem a73545 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73545 ⟨trivial, a73544, trivial⟩

theorem a73546 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1838.g73546 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73547 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1838.g73547 ⟨a73546, a73545, a73543, trivial, trivial, a73538, trivial⟩

theorem a73548 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1838.g73548 ⟨a73547, a73535, trivial⟩

theorem a73549 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1838.g73549 ⟨trivial, trivial, trivial⟩

theorem a73550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73550 ⟨trivial, a73549, trivial⟩

theorem a73551 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block1838.g73551 ⟨trivial, a73550, trivial, trivial⟩

theorem a73552 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1838.g73552 ⟨trivial, trivial, trivial, trivial⟩

theorem a73553 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73553 ⟨trivial, a73552, trivial⟩

theorem a73554 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1838.g73554 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73555 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block1838.g73555 ⟨a73554, a73553, trivial, trivial, a73551, trivial⟩

theorem a73556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1838.g73556 ⟨a73555, a73548, trivial⟩

theorem a73557 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1838.g73557 ⟨trivial, a73556, trivial⟩

theorem a73558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1838.g73558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73559 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1838.g73559 ⟨a73558, trivial, trivial⟩

theorem a73560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1839.g73560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block1839.g73561 ⟨a73560, trivial, trivial⟩

theorem a73562 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73562 ⟨trivial, a73561, trivial⟩

theorem a73563 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1839.g73563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73564 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1839.g73564 ⟨a73563, a73562, a73559, trivial⟩

theorem a73565 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1839.g73565 ⟨trivial, trivial, trivial⟩

theorem a73566 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block1839.g73566 ⟨trivial, trivial, a73565, trivial⟩

theorem a73567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1839.g73567 ⟨trivial, trivial, trivial⟩

theorem a73568 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1839.g73568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73569 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1839.g73569 ⟨a73568, a73567, trivial⟩

theorem a73570 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73570 ⟨trivial, a73569, trivial⟩

theorem a73571 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1839.g73571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73572 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1839.g73572 ⟨a73571, a73570, trivial, trivial⟩

theorem a73573 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1839.g73573 ⟨trivial, trivial, trivial⟩

theorem a73574 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block1839.g73574 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block1839.g73575 ⟨a73574, a73573, trivial, trivial⟩

theorem a73576 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73576 ⟨trivial, a73575, trivial⟩

theorem a73577 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block1839.g73577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a73578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1839.g73578 ⟨a73577, a73576, a73572, trivial⟩

theorem a73579 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73579 ⟨trivial, a73578, trivial⟩

theorem a73580 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1839.g73580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73581 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block1839.g73581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a73582 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73582 ⟨trivial, a73581, trivial⟩

theorem a73583 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block1839.g73583 ⟨trivial, a73582, trivial, trivial, trivial, trivial, trivial, a73580, trivial⟩

theorem a73584 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block1839.g73584 ⟨a73583, a73579, a73566, trivial, trivial, a73564, trivial⟩

theorem a73585 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1839.g73585 ⟨a73584, a73557, a73529, trivial⟩

theorem a73586 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1839.g73586 ⟨trivial, trivial, trivial, trivial⟩

theorem a73587 : GoodAt (mkPar 12 5) tab12 [1, 1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73587 ⟨trivial, a73586, trivial⟩

theorem a73588 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block1839.g73588 ⟨a73587, a73585, trivial⟩

theorem a73589 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1839.g73589 ⟨trivial, trivial, trivial, trivial⟩

theorem a73590 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block1839.g73590 ⟨trivial, trivial, trivial, trivial⟩

theorem a73591 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73591 ⟨trivial, a73590, trivial⟩

theorem a73592 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block1839.g73592 ⟨trivial, a73591, a73589, trivial⟩

theorem a73593 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block1839.g73593 ⟨a73592, a73588, a73504, trivial⟩

theorem a73594 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block1839.g73594 ⟨trivial, trivial, trivial⟩

theorem a73595 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1839.g73595 ⟨trivial, a73594, trivial, trivial, trivial⟩

theorem a73596 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block1839.g73596 ⟨trivial, a73595, trivial⟩

theorem a73597 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1839.g73597 ⟨a73596, trivial⟩

theorem a73598 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block1839.g73598 ⟨trivial, a73597, trivial, trivial, trivial⟩

theorem a73599 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 6, 5, 2, 0, 2, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block1839.g73599 ⟨a73598, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
