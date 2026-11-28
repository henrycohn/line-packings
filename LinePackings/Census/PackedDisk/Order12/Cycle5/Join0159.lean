module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0636
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0637
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0638
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0639
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0155
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0156
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0157
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0158

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a25440 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0636.g25440 ⟨trivial, trivial, trivial, trivial⟩

theorem a25441 : GoodAt (mkPar 12 5) tab12 [0, 5, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0636.g25441 ⟨trivial, trivial, a25440, trivial⟩

theorem a25442 : GoodAt (mkPar 12 5) tab12 [5, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0636.g25442 ⟨trivial, trivial, a25441, trivial⟩

theorem a25443 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0636.g25443 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25444 : GoodAt (mkPar 12 5) tab12 [0, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0636.g25444 ⟨trivial, trivial, trivial, a25443, trivial⟩

theorem a25445 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0636.g25445 ⟨trivial, trivial, trivial, trivial⟩

theorem a25446 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25446 ⟨trivial, a25445, trivial⟩

theorem a25447 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0636.g25447 ⟨trivial, a25446, trivial, trivial, trivial, trivial⟩

theorem a25448 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0636.g25448 ⟨trivial, trivial, trivial, trivial⟩

theorem a25449 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0636.g25449 ⟨trivial, trivial, trivial, trivial⟩

theorem a25450 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25450 ⟨trivial, a25449, trivial⟩

theorem a25451 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 19 Block0636.g25451 ⟨trivial, a25450, a25448, trivial, trivial, trivial⟩

theorem a25452 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25452 ⟨trivial, a25451, trivial⟩

theorem a25453 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0636.g25453 ⟨trivial, a25452, trivial, a25447, trivial⟩

theorem a25454 : GoodAt (mkPar 12 5) tab12 [1, 6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25454 ⟨trivial, a25453, trivial⟩

theorem a25455 : GoodAt (mkPar 12 5) tab12 [6, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0636.g25455 ⟨trivial, a25454, a25444, trivial⟩

theorem a25456 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0636.g25456 ⟨trivial, trivial, trivial⟩

theorem a25457 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25457 ⟨trivial, a25456, trivial⟩

theorem a25458 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0636.g25458 ⟨trivial, a25457, trivial, trivial, trivial⟩

theorem a25459 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0636.g25459 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25460 : GoodAt (mkPar 12 5) tab12 [3, 0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25460 ⟨trivial, a25459, trivial⟩

theorem a25461 : GoodAt (mkPar 12 5) tab12 [0, 7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 22 Block0636.g25461 ⟨trivial, a25460, trivial, trivial, a25458, trivial⟩

theorem a25462 : GoodAt (mkPar 12 5) tab12 [7, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25462 ⟨trivial, a25461, trivial⟩

theorem a25463 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0636.g25463 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25464 : GoodAt (mkPar 12 5) tab12 [0, 1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0636.g25464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25465 : GoodAt (mkPar 12 5) tab12 [1, 6, 8, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0636.g25465 ⟨a25464, trivial⟩

theorem a25466 : GoodAt (mkPar 12 5) tab12 [6, 8, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0636.g25466 ⟨a25465, trivial, trivial⟩

theorem a25467 : GoodAt (mkPar 12 5) tab12 [8, 7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0636.g25467 ⟨trivial, a25466, trivial, trivial, trivial, trivial, trivial, a25463, trivial⟩

theorem a25468 : GoodAt (mkPar 12 5) tab12 [7, 5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0636.g25468 ⟨a25467, a25462, a25455, a25442, trivial, trivial, trivial, trivial, a25439, trivial⟩

theorem a25469 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 14 Block0636.g25469 ⟨a25468, a25429, a25408, a25366, trivial, trivial, trivial, a25357, trivial⟩

theorem a25470 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0636.g25470 ⟨a25469, a25323, a25255, trivial, trivial, a25177, trivial⟩

theorem a25471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0636.g25471 ⟨a25470, a25079, a24941, trivial⟩

theorem a25472 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0636.g25472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25473 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0636.g25473 ⟨a25472, trivial, trivial⟩

theorem a25474 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0636.g25474 ⟨trivial, a25473, trivial⟩

theorem a25475 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0636.g25475 ⟨trivial, a25474, trivial, trivial⟩

theorem a25476 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0636.g25476 ⟨trivial, trivial, trivial, trivial⟩

theorem a25477 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0636.g25477 ⟨a25476, trivial⟩

theorem a25478 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0636.g25478 ⟨trivial, a25477, trivial, trivial⟩

theorem a25479 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 55 Block0636.g25479 ⟨trivial, trivial, a25478, trivial, trivial, trivial, trivial⟩

theorem a25480 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0637.g25480 ⟨a25479, a25475, trivial, trivial⟩

theorem a25481 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0637.g25481 ⟨a25480, trivial, trivial⟩

theorem a25482 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0637.g25482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25483 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0637.g25483 ⟨a25482, trivial, trivial, trivial, trivial, trivial⟩

theorem a25484 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0637.g25484 ⟨a25483, a25481, trivial⟩

theorem a25485 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0637.g25485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25486 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0637.g25486 ⟨a25485, trivial, trivial⟩

theorem a25487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25487 ⟨trivial, a25486, trivial⟩

theorem a25488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0637.g25488 ⟨a25487, trivial⟩

theorem a25489 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0637.g25489 ⟨trivial, trivial, trivial, trivial⟩

theorem a25490 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0637.g25490 ⟨trivial, trivial, trivial, trivial⟩

theorem a25491 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25491 ⟨trivial, a25490, trivial⟩

theorem a25492 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25492 ⟨trivial, a25491, trivial⟩

theorem a25493 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0637.g25493 ⟨trivial, a25492, trivial, trivial⟩

theorem a25494 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0637.g25494 ⟨trivial, trivial, trivial, trivial⟩

theorem a25495 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0637.g25495 ⟨a25494, trivial⟩

theorem a25496 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0637.g25496 ⟨trivial, trivial, trivial, trivial⟩

theorem a25497 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 223 Block0637.g25497 ⟨trivial, trivial, a25496, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25498 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0637.g25498 ⟨a25497, a25495, a25493, trivial, trivial, a25489, trivial⟩

theorem a25499 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0637.g25499 ⟨a25498, a25488, a25484, trivial⟩

theorem a25500 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25500 ⟨trivial, a25499, trivial⟩

theorem a25501 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0637.g25501 ⟨a25500, a25471, trivial⟩

theorem a25502 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0637.g25502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25503 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0637.g25503 ⟨a25502, trivial, trivial⟩

theorem a25504 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0637.g25504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25505 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25505 ⟨trivial, a25504, trivial⟩

theorem a25506 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0637.g25506 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25507 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0637.g25507 ⟨a25506, a25505, trivial, trivial, trivial⟩

theorem a25508 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0637.g25508 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25509 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0637.g25509 ⟨a25508, a25507, trivial⟩

theorem a25510 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0637.g25510 ⟨a25509, trivial⟩

theorem a25511 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0637.g25511 ⟨trivial, a25510, trivial, a25503, trivial⟩

theorem a25512 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0637.g25512 ⟨trivial, trivial, trivial⟩

theorem a25513 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0637.g25513 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25514 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0637.g25514 ⟨a25513, a25512, trivial⟩

theorem a25515 : GoodAt (mkPar 12 5) tab12 [2, 1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0637.g25515 ⟨trivial, a25514, trivial⟩

theorem a25516 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0637.g25516 ⟨trivial, a25515, a25511, trivial, trivial⟩

theorem a25517 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0637.g25517 ⟨trivial, trivial, trivial⟩

theorem a25518 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0637.g25518 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25519 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0637.g25519 ⟨trivial, trivial, trivial, trivial⟩

theorem a25520 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0638.g25520 ⟨a25519, trivial⟩

theorem a25521 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0638.g25521 ⟨trivial, trivial, trivial, trivial⟩

theorem a25522 : GoodAt (mkPar 12 5) tab12 [3, 3, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0638.g25522 ⟨a25521, trivial⟩

theorem a25523 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 21 Block0638.g25523 ⟨trivial, a25522, trivial, a25520, trivial, trivial⟩

theorem a25524 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 4, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0638.g25524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25525 : GoodAt (mkPar 12 5) tab12 [0, 2, 4, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25525 ⟨trivial, a25524, trivial⟩

theorem a25526 : GoodAt (mkPar 12 5) tab12 [2, 4, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0638.g25526 ⟨a25525, trivial⟩

theorem a25527 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0638.g25527 ⟨trivial, a25526, trivial, trivial, trivial⟩

theorem a25528 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0638.g25528 ⟨trivial, trivial, trivial, trivial⟩

theorem a25529 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25529 ⟨trivial, a25528, trivial⟩

theorem a25530 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25530 ⟨trivial, a25529, trivial⟩

theorem a25531 : GoodAt (mkPar 12 5) tab12 [6, 2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0638.g25531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25532 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0638.g25532 ⟨a25531, a25530, a25527, a25523, a25518, trivial, a25517, trivial⟩

theorem a25533 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0638.g25533 ⟨a25532, a25516, trivial, trivial⟩

theorem a25534 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0638.g25534 ⟨a25533, trivial, trivial⟩

theorem a25535 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0638.g25535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0638.g25536 ⟨a25535, trivial, trivial⟩

theorem a25537 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 3, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0638.g25537 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25538 : GoodAt (mkPar 12 5) tab12 [0, 2, 3, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0638.g25538 ⟨a25537, trivial, trivial⟩

theorem a25539 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25539 ⟨trivial, a25538, trivial⟩

theorem a25540 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0638.g25540 ⟨trivial, a25539, trivial, trivial, trivial⟩

theorem a25541 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0638.g25541 ⟨trivial, trivial, trivial⟩

theorem a25542 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25542 ⟨trivial, a25541, trivial⟩

theorem a25543 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0638.g25543 ⟨trivial, a25542, trivial, trivial, trivial, trivial, trivial⟩

theorem a25544 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0638.g25544 ⟨a25543, trivial, trivial⟩

theorem a25545 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25545 ⟨trivial, a25544, trivial⟩

theorem a25546 : GoodAt (mkPar 12 5) tab12 [1, 3, 5, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0638.g25546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25547 : GoodAt (mkPar 12 5) tab12 [3, 5, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0638.g25547 ⟨trivial, trivial, trivial, a25546, trivial, trivial⟩

theorem a25548 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0638.g25548 ⟨trivial, trivial, trivial, trivial⟩

theorem a25549 : GoodAt (mkPar 12 5) tab12 [6, 5, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25549 ⟨trivial, a25548, trivial⟩

theorem a25550 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 8 183 Block0638.g25550 ⟨trivial, a25549, trivial, trivial, a25547, trivial, trivial, trivial, trivial⟩

theorem a25551 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0638.g25551 ⟨a25550, a25545, a25540, trivial, trivial, a25536, trivial⟩

theorem a25552 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0638.g25552 ⟨a25551, a25534, trivial⟩

theorem a25553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0638.g25553 ⟨trivial, trivial, trivial⟩

theorem a25554 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0638.g25554 ⟨trivial, trivial, trivial⟩

theorem a25555 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25555 ⟨trivial, a25554, trivial⟩

theorem a25556 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0638.g25556 ⟨trivial, a25555, trivial⟩

theorem a25557 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0638.g25557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25558 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0638.g25558 ⟨a25557, a25556, trivial, trivial, a25553, trivial⟩

theorem a25559 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0638.g25559 ⟨a25558, trivial, trivial⟩

theorem a25560 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0639.g25560 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25561 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0639.g25561 ⟨a25560, a25559, trivial⟩

theorem a25562 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0639.g25562 ⟨trivial, trivial, trivial⟩

theorem a25563 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0639.g25563 ⟨trivial, trivial, trivial, trivial⟩

theorem a25564 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25564 ⟨trivial, a25563, trivial⟩

theorem a25565 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0639.g25565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25566 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25566 ⟨trivial, a25565, trivial⟩

theorem a25567 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25567 ⟨trivial, a25566, trivial⟩

theorem a25568 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25568 ⟨trivial, a25567, trivial⟩

theorem a25569 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0639.g25569 ⟨trivial, trivial, trivial, trivial⟩

theorem a25570 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25570 ⟨trivial, a25569, trivial⟩

theorem a25571 : GoodAt (mkPar 12 5) tab12 [4, 4, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25571 ⟨trivial, a25570, trivial⟩

theorem a25572 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0639.g25572 ⟨trivial, trivial, a25571, trivial, trivial, trivial, trivial, trivial⟩

theorem a25573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0639.g25573 ⟨a25572, a25568, trivial, trivial, a25564, trivial⟩

theorem a25574 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0639.g25574 ⟨a25573, trivial, trivial⟩

theorem a25575 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0639.g25575 ⟨trivial, trivial, trivial, trivial⟩

theorem a25576 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0639.g25576 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25577 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0639.g25577 ⟨a25576, trivial, trivial, trivial, a25575, trivial⟩

theorem a25578 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0639.g25578 ⟨a25577, a25574, trivial⟩

theorem a25579 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25579 ⟨trivial, a25578, trivial⟩

theorem a25580 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0639.g25580 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25581 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0639.g25581 ⟨a25580, a25579, a25562, a25561, trivial⟩

theorem a25582 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0639.g25582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25583 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0639.g25583 ⟨a25582, trivial, trivial, trivial⟩

theorem a25584 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25584 ⟨trivial, a25583, trivial⟩

theorem a25585 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0639.g25585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25586 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0639.g25586 ⟨a25585, a25584, trivial, trivial⟩

theorem a25587 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0639.g25587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25588 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0639.g25588 ⟨a25587, a25586, trivial⟩

theorem a25589 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0639.g25589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25590 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25590 ⟨trivial, a25589, trivial⟩

theorem a25591 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0639.g25591 ⟨trivial, trivial, trivial, trivial⟩

theorem a25592 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25592 ⟨trivial, a25591, trivial⟩

theorem a25593 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0639.g25593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25594 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0639.g25594 ⟨a25593, a25592, trivial, trivial, trivial⟩

theorem a25595 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0639.g25595 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25596 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0639.g25596 ⟨a25595, a25594, trivial⟩

theorem a25597 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0639.g25597 ⟨trivial, a25596, trivial⟩

theorem a25598 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0639.g25598 ⟨trivial, a25597, trivial, a25590, trivial⟩

theorem a25599 : GoodAt (mkPar 12 5) tab12 [2, 3, 1, 0, 0, 2, 0, 3, 0, 4, 3, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0639.g25599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
