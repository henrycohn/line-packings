module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0636
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0637
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0638
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0639
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0158

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a25440 : GoodAt (mkPar 10 4) tab10 [3, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0636.g25440 ⟨a25439, a25429, trivial⟩

theorem a25441 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25441 ⟨trivial, trivial, trivial, trivial⟩

theorem a25442 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0636.g25442 ⟨trivial, trivial, a25441, trivial⟩

theorem a25443 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25443 ⟨trivial, trivial, trivial, trivial⟩

theorem a25444 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25444 ⟨trivial, a25443, trivial⟩

theorem a25445 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0636.g25445 ⟨trivial, a25444, a25442, trivial⟩

theorem a25446 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25446 ⟨trivial, trivial, trivial⟩

theorem a25447 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0636.g25447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25448 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0636.g25448 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25449 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0636.g25449 ⟨trivial, trivial, trivial, a25448, trivial⟩

theorem a25450 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25450 ⟨trivial, a25449, trivial⟩

theorem a25451 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25451 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25452 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 5 Block0636.g25452 ⟨a25451, a25450, trivial, a25447, trivial, trivial⟩

theorem a25453 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0636.g25453 ⟨a25452, a25446, a25445, trivial⟩

theorem a25454 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25454 ⟨trivial, trivial, trivial⟩

theorem a25455 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25455 ⟨trivial, a25454, trivial⟩

theorem a25456 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0636.g25456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25457 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0636.g25457 ⟨a25456, a25455, trivial, trivial⟩

theorem a25458 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25458 ⟨trivial, trivial, trivial, trivial⟩

theorem a25459 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0636.g25459 ⟨a25458, trivial, a25457, trivial⟩

theorem a25460 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0636.g25460 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25461 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0636.g25461 ⟨trivial, trivial, a25460, trivial⟩

theorem a25462 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25462 ⟨trivial, trivial, trivial⟩

theorem a25463 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0636.g25463 ⟨trivial, a25462, a25461, trivial⟩

theorem a25464 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0636.g25464 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25465 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0636.g25465 ⟨a25464, trivial, trivial, trivial, trivial⟩

theorem a25466 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25466 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25467 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0636.g25467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25468 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0636.g25468 ⟨a25467, trivial, trivial, a25466, trivial⟩

theorem a25469 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25469 ⟨trivial, a25468, trivial⟩

theorem a25470 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0636.g25470 ⟨trivial, a25469, a25465, trivial⟩

theorem a25471 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25472 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25472 ⟨trivial, trivial, trivial, trivial⟩

theorem a25473 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25473 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25474 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25474 ⟨trivial, a25473, trivial⟩

theorem a25475 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0636.g25475 ⟨trivial, a25474, trivial, trivial⟩

theorem a25476 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0636.g25476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25477 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25477 ⟨trivial, a25476, trivial⟩

theorem a25478 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0636.g25478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25479 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 14 Block0636.g25479 ⟨a25478, a25477, a25475, a25472, trivial, trivial, trivial, a25471, trivial⟩

theorem a25480 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0637.g25480 ⟨a25479, a25470, a25463, trivial, trivial⟩

theorem a25481 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25482 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25482 ⟨trivial, a25481, trivial⟩

theorem a25483 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0637.g25483 ⟨a25482, a25480, trivial⟩

theorem a25484 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25485 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0637.g25485 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25486 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0637.g25486 ⟨a25485, a25484, trivial, trivial, trivial⟩

theorem a25487 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25487 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25488 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25489 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0637.g25489 ⟨trivial, trivial, a25488, trivial⟩

theorem a25490 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25490 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25491 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25491 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25492 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25492 ⟨trivial, a25491, trivial⟩

theorem a25493 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0637.g25493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25494 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 3 Block0637.g25494 ⟨a25493, a25492, a25490, trivial, trivial, trivial⟩

theorem a25495 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25495 ⟨trivial, a25494, trivial⟩

theorem a25496 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25497 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 2 Block0637.g25497 ⟨a25496, a25495, a25489, a25487, trivial, a25486, trivial⟩

theorem a25498 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block0637.g25498 ⟨a25497, a25483, a25459, a25453, trivial⟩

theorem a25499 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25499 ⟨trivial, trivial, trivial, trivial⟩

theorem a25500 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25500 ⟨trivial, a25499, trivial⟩

theorem a25501 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0637.g25501 ⟨trivial, trivial, a25500, trivial⟩

theorem a25502 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25502 ⟨trivial, trivial, trivial, trivial⟩

theorem a25503 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25503 ⟨trivial, a25502, trivial⟩

theorem a25504 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25504 ⟨trivial, a25503, trivial⟩

theorem a25505 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 9 Block0637.g25505 ⟨trivial, a25504, a25501, trivial, trivial⟩

theorem a25506 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25506 ⟨trivial, trivial, trivial, trivial⟩

theorem a25507 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25507 ⟨trivial, a25506, trivial⟩

theorem a25508 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0637.g25508 ⟨trivial, a25507, trivial, trivial⟩

theorem a25509 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25510 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0637.g25510 ⟨a25509, a25508, trivial, trivial⟩

theorem a25511 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25511 ⟨trivial, trivial, trivial, trivial⟩

theorem a25512 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0637.g25512 ⟨a25511, trivial⟩

theorem a25513 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25514 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block0637.g25514 ⟨trivial, trivial, trivial, trivial, trivial, a25513, trivial⟩

theorem a25515 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0637.g25515 ⟨a25514, a25512, a25510, trivial⟩

theorem a25516 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25516 ⟨trivial, trivial, trivial, trivial⟩

theorem a25517 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25517 ⟨trivial, a25516, trivial⟩

theorem a25518 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0637.g25518 ⟨a25517, trivial⟩

theorem a25519 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25519 ⟨trivial, trivial, trivial, trivial⟩

theorem a25520 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25520 ⟨trivial, trivial, trivial, trivial⟩

theorem a25521 : GoodAt (mkPar 10 4) tab10 [1, 2, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25521 ⟨trivial, a25520, trivial⟩

theorem a25522 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0638.g25522 ⟨trivial, a25521, a25519, trivial⟩

theorem a25523 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0638.g25523 ⟨a25522, a25518, a25515, trivial⟩

theorem a25524 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25524 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25525 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0638.g25525 ⟨trivial, trivial, a25524, trivial⟩

theorem a25526 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25526 ⟨trivial, trivial, trivial, trivial⟩

theorem a25527 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25527 ⟨trivial, a25526, trivial⟩

theorem a25528 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25529 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0638.g25529 ⟨a25528, a25527, a25525, trivial, trivial⟩

theorem a25530 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0638.g25530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25531 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0638.g25531 ⟨a25530, trivial, trivial, trivial, trivial⟩

theorem a25532 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25532 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25533 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25533 ⟨trivial, trivial, trivial, trivial⟩

theorem a25534 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25534 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25535 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0638.g25535 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25534, trivial⟩

theorem a25536 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0638.g25536 ⟨a25535, a25533, trivial, a25532, trivial⟩

theorem a25537 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25537 ⟨trivial, a25536, trivial⟩

theorem a25538 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25538 ⟨trivial, trivial, trivial, trivial⟩

theorem a25539 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0638.g25539 ⟨a25538, a25537, a25531, trivial⟩

theorem a25540 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25540 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25541 : GoodAt (mkPar 10 4) tab10 [3, 0, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0638.g25541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25542 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0638.g25542 ⟨a25541, a25540, trivial, trivial, trivial⟩

theorem a25543 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25543 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25544 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25544 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25545 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25546 : GoodAt (mkPar 10 4) tab10 [1, 4, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25546 ⟨trivial, a25545, trivial⟩

theorem a25547 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0638.g25547 ⟨trivial, a25546, a25544, trivial⟩

theorem a25548 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25549 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25549 ⟨trivial, a25548, trivial⟩

theorem a25550 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0638.g25550 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25551 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 6 Block0638.g25551 ⟨a25550, a25549, a25547, a25543, trivial, trivial, a25542, trivial⟩

theorem a25552 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0638.g25552 ⟨a25551, a25539, a25529, trivial, trivial⟩

theorem a25553 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25553 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25554 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25554 ⟨trivial, a25553, trivial⟩

theorem a25555 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25555 ⟨trivial, a25554, trivial⟩

theorem a25556 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0638.g25556 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25557 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0638.g25557 ⟨a25556, trivial, trivial, trivial, trivial⟩

theorem a25558 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25558 ⟨a25557, trivial⟩

theorem a25559 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25560 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block0639.g25560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a25559, trivial⟩

theorem a25561 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0639.g25561 ⟨a25560, a25558, a25555, trivial, trivial⟩

theorem a25562 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25563 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25563 ⟨trivial, a25562, trivial⟩

theorem a25564 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25564 ⟨trivial, a25563, trivial⟩

theorem a25565 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25566 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0639.g25566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25567 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0639.g25567 ⟨a25566, trivial, trivial, a25565, trivial⟩

theorem a25568 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25568 ⟨trivial, a25567, trivial⟩

theorem a25569 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25569 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25570 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25570 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25571 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25571 ⟨trivial, a25570, trivial⟩

theorem a25572 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0639.g25572 ⟨trivial, a25571, trivial, trivial, trivial, trivial, a25569, trivial⟩

theorem a25573 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0639.g25573 ⟨a25572, a25568, a25564, trivial, trivial⟩

theorem a25574 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25574 ⟨trivial, a25573, trivial⟩

theorem a25575 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0639.g25575 ⟨trivial, trivial, trivial, trivial⟩

theorem a25576 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0639.g25576 ⟨a25575, a25574, a25561, trivial⟩

theorem a25577 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0639.g25577 ⟨trivial, trivial, trivial, trivial⟩

theorem a25578 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0639.g25578 ⟨trivial, trivial, a25577, trivial⟩

theorem a25579 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0639.g25579 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25580 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block0639.g25580 ⟨a25579, trivial, trivial, trivial, trivial⟩

theorem a25581 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25581 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25582 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0639.g25582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25583 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0639.g25583 ⟨a25582, trivial, trivial, a25581, trivial⟩

theorem a25584 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25584 ⟨trivial, a25583, trivial⟩

theorem a25585 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block0639.g25585 ⟨trivial, a25584, a25580, trivial⟩

theorem a25586 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25586 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25587 : GoodAt (mkPar 10 4) tab10 [0, 1, 5, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25587 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25588 : GoodAt (mkPar 10 4) tab10 [1, 5, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25588 ⟨trivial, a25587, trivial⟩

theorem a25589 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block0639.g25589 ⟨trivial, a25588, trivial, trivial⟩

theorem a25590 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25591 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0639.g25591 ⟨a25590, trivial⟩

theorem a25592 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0639.g25592 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25593 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 8 30 Block0639.g25593 ⟨a25592, a25591, a25589, trivial, trivial, trivial, trivial, a25586, trivial⟩

theorem a25594 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0639.g25594 ⟨a25593, a25585, a25578, trivial, trivial⟩

theorem a25595 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25595 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25596 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25596 ⟨trivial, a25595, trivial⟩

theorem a25597 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0639.g25597 ⟨a25596, a25594, trivial⟩

theorem a25598 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25599 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 3, 0, 3, 0, 4, 5, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25599 ⟨trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
