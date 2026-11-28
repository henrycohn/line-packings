module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0636
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0637
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0638
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0639
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0158

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a25440 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25440 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25441 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0636.g25441 ⟨a25440, a25439, trivial⟩

theorem a25442 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25442 ⟨trivial, trivial, trivial⟩

theorem a25443 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 30 Block0636.g25443 ⟨trivial, trivial, trivial, trivial, a25442, trivial⟩

theorem a25444 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0636.g25444 ⟨trivial, trivial, a25443, trivial⟩

theorem a25445 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25445 ⟨trivial, a25444, trivial⟩

theorem a25446 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25446 ⟨trivial, trivial, trivial, trivial⟩

theorem a25447 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 6, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0636.g25447 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25448 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0636.g25448 ⟨trivial, trivial, trivial, a25447, trivial⟩

theorem a25449 : GoodAt (mkPar 11 4) tab11 [6, 6, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25449 ⟨trivial, a25448, trivial⟩

theorem a25450 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0636.g25450 ⟨trivial, a25449, trivial, trivial, trivial, trivial, trivial, a25446, trivial⟩

theorem a25451 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0636.g25451 ⟨a25450, a25445, trivial, trivial, trivial, trivial, a25441, trivial⟩

theorem a25452 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0636.g25452 ⟨a25451, a25436, trivial, trivial⟩

theorem a25453 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25453 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25454 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0636.g25454 ⟨a25453, trivial, trivial, trivial⟩

theorem a25455 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25455 ⟨trivial, a25454, trivial⟩

theorem a25456 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25456 ⟨trivial, a25455, trivial⟩

theorem a25457 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25457 ⟨trivial, a25456, trivial⟩

theorem a25458 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25458 ⟨trivial, trivial, trivial, trivial⟩

theorem a25459 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25459 ⟨trivial, trivial, trivial⟩

theorem a25460 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0636.g25460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25461 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 14 Block0636.g25461 ⟨a25460, trivial, trivial, trivial, a25459, trivial⟩

theorem a25462 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25462 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25463 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0636.g25463 ⟨a25462, a25461, trivial⟩

theorem a25464 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25464 ⟨trivial, a25463, trivial⟩

theorem a25465 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0636.g25465 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25466 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25466 ⟨trivial, a25465, trivial⟩

theorem a25467 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0636.g25467 ⟨trivial, trivial, trivial, trivial⟩

theorem a25468 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25468 ⟨trivial, a25467, trivial⟩

theorem a25469 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0636.g25469 ⟨trivial, a25468, trivial, trivial, trivial, trivial, trivial, a25466, trivial⟩

theorem a25470 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 1 Block0636.g25470 ⟨a25469, a25464, a25458, trivial, trivial⟩

theorem a25471 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0636.g25471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25472 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25472 ⟨trivial, a25471, trivial⟩

theorem a25473 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25473 ⟨trivial, a25472, trivial⟩

theorem a25474 : GoodAt (mkPar 11 4) tab11 [3, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25474 ⟨trivial, a25473, trivial⟩

theorem a25475 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0636.g25475 ⟨trivial, trivial, trivial⟩

theorem a25476 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25476 ⟨trivial, a25475, trivial⟩

theorem a25477 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0636.g25477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25478 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0636.g25478 ⟨a25477, a25476, trivial, trivial, trivial⟩

theorem a25479 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0636.g25479 ⟨trivial, a25478, trivial⟩

theorem a25480 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25480 ⟨trivial, a25479, trivial⟩

theorem a25481 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25482 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25482 ⟨trivial, a25481, trivial⟩

theorem a25483 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25483 ⟨trivial, a25482, trivial⟩

theorem a25484 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0637.g25484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25485 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0637.g25485 ⟨a25484, a25483, trivial, trivial, trivial, trivial⟩

theorem a25486 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25486 ⟨trivial, a25485, trivial⟩

theorem a25487 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25488 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0637.g25488 ⟨trivial, trivial, a25487, trivial⟩

theorem a25489 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25489 ⟨trivial, a25488, trivial⟩

theorem a25490 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 23 Block0637.g25490 ⟨trivial, a25489, trivial, trivial, trivial, trivial⟩

theorem a25491 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25492 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25492 ⟨trivial, a25491, trivial⟩

theorem a25493 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25493 ⟨trivial, a25492, trivial⟩

theorem a25494 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25494 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25495 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25495 ⟨trivial, a25494, trivial⟩

theorem a25496 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25497 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 14 Block0637.g25497 ⟨a25496, a25495, a25493, trivial, trivial, trivial, a25490, trivial⟩

theorem a25498 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 6 Block0637.g25498 ⟨a25497, a25486, a25480, a25474, trivial, trivial, a25470, trivial⟩

theorem a25499 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 2 Block0637.g25499 ⟨a25498, a25457, trivial, a25452, trivial⟩

theorem a25500 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0637.g25500 ⟨a25499, a25433, trivial⟩

theorem a25501 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25502 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 3 Block0637.g25502 ⟨a25501, trivial, trivial, trivial⟩

theorem a25503 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 63 Block0637.g25503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25504 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 7 Block0637.g25504 ⟨a25503, trivial, trivial, trivial, trivial⟩

theorem a25505 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0637.g25505 ⟨a25504, a25502, trivial⟩

theorem a25506 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25506 ⟨trivial, a25505, trivial⟩

theorem a25507 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0637.g25507 ⟨a25506, a25500, trivial⟩

theorem a25508 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0637.g25508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25509 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 1 Block0637.g25509 ⟨a25508, trivial, trivial⟩

theorem a25510 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25510 ⟨trivial, trivial, trivial, trivial⟩

theorem a25511 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25511 ⟨trivial, a25510, trivial⟩

theorem a25512 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0637.g25512 ⟨a25511, trivial⟩

theorem a25513 : GoodAt (mkPar 11 4) tab11 [3, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0637.g25513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25514 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0637.g25514 ⟨a25513, trivial, trivial, a25512, trivial⟩

theorem a25515 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0637.g25515 ⟨a25514, a25509, trivial⟩

theorem a25516 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0637.g25516 ⟨trivial, trivial, trivial, trivial⟩

theorem a25517 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0637.g25517 ⟨a25516, trivial⟩

theorem a25518 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0637.g25518 ⟨trivial, a25517, trivial⟩

theorem a25519 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0637.g25519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25520 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25520 ⟨a25519, trivial⟩

theorem a25521 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25521 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25522 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25522 ⟨a25521, trivial⟩

theorem a25523 : GoodAt (mkPar 11 4) tab11 [4, 4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25523 ⟨trivial, a25522, trivial⟩

theorem a25524 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 46 Block0638.g25524 ⟨trivial, a25523, trivial, trivial, trivial, a25520, trivial⟩

theorem a25525 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 7 Block0638.g25525 ⟨a25524, a25518, trivial, trivial, trivial, trivial⟩

theorem a25526 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0638.g25526 ⟨a25525, a25515, trivial, trivial⟩

theorem a25527 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0638.g25527 ⟨trivial, trivial, trivial⟩

theorem a25528 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25528 ⟨trivial, a25527, trivial⟩

theorem a25529 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25529 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25530 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25530 ⟨a25529, trivial⟩

theorem a25531 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25531 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25532 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25532 ⟨a25531, trivial⟩

theorem a25533 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25533 ⟨trivial, a25532, trivial⟩

theorem a25534 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0638.g25534 ⟨trivial, a25533, trivial, trivial, trivial, trivial, a25530, trivial⟩

theorem a25535 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0638.g25535 ⟨a25534, a25528, trivial, trivial⟩

theorem a25536 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25536 ⟨trivial, trivial, trivial, trivial⟩

theorem a25537 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 1 0 Block0638.g25537 ⟨a25536, trivial⟩

theorem a25538 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25538 ⟨trivial, a25537, trivial⟩

theorem a25539 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0638.g25539 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25540 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0638.g25540 ⟨a25539, a25538, trivial, trivial, trivial⟩

theorem a25541 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25541 ⟨trivial, a25540, trivial⟩

theorem a25542 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25542 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25543 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25543 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25544 : GoodAt (mkPar 11 4) tab11 [5, 5, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25544 ⟨trivial, a25543, trivial⟩

theorem a25545 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0638.g25545 ⟨trivial, a25544, trivial, trivial, trivial, trivial, a25542, trivial⟩

theorem a25546 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 14 Block0638.g25546 ⟨a25545, a25541, trivial, trivial, trivial, a25535, trivial⟩

theorem a25547 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0638.g25547 ⟨a25546, a25526, trivial⟩

theorem a25548 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0638.g25548 ⟨trivial, trivial, trivial⟩

theorem a25549 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25549 ⟨trivial, a25548, trivial⟩

theorem a25550 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0638.g25550 ⟨trivial, trivial, trivial⟩

theorem a25551 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25551 ⟨trivial, trivial, trivial, trivial⟩

theorem a25552 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0638.g25552 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25553 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25553 ⟨trivial, a25552, trivial⟩

theorem a25554 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0638.g25554 ⟨trivial, a25553, trivial⟩

theorem a25555 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 14 Block0638.g25555 ⟨trivial, trivial, trivial, a25554, trivial⟩

theorem a25556 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0638.g25556 ⟨a25555, a25551, trivial⟩

theorem a25557 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 7 Block0638.g25557 ⟨trivial, trivial, trivial, trivial⟩

theorem a25558 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0638.g25558 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25559 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 6 Block0638.g25559 ⟨a25558, trivial, trivial, a25557, trivial⟩

theorem a25560 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25561 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 0 Block0639.g25561 ⟨a25560, a25559, trivial⟩

theorem a25562 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25562 ⟨trivial, a25561, trivial⟩

theorem a25563 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25563 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25564 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0639.g25564 ⟨trivial, trivial, a25563, trivial⟩

theorem a25565 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25565 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25566 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0639.g25566 ⟨trivial, trivial, a25565, trivial⟩

theorem a25567 : GoodAt (mkPar 11 4) tab11 [5, 5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25567 ⟨trivial, a25566, trivial⟩

theorem a25568 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 94 Block0639.g25568 ⟨trivial, a25567, trivial, trivial, trivial, trivial, a25564, trivial⟩

theorem a25569 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 6 15 Block0639.g25569 ⟨a25568, a25562, trivial, trivial, trivial, trivial, trivial⟩

theorem a25570 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0639.g25570 ⟨a25569, a25556, trivial, trivial⟩

theorem a25571 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0639.g25571 ⟨trivial, trivial, trivial⟩

theorem a25572 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25573 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25573 ⟨trivial, a25572, trivial⟩

theorem a25574 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25574 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25575 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25575 ⟨trivial, a25574, trivial⟩

theorem a25576 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25576 ⟨trivial, a25575, trivial⟩

theorem a25577 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 127 Block0639.g25577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25578 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 7 30 Block0639.g25578 ⟨a25577, a25576, trivial, trivial, trivial, trivial, a25573, trivial⟩

theorem a25579 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0639.g25579 ⟨a25578, a25571, trivial, trivial⟩

theorem a25580 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25580 ⟨trivial, a25579, trivial⟩

theorem a25581 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0639.g25581 ⟨trivial, trivial, trivial⟩

theorem a25582 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25583 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25583 ⟨trivial, a25582, trivial⟩

theorem a25584 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25584 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25585 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 6 Block0639.g25585 ⟨trivial, trivial, a25584, trivial⟩

theorem a25586 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25586 ⟨trivial, a25585, trivial⟩

theorem a25587 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 190 Block0639.g25587 ⟨trivial, a25586, trivial, trivial, trivial, trivial, trivial, a25583, trivial⟩

theorem a25588 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 3 1 Block0639.g25588 ⟨a25587, a25581, trivial, trivial⟩

theorem a25589 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 3 Block0639.g25589 ⟨trivial, trivial, trivial⟩

theorem a25590 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 15 Block0639.g25590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a25591 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25591 ⟨trivial, a25590, trivial⟩

theorem a25592 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25592 ⟨trivial, a25591, trivial⟩

theorem a25593 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 8 255 Block0639.g25593 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25594 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 3 Block0639.g25594 ⟨a25593, a25592, trivial, trivial, trivial⟩

theorem a25595 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25595 ⟨trivial, a25594, trivial⟩

theorem a25596 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 5 31 Block0639.g25596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a25597 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25597 ⟨trivial, a25596, trivial⟩

theorem a25598 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 2 2 Block0639.g25598 ⟨trivial, a25597, trivial⟩

theorem a25599 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 4, 2, 0, 1, 1, 0, 0, 4, 2, 1] :=
  good_split _ _ 300 _ 4 11 Block0639.g25599 ⟨trivial, a25598, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
