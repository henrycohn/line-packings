module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1560
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1561
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1562
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block1563
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0389

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a62400 : GoodAt (mkPar 12 5) tab12 [0, 3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1560.g62400 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62401 : GoodAt (mkPar 12 5) tab12 [3, 4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1560.g62401 ⟨a62400, trivial⟩

theorem a62402 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1560.g62402 ⟨trivial, a62401, trivial, trivial, trivial, trivial⟩

theorem a62403 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1560.g62403 ⟨a62402, a62399, trivial, trivial, trivial, trivial⟩

theorem a62404 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1560.g62404 ⟨a62403, a62397, trivial, trivial⟩

theorem a62405 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1560.g62405 ⟨a62404, trivial, trivial⟩

theorem a62406 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1560.g62406 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62407 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1560.g62407 ⟨a62406, trivial, trivial⟩

theorem a62408 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1560.g62408 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62409 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62409 ⟨trivial, a62408, trivial⟩

theorem a62410 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1560.g62410 ⟨trivial, a62409, trivial, trivial, trivial, trivial⟩

theorem a62411 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1560.g62411 ⟨a62410, trivial, trivial, a62407, trivial⟩

theorem a62412 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1560.g62412 ⟨a62411, a62405, trivial⟩

theorem a62413 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1560.g62413 ⟨trivial, trivial, trivial⟩

theorem a62414 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62414 ⟨trivial, a62413, trivial⟩

theorem a62415 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62415 ⟨trivial, a62414, trivial⟩

theorem a62416 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62416 ⟨trivial, a62415, trivial⟩

theorem a62417 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1560.g62417 ⟨trivial, trivial, trivial⟩

theorem a62418 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62418 ⟨trivial, a62417, trivial⟩

theorem a62419 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 255 Block1560.g62419 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62420 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 14 Block1560.g62420 ⟨a62419, a62418, trivial, trivial, trivial, a62416, trivial⟩

theorem a62421 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1560.g62421 ⟨a62420, trivial, trivial⟩

theorem a62422 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1560.g62422 ⟨trivial, trivial, trivial, trivial⟩

theorem a62423 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 62 Block1560.g62423 ⟨trivial, trivial, trivial, trivial, trivial, a62422, trivial⟩

theorem a62424 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1560.g62424 ⟨a62423, trivial, a62421, trivial⟩

theorem a62425 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1560.g62425 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62426 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1560.g62426 ⟨a62425, trivial, trivial⟩

theorem a62427 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1560.g62427 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62428 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1560.g62428 ⟨a62427, a62426, trivial⟩

theorem a62429 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62429 ⟨trivial, a62428, trivial⟩

theorem a62430 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1560.g62430 ⟨trivial, trivial, trivial⟩

theorem a62431 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1560.g62431 ⟨trivial, trivial, trivial, trivial⟩

theorem a62432 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62432 ⟨trivial, a62431, trivial⟩

theorem a62433 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 46 Block1560.g62433 ⟨trivial, a62432, trivial, trivial, trivial, a62430, trivial⟩

theorem a62434 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1560.g62434 ⟨a62433, a62429, trivial, trivial⟩

theorem a62435 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1560.g62435 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62436 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1560.g62436 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62437 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1560.g62437 ⟨trivial, a62436, trivial⟩

theorem a62438 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1560.g62438 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62439 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1560.g62439 ⟨a62438, a62437, trivial, trivial, a62435, trivial⟩

theorem a62440 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1561.g62440 ⟨a62439, a62434, trivial⟩

theorem a62441 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62441 ⟨trivial, a62440, trivial⟩

theorem a62442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1561.g62442 ⟨trivial, trivial, trivial⟩

theorem a62443 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62443 ⟨trivial, a62442, trivial⟩

theorem a62444 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1561.g62444 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62445 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1561.g62445 ⟨a62444, a62443, trivial, trivial⟩

theorem a62446 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1561.g62446 ⟨trivial, trivial, trivial⟩

theorem a62447 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1561.g62447 ⟨trivial, a62446, trivial, a62445, trivial⟩

theorem a62448 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1561.g62448 ⟨trivial, trivial, trivial⟩

theorem a62449 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62449 ⟨trivial, a62448, trivial⟩

theorem a62450 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 11 Block1561.g62450 ⟨trivial, a62449, trivial, trivial, trivial⟩

theorem a62451 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1561.g62451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62452 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62452 ⟨trivial, a62451, trivial⟩

theorem a62453 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1561.g62453 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62454 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1561.g62454 ⟨a62453, a62452, a62450, trivial⟩

theorem a62455 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62455 ⟨trivial, a62454, trivial⟩

theorem a62456 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1561.g62456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62457 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1561.g62457 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62458 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62458 ⟨trivial, a62457, trivial⟩

theorem a62459 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 8 190 Block1561.g62459 ⟨trivial, a62458, trivial, trivial, trivial, trivial, trivial, a62456, trivial⟩

theorem a62460 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 30 Block1561.g62460 ⟨a62459, a62455, trivial, trivial, trivial, trivial, a62447, trivial⟩

theorem a62461 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1561.g62461 ⟨a62460, a62441, trivial, trivial, a62424, trivial⟩

theorem a62462 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1561.g62462 ⟨a62461, a62412, trivial⟩

theorem a62463 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1561.g62463 ⟨trivial, trivial, trivial⟩

theorem a62464 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62464 ⟨trivial, a62463, trivial⟩

theorem a62465 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1561.g62465 ⟨trivial, a62464, trivial, trivial, trivial, trivial⟩

theorem a62466 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1561.g62466 ⟨a62465, trivial, trivial⟩

theorem a62467 : GoodAt (mkPar 12 5) tab12 [1, 1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62467 ⟨trivial, a62466, trivial⟩

theorem a62468 : GoodAt (mkPar 12 5) tab12 [1, 3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1561.g62468 ⟨a62467, a62462, trivial⟩

theorem a62469 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1561.g62469 ⟨a62468, a62390, trivial⟩

theorem a62470 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1561.g62470 ⟨trivial, trivial, trivial⟩

theorem a62471 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62471 ⟨trivial, a62470, trivial⟩

theorem a62472 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1561.g62472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62473 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1561.g62473 ⟨a62472, a62471, trivial, trivial, trivial, trivial⟩

theorem a62474 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1561.g62474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62475 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 126 Block1561.g62475 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a62474, trivial⟩

theorem a62476 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 2 Block1561.g62476 ⟨a62475, trivial, a62473, trivial⟩

theorem a62477 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1561.g62477 ⟨trivial, a62476, trivial⟩

theorem a62478 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1561.g62478 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62479 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1561.g62479 ⟨trivial, trivial, a62478, trivial⟩

theorem a62480 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1562.g62480 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62481 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 14 Block1562.g62481 ⟨trivial, trivial, trivial, a62480, trivial⟩

theorem a62482 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62482 ⟨trivial, a62481, trivial⟩

theorem a62483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1562.g62483 ⟨trivial, a62482, trivial, trivial, trivial, trivial, a62479, trivial⟩

theorem a62484 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 7 Block1562.g62484 ⟨a62483, a62477, trivial, trivial, trivial, trivial⟩

theorem a62485 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1562.g62485 ⟨a62484, trivial, trivial⟩

theorem a62486 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 127 Block1562.g62486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62487 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1562.g62487 ⟨a62486, trivial, trivial⟩

theorem a62488 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1562.g62488 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62489 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62489 ⟨trivial, a62488, trivial⟩

theorem a62490 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 95 Block1562.g62490 ⟨trivial, a62489, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 6 Block1562.g62491 ⟨a62490, trivial, trivial, a62487, trivial⟩

theorem a62492 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1562.g62492 ⟨a62491, a62485, trivial⟩

theorem a62493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1562.g62493 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62494 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1562.g62494 ⟨a62493, trivial, trivial⟩

theorem a62495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1562.g62495 ⟨trivial, trivial, a62494, trivial⟩

theorem a62496 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1562.g62496 ⟨trivial, trivial, trivial, trivial⟩

theorem a62497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62497 ⟨trivial, a62496, trivial⟩

theorem a62498 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1562.g62498 ⟨trivial, a62497, trivial, trivial⟩

theorem a62499 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62499 ⟨trivial, a62498, trivial⟩

theorem a62500 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62500 ⟨trivial, a62499, trivial⟩

theorem a62501 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 15 Block1562.g62501 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a62502 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1562.g62502 ⟨trivial, trivial, trivial, trivial⟩

theorem a62503 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62503 ⟨trivial, a62502, trivial⟩

theorem a62504 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 94 Block1562.g62504 ⟨trivial, a62503, trivial, trivial, trivial, trivial, a62501, trivial⟩

theorem a62505 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 6 Block1562.g62505 ⟨a62504, a62500, trivial, trivial, a62495, trivial⟩

theorem a62506 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1562.g62506 ⟨a62505, a62492, trivial⟩

theorem a62507 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1562.g62507 ⟨trivial, trivial, trivial⟩

theorem a62508 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62508 ⟨trivial, a62507, trivial⟩

theorem a62509 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1562.g62509 ⟨a62508, a62506, trivial⟩

theorem a62510 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1562.g62510 ⟨trivial, trivial, trivial, trivial⟩

theorem a62511 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62511 ⟨trivial, a62510, trivial⟩

theorem a62512 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 23 Block1562.g62512 ⟨trivial, a62511, trivial, trivial, trivial, trivial⟩

theorem a62513 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1562.g62513 ⟨a62512, trivial, trivial⟩

theorem a62514 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62514 ⟨trivial, a62513, trivial⟩

theorem a62515 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1562.g62515 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62516 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1562.g62516 ⟨a62515, a62514, trivial⟩

theorem a62517 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1562.g62517 ⟨trivial, trivial, trivial, trivial⟩

theorem a62518 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1562.g62518 ⟨trivial, a62517, trivial⟩

theorem a62519 : GoodAt (mkPar 12 5) tab12 [1, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1562.g62519 ⟨a62518, trivial⟩

theorem a62520 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1563.g62520 ⟨trivial, trivial, trivial, trivial⟩

theorem a62521 : GoodAt (mkPar 12 5) tab12 [0, 2, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62521 ⟨trivial, a62520, trivial⟩

theorem a62522 : GoodAt (mkPar 12 5) tab12 [2, 2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1563.g62522 ⟨a62521, trivial⟩

theorem a62523 : GoodAt (mkPar 12 5) tab12 [2, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 9 Block1563.g62523 ⟨trivial, a62522, a62519, trivial, trivial⟩

theorem a62524 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1563.g62524 ⟨trivial, trivial, trivial⟩

theorem a62525 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62525 ⟨trivial, a62524, trivial⟩

theorem a62526 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1563.g62526 ⟨trivial, trivial, a62525, trivial⟩

theorem a62527 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1563.g62527 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62528 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 6 Block1563.g62528 ⟨trivial, trivial, a62527, trivial⟩

theorem a62529 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62529 ⟨trivial, a62528, trivial⟩

theorem a62530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1563.g62530 ⟨trivial, a62529, trivial, trivial, trivial, trivial, trivial⟩

theorem a62531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1563.g62531 ⟨a62530, trivial, trivial⟩

theorem a62532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 5 31 Block1563.g62532 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62533 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 0 Block1563.g62533 ⟨a62532, a62531, trivial⟩

theorem a62534 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1563.g62534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62535 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1563.g62535 ⟨a62534, trivial, trivial⟩

theorem a62536 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62536 ⟨trivial, a62535, trivial⟩

theorem a62537 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62537 ⟨trivial, a62536, trivial⟩

theorem a62538 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1563.g62538 ⟨trivial, trivial, trivial, trivial⟩

theorem a62539 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62539 ⟨trivial, a62538, trivial⟩

theorem a62540 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 47 Block1563.g62540 ⟨trivial, a62539, trivial, trivial, trivial, trivial, trivial⟩

theorem a62541 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 0 Block1563.g62541 ⟨a62540, a62537, a62533, trivial⟩

theorem a62542 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62542 ⟨trivial, a62541, trivial⟩

theorem a62543 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1563.g62543 ⟨trivial, trivial, trivial, trivial⟩

theorem a62544 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1563.g62544 ⟨trivial, trivial, trivial, trivial⟩

theorem a62545 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1563.g62545 ⟨a62544, trivial⟩

theorem a62546 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 3 Block1563.g62546 ⟨trivial, trivial, trivial⟩

theorem a62547 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1563.g62547 ⟨trivial, a62546, trivial, trivial⟩

theorem a62548 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62548 ⟨trivial, a62547, trivial⟩

theorem a62549 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 5 Block1563.g62549 ⟨trivial, a62548, trivial, trivial⟩

theorem a62550 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 7 Block1563.g62550 ⟨trivial, trivial, trivial, trivial⟩

theorem a62551 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 2 Block1563.g62551 ⟨trivial, a62550, trivial⟩

theorem a62552 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 4 10 Block1563.g62552 ⟨trivial, a62551, trivial, a62549, trivial⟩

theorem a62553 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 1 0 Block1563.g62553 ⟨a62552, trivial⟩

theorem a62554 : GoodAt (mkPar 12 5) tab12 [5, 2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 7 78 Block1563.g62554 ⟨trivial, a62553, a62545, trivial, trivial, trivial, a62543, trivial⟩

theorem a62555 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 2 Block1563.g62555 ⟨a62554, a62542, a62526, a62523, trivial, a62516, trivial⟩

theorem a62556 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 1 Block1563.g62556 ⟨a62555, a62509, trivial, trivial⟩

theorem a62557 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 2 1 Block1563.g62557 ⟨a62556, trivial, trivial⟩

theorem a62558 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 6 63 Block1563.g62558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a62559 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 1, 0, 0, 4, 1, 0, 3, 1] :=
  good_split _ _ 300 _ 3 3 Block1563.g62559 ⟨a62558, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
