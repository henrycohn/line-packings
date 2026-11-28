module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2136
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2137
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2138
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2139
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0533

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a85440 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2136.g85440 ⟨trivial, a85439, trivial, trivial⟩

theorem a85441 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85441 ⟨trivial, trivial, trivial⟩

theorem a85442 : GoodAt (mkPar 12 5) tab12 [6, 7, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85442 ⟨trivial, trivial, trivial⟩

theorem a85443 : GoodAt (mkPar 12 5) tab12 [7, 4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2136.g85443 ⟨trivial, a85442, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85444 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 7 Block2136.g85444 ⟨a85443, a85441, a85440, a85435, a85434, trivial, trivial, trivial, trivial⟩

theorem a85445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2136.g85445 ⟨a85444, a85432, trivial, trivial, a85428, trivial⟩

theorem a85446 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2136.g85446 ⟨a85445, trivial, trivial⟩

theorem a85447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2136.g85447 ⟨trivial, trivial, trivial, trivial⟩

theorem a85448 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85448 ⟨trivial, trivial, trivial⟩

theorem a85449 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2136.g85449 ⟨a85448, trivial⟩

theorem a85450 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85450 ⟨trivial, trivial, trivial⟩

theorem a85451 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85451 ⟨trivial, a85450, trivial⟩

theorem a85452 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85452 ⟨trivial, a85451, trivial⟩

theorem a85453 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 447 Block2136.g85453 ⟨trivial, trivial, a85452, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85454 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2136.g85454 ⟨a85453, a85449, trivial, trivial, a85447, trivial⟩

theorem a85455 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2136.g85455 ⟨a85454, trivial, trivial⟩

theorem a85456 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85456 ⟨trivial, a85455, trivial⟩

theorem a85457 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85457 ⟨trivial, trivial, trivial⟩

theorem a85458 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85458 ⟨trivial, a85457, trivial⟩

theorem a85459 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85459 ⟨trivial, a85458, trivial⟩

theorem a85460 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2136.g85460 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85461 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2136.g85461 ⟨a85460, a85459, trivial, trivial⟩

theorem a85462 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2136.g85462 ⟨trivial, trivial, trivial, trivial⟩

theorem a85463 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85463 ⟨trivial, trivial, trivial⟩

theorem a85464 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85464 ⟨trivial, a85463, trivial⟩

theorem a85465 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85465 ⟨trivial, a85464, trivial⟩

theorem a85466 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2136.g85466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85467 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2136.g85467 ⟨a85466, a85465, trivial, trivial⟩

theorem a85468 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85468 ⟨trivial, a85467, trivial⟩

theorem a85469 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 9 511 Block2136.g85469 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85470 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2136.g85470 ⟨a85469, a85468, a85462, trivial, trivial, a85461, trivial⟩

theorem a85471 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2136.g85471 ⟨a85470, a85456, a85446, trivial⟩

theorem a85472 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2136.g85472 ⟨trivial, trivial, trivial⟩

theorem a85473 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2136.g85473 ⟨a85472, a85471, trivial⟩

theorem a85474 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2136.g85474 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85475 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2136.g85475 ⟨a85474, trivial, trivial⟩

theorem a85476 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2136.g85476 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85477 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2136.g85477 ⟨a85476, trivial, trivial⟩

theorem a85478 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2136.g85478 ⟨trivial, a85477, trivial⟩

theorem a85479 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2136.g85479 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85480 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2137.g85480 ⟨a85479, a85478, trivial, a85475, trivial⟩

theorem a85481 : GoodAt (mkPar 12 5) tab12 [3, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2137.g85481 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85482 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2137.g85482 ⟨trivial, trivial, trivial, trivial⟩

theorem a85483 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2137.g85483 ⟨trivial, trivial, a85482, trivial⟩

theorem a85484 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2137.g85484 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85485 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2137.g85485 ⟨trivial, trivial, a85484, trivial⟩

theorem a85486 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2137.g85486 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85487 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2137.g85487 ⟨a85486, a85485, trivial⟩

theorem a85488 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2137.g85488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85489 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2137.g85489 ⟨a85488, a85487, trivial⟩

theorem a85490 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85490 ⟨trivial, a85489, trivial⟩

theorem a85491 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2137.g85491 ⟨trivial, trivial, trivial, trivial⟩

theorem a85492 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85492 ⟨trivial, a85491, trivial⟩

theorem a85493 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2137.g85493 ⟨trivial, a85492, trivial, trivial, trivial, trivial, trivial⟩

theorem a85494 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2137.g85494 ⟨a85493, a85490, trivial, trivial⟩

theorem a85495 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2137.g85495 ⟨trivial, trivial, trivial, trivial⟩

theorem a85496 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85496 ⟨trivial, a85495, trivial⟩

theorem a85497 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85497 ⟨trivial, a85496, trivial⟩

theorem a85498 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85498 ⟨trivial, a85497, trivial⟩

theorem a85499 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2137.g85499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85500 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2137.g85500 ⟨a85499, a85498, trivial, trivial⟩

theorem a85501 : GoodAt (mkPar 12 5) tab12 [2, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85501 ⟨trivial, a85500, trivial⟩

theorem a85502 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2137.g85502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85503 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2137.g85503 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85504 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85504 ⟨trivial, a85503, trivial⟩

theorem a85505 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2137.g85505 ⟨trivial, a85504, trivial, trivial, trivial, trivial, a85502, trivial⟩

theorem a85506 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block2137.g85506 ⟨a85505, a85501, trivial, a85494, trivial⟩

theorem a85507 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85507 ⟨trivial, a85506, trivial⟩

theorem a85508 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2137.g85508 ⟨trivial, trivial, trivial, trivial⟩

theorem a85509 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85509 ⟨trivial, a85508, trivial⟩

theorem a85510 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85510 ⟨trivial, a85509, trivial⟩

theorem a85511 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85511 ⟨trivial, a85510, trivial⟩

theorem a85512 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2137.g85512 ⟨trivial, a85511, trivial, trivial⟩

theorem a85513 : GoodAt (mkPar 12 5) tab12 [0, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2137.g85513 ⟨trivial, trivial, trivial, trivial, a85512, trivial⟩

theorem a85514 : GoodAt (mkPar 12 5) tab12 [5, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2137.g85514 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85515 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2137.g85515 ⟨trivial, trivial, trivial, trivial⟩

theorem a85516 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85516 ⟨trivial, a85515, trivial⟩

theorem a85517 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85517 ⟨trivial, a85516, trivial⟩

theorem a85518 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2137.g85518 ⟨trivial, a85517, trivial⟩

theorem a85519 : GoodAt (mkPar 12 5) tab12 [0, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2137.g85519 ⟨trivial, a85518, trivial, trivial, trivial⟩

theorem a85520 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2138.g85520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85521 : GoodAt (mkPar 12 5) tab12 [3, 0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85521 ⟨trivial, a85520, trivial⟩

theorem a85522 : GoodAt (mkPar 12 5) tab12 [0, 8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2138.g85522 ⟨trivial, a85521, trivial, trivial, a85519, trivial⟩

theorem a85523 : GoodAt (mkPar 12 5) tab12 [8, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85523 ⟨trivial, a85522, trivial⟩

theorem a85524 : GoodAt (mkPar 12 5) tab12 [9, 7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 1023 Block2138.g85524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85525 : GoodAt (mkPar 12 5) tab12 [7, 3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 10 222 Block2138.g85525 ⟨a85524, a85523, trivial, trivial, a85514, trivial, trivial, trivial, trivial, a85513, trivial⟩

theorem a85526 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 22 Block2138.g85526 ⟨a85525, a85507, a85483, trivial, a85481, trivial, trivial, a85480, trivial⟩

theorem a85527 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 0 Block2138.g85527 ⟨a85526, a85473, a85423, a85417, trivial⟩

theorem a85528 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2138.g85528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85529 : GoodAt (mkPar 12 5) tab12 [0, 3, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2138.g85529 ⟨a85528, trivial⟩

theorem a85530 : GoodAt (mkPar 12 5) tab12 [3, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2138.g85530 ⟨a85529, trivial⟩

theorem a85531 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2138.g85531 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85532 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2138.g85532 ⟨a85531, trivial, trivial⟩

theorem a85533 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2138.g85533 ⟨trivial, trivial, a85532, trivial⟩

theorem a85534 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2138.g85534 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85535 : GoodAt (mkPar 12 5) tab12 [0, 1, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2138.g85535 ⟨a85534, trivial, trivial⟩

theorem a85536 : GoodAt (mkPar 12 5) tab12 [1, 4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85536 ⟨trivial, a85535, trivial⟩

theorem a85537 : GoodAt (mkPar 12 5) tab12 [4, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2138.g85537 ⟨trivial, a85536, a85533, trivial⟩

theorem a85538 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2138.g85538 ⟨trivial, trivial, trivial⟩

theorem a85539 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85539 ⟨trivial, a85538, trivial⟩

theorem a85540 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2138.g85540 ⟨trivial, a85539, trivial, trivial, trivial⟩

theorem a85541 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2138.g85541 ⟨a85540, trivial, trivial⟩

theorem a85542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2138.g85542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85543 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2138.g85543 ⟨a85542, a85541, trivial⟩

theorem a85544 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2138.g85544 ⟨trivial, trivial, trivial⟩

theorem a85545 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2138.g85545 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85546 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 30 Block2138.g85546 ⟨a85545, trivial, trivial, trivial, trivial, a85544, trivial⟩

theorem a85547 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2138.g85547 ⟨a85546, trivial, trivial⟩

theorem a85548 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2138.g85548 ⟨trivial, trivial, trivial, trivial⟩

theorem a85549 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block2138.g85549 ⟨trivial, trivial, trivial, trivial, a85548, trivial⟩

theorem a85550 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2138.g85550 ⟨a85549, a85547, trivial⟩

theorem a85551 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85551 ⟨trivial, a85550, trivial⟩

theorem a85552 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2138.g85552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85553 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2138.g85553 ⟨a85552, trivial, trivial⟩

theorem a85554 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2138.g85554 ⟨trivial, trivial, a85553, trivial⟩

theorem a85555 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2138.g85555 ⟨trivial, trivial, trivial, trivial⟩

theorem a85556 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2138.g85556 ⟨trivial, trivial, trivial⟩

theorem a85557 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2138.g85557 ⟨trivial, a85556, trivial⟩

theorem a85558 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2138.g85558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85559 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2138.g85559 ⟨a85558, a85557, trivial, trivial⟩

theorem a85560 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2139.g85560 ⟨trivial, trivial, a85559, trivial⟩

theorem a85561 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85561 ⟨trivial, a85560, trivial⟩

theorem a85562 : GoodAt (mkPar 12 5) tab12 [0, 6, 5, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2139.g85562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85563 : GoodAt (mkPar 12 5) tab12 [6, 5, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85563 ⟨trivial, a85562, trivial⟩

theorem a85564 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2139.g85564 ⟨trivial, a85563, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85565 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2139.g85565 ⟨a85564, a85561, a85555, trivial, trivial, a85554, trivial⟩

theorem a85566 : GoodAt (mkPar 12 5) tab12 [0, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2139.g85566 ⟨a85565, a85551, a85543, trivial⟩

theorem a85567 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2139.g85567 ⟨trivial, trivial, trivial, trivial⟩

theorem a85568 : GoodAt (mkPar 12 5) tab12 [0, 1, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85568 ⟨trivial, a85567, trivial⟩

theorem a85569 : GoodAt (mkPar 12 5) tab12 [1, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2139.g85569 ⟨a85568, trivial⟩

theorem a85570 : GoodAt (mkPar 12 5) tab12 [0, 2, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2139.g85570 ⟨trivial, trivial, trivial, trivial⟩

theorem a85571 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2139.g85571 ⟨trivial, trivial, trivial, trivial⟩

theorem a85572 : GoodAt (mkPar 12 5) tab12 [1, 2, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85572 ⟨trivial, a85571, trivial⟩

theorem a85573 : GoodAt (mkPar 12 5) tab12 [2, 5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2139.g85573 ⟨trivial, a85572, a85570, trivial⟩

theorem a85574 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2139.g85574 ⟨a85573, a85569, a85566, trivial⟩

theorem a85575 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2139.g85575 ⟨trivial, trivial, trivial⟩

theorem a85576 : GoodAt (mkPar 12 5) tab12 [1, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2139.g85576 ⟨trivial, trivial, a85575, trivial⟩

theorem a85577 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2139.g85577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85578 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2139.g85578 ⟨trivial, trivial, trivial, a85577, trivial⟩

theorem a85579 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85579 ⟨trivial, a85578, trivial⟩

theorem a85580 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2139.g85580 ⟨trivial, a85579, trivial, trivial, trivial, trivial, trivial⟩

theorem a85581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2139.g85581 ⟨a85580, trivial, trivial, trivial⟩

theorem a85582 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2139.g85582 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85583 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2139.g85583 ⟨a85582, a85581, trivial⟩

theorem a85584 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2139.g85584 ⟨trivial, trivial, trivial, trivial⟩

theorem a85585 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2139.g85585 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a85586 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85586 ⟨trivial, a85585, trivial⟩

theorem a85587 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85587 ⟨trivial, a85586, trivial⟩

theorem a85588 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2139.g85588 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85589 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2139.g85589 ⟨a85588, a85587, trivial, trivial, a85584, trivial⟩

theorem a85590 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2139.g85590 ⟨a85589, a85583, trivial⟩

theorem a85591 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85591 ⟨trivial, a85590, trivial⟩

theorem a85592 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2139.g85592 ⟨trivial, trivial, trivial⟩

theorem a85593 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2139.g85593 ⟨trivial, trivial, trivial⟩

theorem a85594 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2139.g85594 ⟨trivial, trivial, a85593, trivial⟩

theorem a85595 : GoodAt (mkPar 12 5) tab12 [5, 3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2139.g85595 ⟨trivial, a85594, trivial⟩

theorem a85596 : GoodAt (mkPar 12 5) tab12 [6, 3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2139.g85596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a85597 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2139.g85597 ⟨a85596, a85595, trivial, trivial, trivial, trivial, a85592, trivial⟩

theorem a85598 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block2139.g85598 ⟨a85597, a85591, a85576, trivial, trivial⟩

theorem a85599 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 5, 2, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2139.g85599 ⟨a85598, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
