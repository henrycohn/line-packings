module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2036
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2037
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2038
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block2039
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0507
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0508

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a81440 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2036.g81440 ⟨a81439, a81435, trivial⟩

theorem a81441 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2036.g81441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2036.g81442 ⟨a81441, trivial, a81440, trivial⟩

theorem a81443 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2036.g81443 ⟨trivial, trivial, trivial⟩

theorem a81444 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81444 ⟨trivial, a81443, trivial⟩

theorem a81445 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2036.g81445 ⟨trivial, a81444, trivial, trivial, trivial⟩

theorem a81446 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2036.g81446 ⟨a81445, trivial, trivial⟩

theorem a81447 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2036.g81447 ⟨trivial, trivial, trivial, trivial⟩

theorem a81448 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2036.g81448 ⟨trivial, trivial, trivial⟩

theorem a81449 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81449 ⟨trivial, a81448, trivial⟩

theorem a81450 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2036.g81450 ⟨trivial, trivial, trivial⟩

theorem a81451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81451 ⟨trivial, a81450, trivial⟩

theorem a81452 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block2036.g81452 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81453 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 6 Block2036.g81453 ⟨a81452, a81451, a81449, trivial, trivial, a81447, trivial⟩

theorem a81454 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2036.g81454 ⟨a81453, trivial, trivial⟩

theorem a81455 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81455 ⟨trivial, a81454, trivial⟩

theorem a81456 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2036.g81456 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81457 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2036.g81457 ⟨a81456, trivial, trivial⟩

theorem a81458 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2036.g81458 ⟨trivial, trivial, trivial, trivial⟩

theorem a81459 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81459 ⟨trivial, a81458, trivial⟩

theorem a81460 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 6 46 Block2036.g81460 ⟨trivial, a81459, trivial, trivial, trivial, a81457, trivial⟩

theorem a81461 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2036.g81461 ⟨a81460, a81455, a81446, trivial⟩

theorem a81462 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2036.g81462 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81463 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2036.g81463 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81464 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81464 ⟨trivial, a81463, trivial⟩

theorem a81465 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2036.g81465 ⟨trivial, a81464, trivial, trivial, a81462, trivial⟩

theorem a81466 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2036.g81466 ⟨a81465, a81461, trivial⟩

theorem a81467 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81467 ⟨trivial, a81466, trivial⟩

theorem a81468 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2036.g81468 ⟨trivial, trivial, trivial⟩

theorem a81469 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81469 ⟨trivial, a81468, trivial⟩

theorem a81470 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 5 Block2036.g81470 ⟨trivial, a81469, trivial, trivial⟩

theorem a81471 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block2036.g81471 ⟨trivial, trivial, trivial, a81470, trivial⟩

theorem a81472 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2036.g81472 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81473 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2036.g81473 ⟨a81472, trivial, trivial⟩

theorem a81474 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81474 ⟨trivial, a81473, trivial⟩

theorem a81475 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2036.g81475 ⟨trivial, a81474, trivial, trivial, trivial⟩

theorem a81476 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2036.g81476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81477 : GoodAt (mkPar 12 5) tab12 [1, 0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81477 ⟨trivial, a81476, trivial⟩

theorem a81478 : GoodAt (mkPar 12 5) tab12 [0, 5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2036.g81478 ⟨trivial, a81477, a81475, trivial⟩

theorem a81479 : GoodAt (mkPar 12 5) tab12 [5, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2036.g81479 ⟨trivial, a81478, trivial⟩

theorem a81480 : GoodAt (mkPar 12 5) tab12 [0, 6, 6, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2037.g81480 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81481 : GoodAt (mkPar 12 5) tab12 [6, 6, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81481 ⟨trivial, a81480, trivial⟩

theorem a81482 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 8 191 Block2037.g81482 ⟨trivial, a81481, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81483 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block2037.g81483 ⟨a81482, a81479, trivial, trivial, trivial, trivial, a81471, trivial⟩

theorem a81484 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2037.g81484 ⟨a81483, a81467, trivial, trivial, a81442, trivial⟩

theorem a81485 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81485 ⟨a81484, a81432, trivial⟩

theorem a81486 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81486 ⟨trivial, trivial, trivial⟩

theorem a81487 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2037.g81487 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81488 : GoodAt (mkPar 12 5) tab12 [0, 1, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81488 ⟨a81487, a81486, trivial⟩

theorem a81489 : GoodAt (mkPar 12 5) tab12 [1, 1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2037.g81489 ⟨a81488, trivial⟩

theorem a81490 : GoodAt (mkPar 12 5) tab12 [1, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81490 ⟨a81489, a81485, trivial⟩

theorem a81491 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2037.g81491 ⟨trivial, trivial, trivial, trivial⟩

theorem a81492 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block2037.g81492 ⟨a81491, trivial, trivial⟩

theorem a81493 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81493 ⟨trivial, a81492, trivial⟩

theorem a81494 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2037.g81494 ⟨trivial, trivial, trivial, trivial⟩

theorem a81495 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81495 ⟨trivial, a81494, trivial⟩

theorem a81496 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81496 ⟨trivial, a81495, trivial⟩

theorem a81497 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2037.g81497 ⟨trivial, a81496, trivial, trivial, trivial, trivial⟩

theorem a81498 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81498 ⟨a81497, a81493, trivial⟩

theorem a81499 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81499 ⟨trivial, trivial, trivial⟩

theorem a81500 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81500 ⟨trivial, trivial, trivial⟩

theorem a81501 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block2037.g81501 ⟨trivial, a81500, trivial, trivial, trivial, trivial⟩

theorem a81502 : GoodAt (mkPar 12 5) tab12 [0, 1, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81502 ⟨a81501, a81499, trivial⟩

theorem a81503 : GoodAt (mkPar 12 5) tab12 [1, 2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2037.g81503 ⟨a81502, trivial⟩

theorem a81504 : GoodAt (mkPar 12 5) tab12 [2, 1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 4 Block2037.g81504 ⟨trivial, a81503, a81498, trivial⟩

theorem a81505 : GoodAt (mkPar 12 5) tab12 [1, 4, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block2037.g81505 ⟨a81504, a81490, a81395, trivial⟩

theorem a81506 : GoodAt (mkPar 12 5) tab12 [4, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2037.g81506 ⟨a81505, a81268, trivial⟩

theorem a81507 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81507 ⟨trivial, trivial, trivial⟩

theorem a81508 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81508 ⟨trivial, a81507, trivial⟩

theorem a81509 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81509 ⟨trivial, trivial, trivial⟩

theorem a81510 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2037.g81510 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81511 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2037.g81511 ⟨a81510, trivial, a81509, trivial⟩

theorem a81512 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2037.g81512 ⟨trivial, trivial, trivial⟩

theorem a81513 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81513 ⟨trivial, a81512, trivial⟩

theorem a81514 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2037.g81514 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81515 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2037.g81515 ⟨trivial, trivial, trivial, trivial, trivial, a81514, trivial⟩

theorem a81516 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2037.g81516 ⟨a81515, a81513, trivial, trivial, trivial, a81511, trivial⟩

theorem a81517 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2037.g81517 ⟨a81516, a81508, trivial, trivial⟩

theorem a81518 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2037.g81518 ⟨trivial, a81517, trivial⟩

theorem a81519 : GoodAt (mkPar 12 5) tab12 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2037.g81519 ⟨trivial, trivial, trivial, trivial⟩

theorem a81520 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81521 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2038.g81521 ⟨a81520, a81519, trivial, trivial⟩

theorem a81522 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2038.g81522 ⟨trivial, trivial, trivial⟩

theorem a81523 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81523 ⟨trivial, a81522, trivial⟩

theorem a81524 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81525 : GoodAt (mkPar 12 5) tab12 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2038.g81525 ⟨a81524, a81523, trivial, trivial, trivial⟩

theorem a81526 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81526 ⟨trivial, a81525, trivial⟩

theorem a81527 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2038.g81527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81528 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2038.g81528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81527, trivial⟩

theorem a81529 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block2038.g81529 ⟨a81528, a81526, trivial, trivial, trivial, a81521, trivial⟩

theorem a81530 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block2038.g81530 ⟨a81529, a81518, trivial, trivial⟩

theorem a81531 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81532 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2038.g81532 ⟨a81531, trivial, trivial, trivial⟩

theorem a81533 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81533 ⟨trivial, a81532, trivial⟩

theorem a81534 : GoodAt (mkPar 12 5) tab12 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81534 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81535 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block2038.g81535 ⟨a81534, a81533, trivial, trivial, trivial⟩

theorem a81536 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81536 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81537 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2038.g81537 ⟨a81536, trivial, trivial, trivial, trivial⟩

theorem a81538 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81538 ⟨trivial, a81537, trivial⟩

theorem a81539 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 11 Block2038.g81539 ⟨trivial, a81538, trivial, trivial, trivial⟩

theorem a81540 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81540 ⟨trivial, a81539, trivial⟩

theorem a81541 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block2038.g81541 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81542 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 6 Block2038.g81542 ⟨a81541, a81540, trivial, trivial, a81535, trivial⟩

theorem a81543 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2038.g81543 ⟨a81542, a81530, trivial⟩

theorem a81544 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block2038.g81544 ⟨a81543, trivial⟩

theorem a81545 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2038.g81545 ⟨trivial, trivial, trivial⟩

theorem a81546 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81546 ⟨trivial, a81545, trivial⟩

theorem a81547 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81547 ⟨trivial, a81546, trivial⟩

theorem a81548 : GoodAt (mkPar 12 5) tab12 [4, 2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2038.g81548 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81549 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2038.g81549 ⟨a81548, trivial, trivial, trivial, a81547, trivial⟩

theorem a81550 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 3 Block2038.g81550 ⟨a81549, trivial, trivial, trivial⟩

theorem a81551 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2038.g81551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81552 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 7 Block2038.g81552 ⟨a81551, trivial, trivial, trivial, trivial⟩

theorem a81553 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2038.g81553 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81554 : GoodAt (mkPar 12 5) tab12 [4, 2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2038.g81554 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81555 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2038.g81555 ⟨a81554, trivial, trivial, trivial, a81553, trivial⟩

theorem a81556 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2038.g81556 ⟨a81555, trivial, a81552, trivial⟩

theorem a81557 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2038.g81557 ⟨trivial, a81556, trivial⟩

theorem a81558 : GoodAt (mkPar 12 5) tab12 [1, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2038.g81558 ⟨trivial, trivial, trivial, trivial⟩

theorem a81559 : GoodAt (mkPar 12 5) tab12 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2038.g81559 ⟨a81558, a81557, trivial⟩

theorem a81560 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2039.g81560 ⟨trivial, trivial, trivial, trivial⟩

theorem a81561 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81562 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2039.g81562 ⟨a81561, trivial, trivial, trivial, a81560, trivial⟩

theorem a81563 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81563 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81564 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block2039.g81564 ⟨a81563, a81562, trivial⟩

theorem a81565 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block2039.g81565 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a81566 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block2039.g81566 ⟨trivial, trivial, trivial⟩

theorem a81567 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81567 ⟨trivial, a81566, trivial⟩

theorem a81568 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81569 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block2039.g81569 ⟨trivial, trivial, a81568, trivial⟩

theorem a81570 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 126 Block2039.g81570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a81569, trivial⟩

theorem a81571 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block2039.g81571 ⟨a81570, a81567, a81565, trivial, a81564, trivial⟩

theorem a81572 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2039.g81572 ⟨trivial, trivial, trivial, trivial⟩

theorem a81573 : GoodAt (mkPar 12 5) tab12 [4, 0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81573 ⟨trivial, a81572, trivial⟩

theorem a81574 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block2039.g81574 ⟨trivial, a81573, trivial, trivial, trivial, trivial, trivial⟩

theorem a81575 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2039.g81575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81576 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81576 ⟨trivial, a81575, trivial⟩

theorem a81577 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block2039.g81577 ⟨trivial, a81576, trivial, trivial, trivial, trivial, a81574, trivial⟩

theorem a81578 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2039.g81578 ⟨a81577, trivial, trivial, a81571, trivial⟩

theorem a81579 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2039.g81579 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81580 : GoodAt (mkPar 12 5) tab12 [3, 0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81580 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81581 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block2039.g81581 ⟨a81580, trivial, trivial, a81579, trivial⟩

theorem a81582 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81582 ⟨trivial, a81581, trivial⟩

theorem a81583 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81583 ⟨trivial, a81582, trivial⟩

theorem a81584 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2039.g81584 ⟨trivial, trivial, trivial, trivial⟩

theorem a81585 : GoodAt (mkPar 12 5) tab12 [4, 0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81586 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block2039.g81586 ⟨a81585, trivial, trivial, trivial, a81584, trivial⟩

theorem a81587 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81588 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2039.g81588 ⟨trivial, trivial, trivial, trivial, trivial, a81587, trivial⟩

theorem a81589 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block2039.g81589 ⟨a81588, trivial, a81586, trivial⟩

theorem a81590 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81590 ⟨trivial, a81589, trivial⟩

theorem a81591 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block2039.g81591 ⟨trivial, trivial, trivial, trivial⟩

theorem a81592 : GoodAt (mkPar 12 5) tab12 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 62 Block2039.g81592 ⟨trivial, trivial, trivial, trivial, trivial, a81591, trivial⟩

theorem a81593 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2039.g81593 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81594 : GoodAt (mkPar 12 5) tab12 [3, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81594 ⟨trivial, a81593, trivial⟩

theorem a81595 : GoodAt (mkPar 12 5) tab12 [0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 22 Block2039.g81595 ⟨trivial, a81594, trivial, trivial, a81592, trivial⟩

theorem a81596 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block2039.g81596 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a81597 : GoodAt (mkPar 12 5) tab12 [0, 4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81597 ⟨trivial, a81596, trivial⟩

theorem a81598 : GoodAt (mkPar 12 5) tab12 [4, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block2039.g81598 ⟨trivial, a81597, trivial⟩

theorem a81599 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block2039.g81599 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
