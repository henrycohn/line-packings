module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0236
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0237
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0238
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0239
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0055
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0056
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0058

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a9440 : GoodAt (mkPar 11 4) tab11 [6, 3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0236.g9440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9441 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0236.g9441 ⟨a9440, a9439, a9434, a9432, trivial, trivial, a9431, trivial⟩

theorem a9442 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 0 Block0236.g9442 ⟨a9441, a9428, a9404, a9398, trivial⟩

theorem a9443 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0236.g9443 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9444 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9444 ⟨trivial, a9443, trivial⟩

theorem a9445 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0236.g9445 ⟨trivial, a9444, trivial, trivial, trivial⟩

theorem a9446 : GoodAt (mkPar 11 4) tab11 [1, 5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9446 ⟨trivial, a9445, trivial⟩

theorem a9447 : GoodAt (mkPar 11 4) tab11 [5, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0236.g9447 ⟨a9446, a9442, trivial⟩

theorem a9448 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0236.g9448 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9449 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0236.g9449 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9450 : GoodAt (mkPar 11 4) tab11 [0, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0236.g9450 ⟨a9449, trivial, a9448, trivial, trivial⟩

theorem a9451 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0236.g9451 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9452 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0236.g9452 ⟨a9451, trivial, trivial, trivial, trivial⟩

theorem a9453 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9453 ⟨trivial, a9452, trivial⟩

theorem a9454 : GoodAt (mkPar 11 4) tab11 [3, 0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0236.g9454 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9455 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 2 Block0236.g9455 ⟨a9454, a9453, trivial, a9450, trivial⟩

theorem a9456 : GoodAt (mkPar 11 4) tab11 [0, 1, 5, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0236.g9456 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9457 : GoodAt (mkPar 11 4) tab11 [1, 5, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0236.g9457 ⟨trivial, trivial, a9456, trivial⟩

theorem a9458 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 13 Block0236.g9458 ⟨trivial, trivial, a9457, trivial, trivial⟩

theorem a9459 : GoodAt (mkPar 11 4) tab11 [2, 0, 6, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0236.g9459 ⟨trivial, trivial, trivial⟩

theorem a9460 : GoodAt (mkPar 11 4) tab11 [0, 6, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0236.g9460 ⟨trivial, a9459, trivial, trivial, trivial⟩

theorem a9461 : GoodAt (mkPar 11 4) tab11 [6, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0236.g9461 ⟨trivial, trivial, a9460, trivial⟩

theorem a9462 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0236.g9462 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9463 : GoodAt (mkPar 11 4) tab11 [0, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 15 Block0236.g9463 ⟨a9462, trivial, trivial, trivial, trivial, trivial⟩

theorem a9464 : GoodAt (mkPar 11 4) tab11 [2, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0236.g9464 ⟨trivial, trivial, trivial, trivial⟩

theorem a9465 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0236.g9465 ⟨trivial, trivial, trivial, trivial⟩

theorem a9466 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9466 ⟨trivial, a9465, trivial⟩

theorem a9467 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0236.g9467 ⟨trivial, a9466, trivial, trivial⟩

theorem a9468 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0236.g9468 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9469 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0236.g9469 ⟨a9468, a9467, trivial, trivial, trivial, trivial⟩

theorem a9470 : GoodAt (mkPar 11 4) tab11 [3, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9470 ⟨trivial, a9469, trivial⟩

theorem a9471 : GoodAt (mkPar 11 4) tab11 [4, 0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0236.g9471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9472 : GoodAt (mkPar 11 4) tab11 [0, 7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 2 Block0236.g9472 ⟨a9471, a9470, a9464, trivial, a9463, trivial⟩

theorem a9473 : GoodAt (mkPar 11 4) tab11 [7, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0236.g9473 ⟨trivial, a9472, trivial⟩

theorem a9474 : GoodAt (mkPar 11 4) tab11 [0, 7, 8, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0236.g9474 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9475 : GoodAt (mkPar 11 4) tab11 [7, 8, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0236.g9475 ⟨a9474, trivial⟩

theorem a9476 : GoodAt (mkPar 11 4) tab11 [8, 6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 127 Block0236.g9476 ⟨a9475, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9477 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 9 30 Block0236.g9477 ⟨a9476, a9473, a9461, a9458, trivial, trivial, trivial, trivial, a9455, trivial⟩

theorem a9478 : GoodAt (mkPar 11 4) tab11 [4, 0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 6 Block0236.g9478 ⟨a9477, a9447, a9378, a9366, trivial, trivial, a9361, trivial⟩

theorem a9479 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 0 Block0236.g9479 ⟨a9478, a9321, a9010, a8965, a8953, trivial⟩

theorem a9480 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0237.g9480 ⟨trivial, trivial, trivial⟩

theorem a9481 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9481 ⟨trivial, a9480, trivial⟩

theorem a9482 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9482 ⟨trivial, trivial, trivial, trivial⟩

theorem a9483 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0237.g9483 ⟨trivial, trivial, trivial⟩

theorem a9484 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9485 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0237.g9485 ⟨a9484, a9483, trivial, trivial, a9482, trivial⟩

theorem a9486 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0237.g9486 ⟨a9485, a9481, trivial, trivial⟩

theorem a9487 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9487 ⟨trivial, trivial, trivial, trivial⟩

theorem a9488 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0237.g9488 ⟨a9487, trivial, a9486, trivial⟩

theorem a9489 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9489 ⟨trivial, trivial, trivial, trivial⟩

theorem a9490 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9490 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9491 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0237.g9491 ⟨a9490, trivial, trivial, trivial, a9489, trivial⟩

theorem a9492 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0237.g9492 ⟨a9491, trivial, trivial, trivial⟩

theorem a9493 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9493 ⟨trivial, a9492, trivial⟩

theorem a9494 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0237.g9494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9495 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0237.g9495 ⟨a9494, a9493, a9488, trivial⟩

theorem a9496 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9497 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0237.g9497 ⟨a9496, trivial, trivial, trivial, trivial⟩

theorem a9498 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9498 ⟨trivial, a9497, trivial⟩

theorem a9499 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0237.g9499 ⟨a9498, trivial⟩

theorem a9500 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9500 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9501 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0237.g9501 ⟨a9500, trivial, trivial, trivial⟩

theorem a9502 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9502 ⟨trivial, trivial, trivial, trivial⟩

theorem a9503 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9503 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9504 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 5 Block0237.g9504 ⟨a9503, trivial, a9502, trivial, trivial⟩

theorem a9505 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9505 ⟨trivial, a9504, trivial⟩

theorem a9506 : GoodAt (mkPar 11 4) tab11 [1, 2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0237.g9506 ⟨trivial, a9505, a9501, trivial⟩

theorem a9507 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0237.g9507 ⟨a9506, a9499, trivial⟩

theorem a9508 : GoodAt (mkPar 11 4) tab11 [0, 1, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0237.g9508 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9509 : GoodAt (mkPar 11 4) tab11 [1, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0237.g9509 ⟨trivial, trivial, trivial, a9508, trivial⟩

theorem a9510 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9510 ⟨trivial, trivial, trivial, trivial⟩

theorem a9511 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9511 ⟨trivial, a9510, trivial⟩

theorem a9512 : GoodAt (mkPar 11 4) tab11 [3, 0, 1, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9513 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0237.g9513 ⟨a9512, a9511, trivial, trivial, trivial⟩

theorem a9514 : GoodAt (mkPar 11 4) tab11 [1, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0237.g9514 ⟨trivial, trivial, a9513, trivial⟩

theorem a9515 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 2, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0237.g9515 ⟨trivial, trivial, trivial, trivial⟩

theorem a9516 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9516 ⟨trivial, a9515, trivial⟩

theorem a9517 : GoodAt (mkPar 11 4) tab11 [3, 0, 2, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0237.g9517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9518 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0237.g9518 ⟨a9517, a9516, trivial, trivial, trivial⟩

theorem a9519 : GoodAt (mkPar 11 4) tab11 [2, 2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0237.g9519 ⟨trivial, a9518, trivial⟩

theorem a9520 : GoodAt (mkPar 11 4) tab11 [2, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 9 Block0238.g9520 ⟨trivial, a9519, a9514, trivial, trivial⟩

theorem a9521 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9521 ⟨trivial, trivial, trivial, trivial⟩

theorem a9522 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9522 ⟨trivial, a9521, trivial⟩

theorem a9523 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9523 ⟨trivial, trivial, trivial, trivial⟩

theorem a9524 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0238.g9524 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a9523, trivial⟩

theorem a9525 : GoodAt (mkPar 11 4) tab11 [0, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0238.g9525 ⟨a9524, a9522, trivial, trivial, trivial⟩

theorem a9526 : GoodAt (mkPar 11 4) tab11 [2, 3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9526 ⟨trivial, trivial, trivial, trivial⟩

theorem a9527 : GoodAt (mkPar 11 4) tab11 [3, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0238.g9527 ⟨a9526, trivial, a9525, trivial⟩

theorem a9528 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9528 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9529 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 29 Block0238.g9529 ⟨trivial, trivial, trivial, a9528, trivial, trivial⟩

theorem a9530 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9530 ⟨trivial, trivial, trivial, trivial⟩

theorem a9531 : GoodAt (mkPar 11 4) tab11 [0, 2, 2, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9531 ⟨trivial, trivial, trivial, trivial⟩

theorem a9532 : GoodAt (mkPar 11 4) tab11 [2, 2, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9532 ⟨trivial, a9531, trivial⟩

theorem a9533 : GoodAt (mkPar 11 4) tab11 [2, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 10 Block0238.g9533 ⟨trivial, a9532, trivial, a9530, trivial⟩

theorem a9534 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0238.g9534 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9535 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 14 Block0238.g9535 ⟨trivial, trivial, trivial, a9534, trivial⟩

theorem a9536 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0238.g9536 ⟨trivial, trivial, trivial, trivial⟩

theorem a9537 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9538 : GoodAt (mkPar 11 4) tab11 [3, 0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 62 Block0238.g9538 ⟨trivial, trivial, trivial, trivial, trivial, a9537, trivial⟩

theorem a9539 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0238.g9539 ⟨a9538, trivial, a9536, a9535, trivial⟩

theorem a9540 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9540 ⟨trivial, a9539, trivial⟩

theorem a9541 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9542 : GoodAt (mkPar 11 4) tab11 [1, 0, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0238.g9542 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9543 : GoodAt (mkPar 11 4) tab11 [3, 0, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0238.g9543 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9544 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 4 Block0238.g9544 ⟨a9543, trivial, a9542, a9541, trivial⟩

theorem a9545 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0238.g9545 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9546 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9546 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9547 : GoodAt (mkPar 11 4) tab11 [0, 6, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0238.g9547 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9548 : GoodAt (mkPar 11 4) tab11 [6, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9548 ⟨trivial, a9547, trivial⟩

theorem a9549 : GoodAt (mkPar 11 4) tab11 [7, 4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0238.g9549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9550 : GoodAt (mkPar 11 4) tab11 [4, 0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 38 Block0238.g9550 ⟨a9549, a9548, trivial, a9546, a9545, trivial, trivial, a9544, trivial⟩

theorem a9551 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 1 Block0238.g9551 ⟨a9550, a9540, a9533, a9529, trivial, trivial⟩

theorem a9552 : GoodAt (mkPar 11 4) tab11 [0, 1, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0238.g9552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9553 : GoodAt (mkPar 11 4) tab11 [1, 4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9553 ⟨trivial, a9552, trivial⟩

theorem a9554 : GoodAt (mkPar 11 4) tab11 [4, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0238.g9554 ⟨a9553, a9551, trivial⟩

theorem a9555 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9555 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9556 : GoodAt (mkPar 11 4) tab11 [3, 0, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0238.g9556 ⟨trivial, a9555, trivial⟩

theorem a9557 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0238.g9557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9558 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0238.g9558 ⟨a9557, a9556, trivial, trivial, trivial, trivial⟩

theorem a9559 : GoodAt (mkPar 11 4) tab11 [2, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0238.g9559 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9560 : GoodAt (mkPar 11 4) tab11 [3, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0239.g9560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9561 : GoodAt (mkPar 11 4) tab11 [0, 4, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0239.g9561 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9562 : GoodAt (mkPar 11 4) tab11 [4, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0239.g9562 ⟨trivial, trivial, a9561, trivial⟩

theorem a9563 : GoodAt (mkPar 11 4) tab11 [0, 4, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0239.g9563 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9564 : GoodAt (mkPar 11 4) tab11 [4, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9564 ⟨trivial, a9563, trivial⟩

theorem a9565 : GoodAt (mkPar 11 4) tab11 [5, 0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0239.g9565 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9566 : GoodAt (mkPar 11 4) tab11 [0, 5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 15 Block0239.g9566 ⟨a9565, a9564, trivial, trivial, trivial, trivial, trivial⟩

theorem a9567 : GoodAt (mkPar 11 4) tab11 [5, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9567 ⟨trivial, a9566, trivial⟩

theorem a9568 : GoodAt (mkPar 11 4) tab11 [6, 5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0239.g9568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9569 : GoodAt (mkPar 11 4) tab11 [5, 3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 2 Block0239.g9569 ⟨a9568, a9567, a9562, a9560, a9559, trivial, a9558, trivial⟩

theorem a9570 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 1 Block0239.g9570 ⟨a9569, a9554, a9527, a9520, a9509, trivial, trivial⟩

theorem a9571 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0239.g9571 ⟨a9570, a9507, a9495, trivial, trivial⟩

theorem a9572 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0239.g9572 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9573 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9573 ⟨trivial, a9572, trivial⟩

theorem a9574 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9574 ⟨trivial, a9573, trivial⟩

theorem a9575 : GoodAt (mkPar 11 4) tab11 [0, 4, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0239.g9575 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9576 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0239.g9576 ⟨a9575, trivial⟩

theorem a9577 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0239.g9577 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9578 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 6 7 Block0239.g9578 ⟨a9577, a9576, a9574, trivial, trivial, trivial, trivial⟩

theorem a9579 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0239.g9579 ⟨a9578, trivial, trivial⟩

theorem a9580 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9580 ⟨trivial, trivial, trivial, trivial⟩

theorem a9581 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9581 ⟨trivial, a9580, trivial⟩

theorem a9582 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0239.g9582 ⟨trivial, a9581, trivial, trivial⟩

theorem a9583 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9583 ⟨trivial, a9582, trivial⟩

theorem a9584 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0239.g9584 ⟨a9583, trivial⟩

theorem a9585 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9585 ⟨trivial, trivial, trivial, trivial⟩

theorem a9586 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9586 ⟨trivial, trivial, trivial, trivial⟩

theorem a9587 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9587 ⟨trivial, a9586, trivial⟩

theorem a9588 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0239.g9588 ⟨trivial, a9587, a9585, trivial⟩

theorem a9589 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0239.g9589 ⟨a9588, a9584, a9579, trivial⟩

theorem a9590 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9590 ⟨trivial, trivial, trivial, trivial⟩

theorem a9591 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0239.g9591 ⟨a9590, trivial, trivial⟩

theorem a9592 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9592 ⟨trivial, trivial, trivial, trivial⟩

theorem a9593 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0239.g9593 ⟨a9592, a9591, trivial⟩

theorem a9594 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0239.g9594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9595 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0239.g9595 ⟨a9594, trivial, trivial, trivial⟩

theorem a9596 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9596 ⟨trivial, a9595, trivial⟩

theorem a9597 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0239.g9597 ⟨trivial, a9596, trivial⟩

theorem a9598 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0239.g9598 ⟨trivial, trivial, trivial, trivial⟩

theorem a9599 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 3, 3, 1, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0239.g9599 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
