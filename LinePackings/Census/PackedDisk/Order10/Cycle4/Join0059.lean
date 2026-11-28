module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0236
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0237
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0238
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0239
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0058

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a9440 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0236.g9440 ⟨a9439, trivial, trivial⟩

theorem a9441 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0236.g9441 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9442 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0236.g9442 ⟨a9441, trivial, trivial⟩

theorem a9443 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0236.g9443 ⟨a9442, trivial⟩

theorem a9444 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0236.g9444 ⟨trivial, trivial, trivial, trivial⟩

theorem a9445 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0236.g9445 ⟨a9444, trivial⟩

theorem a9446 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9446 ⟨trivial, a9445, trivial⟩

theorem a9447 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0236.g9447 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9448 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0236.g9448 ⟨a9447, a9446, trivial, a9443, trivial⟩

theorem a9449 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0236.g9449 ⟨a9448, trivial, trivial⟩

theorem a9450 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0236.g9450 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9451 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0236.g9451 ⟨a9450, trivial, a9449, trivial⟩

theorem a9452 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0236.g9452 ⟨trivial, trivial, trivial⟩

theorem a9453 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0236.g9453 ⟨trivial, trivial, trivial, trivial⟩

theorem a9454 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9454 ⟨trivial, a9453, trivial⟩

theorem a9455 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0236.g9455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9456 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0236.g9456 ⟨a9455, a9454, trivial, trivial, a9452, trivial⟩

theorem a9457 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0236.g9457 ⟨a9456, trivial, trivial⟩

theorem a9458 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0236.g9458 ⟨trivial, trivial, trivial, trivial⟩

theorem a9459 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 30 Block0236.g9459 ⟨trivial, trivial, trivial, trivial, a9458, trivial⟩

theorem a9460 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0236.g9460 ⟨a9459, a9457, trivial⟩

theorem a9461 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9461 ⟨trivial, a9460, trivial⟩

theorem a9462 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0236.g9462 ⟨trivial, trivial, trivial, trivial⟩

theorem a9463 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0236.g9463 ⟨trivial, trivial, trivial, a9462, trivial⟩

theorem a9464 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0236.g9464 ⟨trivial, trivial, trivial⟩

theorem a9465 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9465 ⟨trivial, a9464, trivial⟩

theorem a9466 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0236.g9466 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9467 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0236.g9467 ⟨a9466, a9465, trivial, trivial⟩

theorem a9468 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0236.g9468 ⟨trivial, trivial, trivial, trivial⟩

theorem a9469 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9469 ⟨trivial, a9468, trivial⟩

theorem a9470 : GoodAt (mkPar 10 4) tab10 [0, 5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0236.g9470 ⟨trivial, a9469, a9467, trivial⟩

theorem a9471 : GoodAt (mkPar 10 4) tab10 [5, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9471 ⟨trivial, a9470, trivial⟩

theorem a9472 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0236.g9472 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9473 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0236.g9473 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9474 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0236.g9474 ⟨trivial, trivial, trivial, a9473, trivial⟩

theorem a9475 : GoodAt (mkPar 10 4) tab10 [5, 6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0236.g9475 ⟨trivial, a9474, trivial⟩

theorem a9476 : GoodAt (mkPar 10 4) tab10 [6, 4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 94 Block0236.g9476 ⟨trivial, a9475, trivial, trivial, trivial, trivial, a9472, trivial⟩

theorem a9477 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0236.g9477 ⟨a9476, a9471, trivial, trivial, trivial, trivial, a9463, trivial⟩

theorem a9478 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0236.g9478 ⟨a9477, a9461, trivial, trivial, a9451, trivial⟩

theorem a9479 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0236.g9479 ⟨a9478, trivial, trivial⟩

theorem a9480 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0237.g9480 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9481 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0237.g9481 ⟨a9480, trivial, trivial⟩

theorem a9482 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9482 ⟨trivial, a9481, trivial⟩

theorem a9483 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0237.g9483 ⟨a9482, a9479, trivial⟩

theorem a9484 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0237.g9484 ⟨trivial, trivial, trivial⟩

theorem a9485 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0237.g9485 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9486 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0237.g9486 ⟨a9485, a9484, trivial, trivial⟩

theorem a9487 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0237.g9487 ⟨a9486, trivial, trivial⟩

theorem a9488 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0237.g9488 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9489 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0237.g9489 ⟨a9488, trivial, trivial, trivial⟩

theorem a9490 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0237.g9490 ⟨a9489, a9487, trivial⟩

theorem a9491 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0237.g9491 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9492 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0237.g9492 ⟨a9491, trivial, trivial, trivial, trivial⟩

theorem a9493 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0237.g9493 ⟨a9492, a9490, trivial⟩

theorem a9494 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0237.g9494 ⟨trivial, trivial, trivial, trivial⟩

theorem a9495 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0237.g9495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9496 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0237.g9496 ⟨a9495, trivial, trivial, trivial, a9494, trivial⟩

theorem a9497 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0237.g9497 ⟨a9496, a9493, trivial⟩

theorem a9498 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9498 ⟨trivial, a9497, trivial⟩

theorem a9499 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0237.g9499 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9500 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0237.g9500 ⟨a9499, trivial, trivial⟩

theorem a9501 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0237.g9501 ⟨a9500, trivial⟩

theorem a9502 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9502 ⟨trivial, a9501, trivial⟩

theorem a9503 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0237.g9503 ⟨trivial, trivial, a9502, trivial⟩

theorem a9504 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0237.g9504 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9505 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0237.g9505 ⟨trivial, trivial, trivial⟩

theorem a9506 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9506 ⟨trivial, a9505, trivial⟩

theorem a9507 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0237.g9507 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9508 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0237.g9508 ⟨a9507, a9506, trivial⟩

theorem a9509 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0237.g9509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9510 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0237.g9510 ⟨a9509, trivial, a9508, trivial⟩

theorem a9511 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9511 ⟨trivial, a9510, trivial⟩

theorem a9512 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0237.g9512 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9513 : GoodAt (mkPar 10 4) tab10 [5, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0237.g9513 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9514 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0237.g9514 ⟨trivial, trivial, trivial, trivial⟩

theorem a9515 : GoodAt (mkPar 10 4) tab10 [0, 7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0237.g9515 ⟨trivial, trivial, trivial, a9514, trivial⟩

theorem a9516 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0237.g9516 ⟨trivial, a9515, trivial⟩

theorem a9517 : GoodAt (mkPar 10 4) tab10 [8, 6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0237.g9517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9518 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 9 94 Block0237.g9518 ⟨a9517, a9516, trivial, a9513, trivial, trivial, trivial, trivial, a9512, trivial⟩

theorem a9519 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0237.g9519 ⟨a9518, a9511, trivial, a9504, trivial, trivial, a9503, trivial⟩

theorem a9520 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0238.g9520 ⟨a9519, a9498, trivial, trivial⟩

theorem a9521 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0238.g9521 ⟨trivial, trivial, trivial⟩

theorem a9522 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9522 ⟨trivial, a9521, trivial⟩

theorem a9523 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0238.g9523 ⟨trivial, trivial, trivial⟩

theorem a9524 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0238.g9524 ⟨trivial, trivial, trivial⟩

theorem a9525 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9525 ⟨trivial, a9524, trivial⟩

theorem a9526 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0238.g9526 ⟨trivial, trivial, trivial, trivial⟩

theorem a9527 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 62 Block0238.g9527 ⟨trivial, trivial, trivial, trivial, trivial, a9526, trivial⟩

theorem a9528 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0238.g9528 ⟨a9527, a9525, trivial, trivial, a9523, trivial⟩

theorem a9529 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0238.g9529 ⟨a9528, a9522, trivial⟩

theorem a9530 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0238.g9530 ⟨trivial, trivial, trivial, trivial⟩

theorem a9531 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0238.g9531 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9532 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 14 Block0238.g9532 ⟨a9531, trivial, trivial, trivial, a9530, trivial⟩

theorem a9533 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0238.g9533 ⟨a9532, a9529, trivial⟩

theorem a9534 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9534 ⟨trivial, a9533, trivial⟩

theorem a9535 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0238.g9535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9536 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0238.g9536 ⟨a9535, trivial, trivial⟩

theorem a9537 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0238.g9537 ⟨trivial, trivial, a9536, trivial⟩

theorem a9538 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0238.g9538 ⟨trivial, trivial, trivial⟩

theorem a9539 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9539 ⟨trivial, a9538, trivial⟩

theorem a9540 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0238.g9540 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9541 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0238.g9541 ⟨a9540, a9539, trivial, trivial⟩

theorem a9542 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0238.g9542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9543 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0238.g9543 ⟨a9542, trivial, a9541, trivial⟩

theorem a9544 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9544 ⟨trivial, a9543, trivial⟩

theorem a9545 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0238.g9545 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9546 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0238.g9546 ⟨trivial, trivial, trivial, a9545, trivial⟩

theorem a9547 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9547 ⟨trivial, a9546, trivial⟩

theorem a9548 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0238.g9548 ⟨trivial, a9547, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9549 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0238.g9549 ⟨a9548, a9544, trivial, trivial, trivial, a9537, trivial⟩

theorem a9550 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0238.g9550 ⟨a9549, a9534, trivial, trivial⟩

theorem a9551 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0238.g9551 ⟨trivial, trivial, trivial, trivial⟩

theorem a9552 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9552 ⟨trivial, a9551, trivial⟩

theorem a9553 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0238.g9553 ⟨a9552, a9550, trivial⟩

theorem a9554 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0238.g9554 ⟨trivial, trivial, trivial, trivial⟩

theorem a9555 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0238.g9555 ⟨trivial, a9554, trivial⟩

theorem a9556 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0238.g9556 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9557 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0238.g9557 ⟨a9556, a9555, trivial⟩

theorem a9558 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0238.g9558 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9559 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0238.g9559 ⟨a9558, trivial, a9557, trivial⟩

theorem a9560 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9560 ⟨trivial, a9559, trivial⟩

theorem a9561 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0239.g9561 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9562 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0239.g9562 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a9563 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9563 ⟨trivial, a9562, trivial⟩

theorem a9564 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 8 190 Block0239.g9564 ⟨trivial, a9563, trivial, trivial, trivial, trivial, trivial, a9561, trivial⟩

theorem a9565 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0239.g9565 ⟨a9564, a9560, trivial, trivial, trivial⟩

theorem a9566 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0239.g9566 ⟨trivial, trivial, trivial, trivial⟩

theorem a9567 : GoodAt (mkPar 10 4) tab10 [1, 3, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9567 ⟨trivial, a9566, trivial⟩

theorem a9568 : GoodAt (mkPar 10 4) tab10 [3, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0239.g9568 ⟨trivial, a9567, trivial, trivial⟩

theorem a9569 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0239.g9569 ⟨trivial, trivial, trivial⟩

theorem a9570 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0239.g9570 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9571 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0239.g9571 ⟨a9570, a9569, trivial⟩

theorem a9572 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0239.g9572 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9573 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0239.g9573 ⟨a9572, trivial, a9571, trivial⟩

theorem a9574 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9574 ⟨trivial, a9573, trivial⟩

theorem a9575 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0239.g9575 ⟨trivial, trivial, trivial, trivial⟩

theorem a9576 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0239.g9576 ⟨trivial, trivial, trivial, a9575, trivial⟩

theorem a9577 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9577 ⟨trivial, a9576, trivial⟩

theorem a9578 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0239.g9578 ⟨trivial, a9577, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9579 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0239.g9579 ⟨a9578, a9574, trivial, trivial, trivial⟩

theorem a9580 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9580 ⟨trivial, a9579, trivial⟩

theorem a9581 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0239.g9581 ⟨trivial, trivial, trivial⟩

theorem a9582 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0239.g9582 ⟨trivial, trivial, trivial, a9581, trivial⟩

theorem a9583 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9583 ⟨trivial, a9582, trivial⟩

theorem a9584 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0239.g9584 ⟨trivial, a9583, trivial, trivial, trivial, trivial⟩

theorem a9585 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0239.g9585 ⟨trivial, trivial, trivial, trivial⟩

theorem a9586 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0239.g9586 ⟨trivial, trivial, trivial, a9585, trivial⟩

theorem a9587 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9587 ⟨trivial, a9586, trivial⟩

theorem a9588 : GoodAt (mkPar 10 4) tab10 [0, 5, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0239.g9588 ⟨trivial, a9587, trivial, trivial, trivial, trivial⟩

theorem a9589 : GoodAt (mkPar 10 4) tab10 [5, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9589 ⟨trivial, a9588, trivial⟩

theorem a9590 : GoodAt (mkPar 10 4) tab10 [6, 6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0239.g9590 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9591 : GoodAt (mkPar 10 4) tab10 [6, 5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0239.g9591 ⟨a9590, a9589, trivial, trivial, trivial, trivial, a9584, trivial⟩

theorem a9592 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 7 22 Block0239.g9592 ⟨a9591, a9580, trivial, a9568, trivial, trivial, a9565, trivial⟩

theorem a9593 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 6 14 Block0239.g9593 ⟨a9592, a9553, trivial, trivial, trivial, a9520, trivial⟩

theorem a9594 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0239.g9594 ⟨a9593, a9483, a9440, trivial⟩

theorem a9595 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0239.g9595 ⟨trivial, trivial, trivial⟩

theorem a9596 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0239.g9596 ⟨trivial, trivial, trivial, trivial⟩

theorem a9597 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0239.g9597 ⟨trivial, a9596, trivial⟩

theorem a9598 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0239.g9598 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a9599 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 1, 0, 0, 3, 1, 0, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0239.g9599 ⟨a9598, a9597, trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
