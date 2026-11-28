module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order12
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0336
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0337
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0338
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Block0339
public import LinePackings.Census.PackedDisk.Order12.Cycle5.Join0083

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5

theorem a13440 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0336.g13440 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13441 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0336.g13441 ⟨a13440, trivial, trivial⟩

theorem a13442 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0336.g13442 ⟨trivial, trivial, a13441, trivial⟩

theorem a13443 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0336.g13443 ⟨trivial, trivial, trivial⟩

theorem a13444 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13444 ⟨trivial, a13443, trivial⟩

theorem a13445 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 5 Block0336.g13445 ⟨trivial, a13444, trivial, trivial⟩

theorem a13446 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13446 ⟨trivial, a13445, trivial⟩

theorem a13447 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13447 ⟨trivial, a13446, trivial⟩

theorem a13448 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0336.g13448 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13449 : GoodAt (mkPar 12 5) tab12 [0, 6, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0336.g13449 ⟨trivial, trivial, trivial, trivial⟩

theorem a13450 : GoodAt (mkPar 12 5) tab12 [6, 4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13450 ⟨trivial, a13449, trivial⟩

theorem a13451 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 190 Block0336.g13451 ⟨trivial, a13450, trivial, trivial, trivial, trivial, trivial, a13448, trivial⟩

theorem a13452 : GoodAt (mkPar 12 5) tab12 [1, 0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0336.g13452 ⟨a13451, a13447, trivial, trivial, a13442, trivial⟩

theorem a13453 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0336.g13453 ⟨a13452, a13439, trivial⟩

theorem a13454 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13454 ⟨trivial, a13453, trivial⟩

theorem a13455 : GoodAt (mkPar 12 5) tab12 [0, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0336.g13455 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13456 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0336.g13456 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13457 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0336.g13457 ⟨a13456, trivial, trivial⟩

theorem a13458 : GoodAt (mkPar 12 5) tab12 [0, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13458 ⟨trivial, a13457, trivial⟩

theorem a13459 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0336.g13459 ⟨trivial, trivial, trivial⟩

theorem a13460 : GoodAt (mkPar 12 5) tab12 [1, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13460 ⟨trivial, a13459, trivial⟩

theorem a13461 : GoodAt (mkPar 12 5) tab12 [2, 0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0336.g13461 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13462 : GoodAt (mkPar 12 5) tab12 [0, 7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 0 Block0336.g13462 ⟨a13461, a13460, a13458, trivial⟩

theorem a13463 : GoodAt (mkPar 12 5) tab12 [7, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13463 ⟨trivial, a13462, trivial⟩

theorem a13464 : GoodAt (mkPar 12 5) tab12 [0, 7, 8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0336.g13464 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13465 : GoodAt (mkPar 12 5) tab12 [7, 8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13465 ⟨trivial, a13464, trivial⟩

theorem a13466 : GoodAt (mkPar 12 5) tab12 [8, 5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 383 Block0336.g13466 ⟨trivial, a13465, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13467 : GoodAt (mkPar 12 5) tab12 [5, 1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 126 Block0336.g13467 ⟨a13466, a13463, trivial, trivial, trivial, trivial, trivial, trivial, a13455, trivial⟩

theorem a13468 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 6 Block0336.g13468 ⟨a13467, a13454, a13429, trivial, trivial, a13428, trivial⟩

theorem a13469 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0336.g13469 ⟨a13468, trivial, trivial⟩

theorem a13470 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0336.g13470 ⟨trivial, trivial, trivial⟩

theorem a13471 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 126 Block0336.g13471 ⟨trivial, trivial, trivial, trivial, trivial, trivial, a13470, trivial⟩

theorem a13472 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0336.g13472 ⟨a13471, trivial, trivial, trivial⟩

theorem a13473 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0336.g13473 ⟨a13472, trivial, trivial⟩

theorem a13474 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0336.g13474 ⟨trivial, a13473, trivial⟩

theorem a13475 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0336.g13475 ⟨trivial, trivial, trivial, trivial⟩

theorem a13476 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0336.g13476 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13477 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 254 Block0336.g13477 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, a13476, trivial⟩

theorem a13478 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0336.g13478 ⟨a13477, trivial, trivial, trivial, a13475, trivial⟩

theorem a13479 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0336.g13479 ⟨a13478, a13474, trivial⟩

theorem a13480 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13480 ⟨trivial, a13479, trivial⟩

theorem a13481 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0337.g13481 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13482 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0337.g13482 ⟨a13481, trivial, trivial⟩

theorem a13483 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13483 ⟨trivial, a13482, trivial⟩

theorem a13484 : GoodAt (mkPar 12 5) tab12 [2, 0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0337.g13484 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13485 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0337.g13485 ⟨a13484, trivial, a13483, trivial⟩

theorem a13486 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13486 ⟨trivial, a13485, trivial⟩

theorem a13487 : GoodAt (mkPar 12 5) tab12 [6, 2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 10 1023 Block0337.g13487 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13488 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 31 Block0337.g13488 ⟨a13487, a13486, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13489 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0337.g13489 ⟨a13488, a13480, trivial, trivial⟩

theorem a13490 : GoodAt (mkPar 12 5) tab12 [1, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0337.g13490 ⟨trivial, trivial, trivial⟩

theorem a13491 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0337.g13491 ⟨trivial, trivial, trivial, trivial⟩

theorem a13492 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0337.g13492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13493 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0337.g13493 ⟨a13492, a13491, trivial, trivial, trivial⟩

theorem a13494 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0337.g13494 ⟨a13493, trivial, trivial⟩

theorem a13495 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0337.g13495 ⟨trivial, trivial, trivial⟩

theorem a13496 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0337.g13496 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13497 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 14 Block0337.g13497 ⟨a13496, trivial, trivial, trivial, a13495, trivial⟩

theorem a13498 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0337.g13498 ⟨a13497, a13494, trivial⟩

theorem a13499 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0337.g13499 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13500 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0337.g13500 ⟨a13499, trivial, trivial⟩

theorem a13501 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0337.g13501 ⟨trivial, trivial, a13500, trivial⟩

theorem a13502 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0337.g13502 ⟨trivial, trivial, trivial⟩

theorem a13503 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0337.g13503 ⟨trivial, trivial, trivial⟩

theorem a13504 : GoodAt (mkPar 12 5) tab12 [1, 3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13504 ⟨trivial, a13503, trivial⟩

theorem a13505 : GoodAt (mkPar 12 5) tab12 [3, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 4 Block0337.g13505 ⟨trivial, a13504, a13502, trivial⟩

theorem a13506 : GoodAt (mkPar 12 5) tab12 [0, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0337.g13506 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13507 : GoodAt (mkPar 12 5) tab12 [5, 5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0337.g13507 ⟨trivial, trivial, trivial, trivial⟩

theorem a13508 : GoodAt (mkPar 12 5) tab12 [5, 2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 222 Block0337.g13508 ⟨trivial, trivial, a13507, trivial, trivial, trivial, trivial, a13506, trivial⟩

theorem a13509 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 22 Block0337.g13509 ⟨a13508, trivial, a13505, trivial, trivial, a13501, trivial⟩

theorem a13510 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0337.g13510 ⟨a13509, trivial, a13498, trivial⟩

theorem a13511 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13511 ⟨trivial, a13510, trivial⟩

theorem a13512 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0337.g13512 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13513 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0337.g13513 ⟨a13512, trivial, trivial, trivial, trivial⟩

theorem a13514 : GoodAt (mkPar 12 5) tab12 [0, 0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0337.g13514 ⟨trivial, trivial, trivial, trivial⟩

theorem a13515 : GoodAt (mkPar 12 5) tab12 [3, 0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0337.g13515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13516 : GoodAt (mkPar 12 5) tab12 [0, 5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0337.g13516 ⟨a13515, trivial, trivial, a13514, trivial⟩

theorem a13517 : GoodAt (mkPar 12 5) tab12 [5, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0337.g13517 ⟨trivial, a13516, trivial⟩

theorem a13518 : GoodAt (mkPar 12 5) tab12 [6, 3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 511 Block0337.g13518 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13519 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 30 Block0337.g13519 ⟨a13518, a13517, trivial, trivial, trivial, trivial, a13513, trivial⟩

theorem a13520 : GoodAt (mkPar 12 5) tab12 [0, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 1 Block0338.g13520 ⟨a13519, a13511, a13490, trivial, trivial⟩

theorem a13521 : GoodAt (mkPar 12 5) tab12 [0, 1, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0338.g13521 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13522 : GoodAt (mkPar 12 5) tab12 [1, 3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13522 ⟨trivial, a13521, trivial⟩

theorem a13523 : GoodAt (mkPar 12 5) tab12 [3, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0338.g13523 ⟨a13522, a13520, trivial⟩

theorem a13524 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0338.g13524 ⟨trivial, trivial, trivial⟩

theorem a13525 : GoodAt (mkPar 12 5) tab12 [2, 0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0338.g13525 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13526 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 2 Block0338.g13526 ⟨a13525, trivial, a13524, trivial⟩

theorem a13527 : GoodAt (mkPar 12 5) tab12 [2, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13527 ⟨trivial, a13526, trivial⟩

theorem a13528 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0338.g13528 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13529 : GoodAt (mkPar 12 5) tab12 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0338.g13529 ⟨a13528, a13527, trivial, trivial, trivial⟩

theorem a13530 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0338.g13530 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13531 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0338.g13531 ⟨a13530, trivial, trivial⟩

theorem a13532 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0338.g13532 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13533 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0338.g13533 ⟨a13532, a13531, trivial⟩

theorem a13534 : GoodAt (mkPar 12 5) tab12 [4, 3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0338.g13534 ⟨trivial, trivial, trivial, trivial⟩

theorem a13535 : GoodAt (mkPar 12 5) tab12 [3, 0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 111 Block0338.g13535 ⟨trivial, trivial, a13534, trivial, trivial, trivial, trivial, trivial⟩

theorem a13536 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0338.g13536 ⟨a13535, trivial, trivial, a13533, trivial⟩

theorem a13537 : GoodAt (mkPar 12 5) tab12 [3, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13537 ⟨trivial, a13536, trivial⟩

theorem a13538 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 8 255 Block0338.g13538 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13539 : GoodAt (mkPar 12 5) tab12 [0, 4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0338.g13539 ⟨a13538, a13537, trivial, trivial, trivial, trivial⟩

theorem a13540 : GoodAt (mkPar 12 5) tab12 [4, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13540 ⟨trivial, a13539, trivial⟩

theorem a13541 : GoodAt (mkPar 12 5) tab12 [0, 0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0338.g13541 ⟨trivial, trivial, trivial, trivial⟩

theorem a13542 : GoodAt (mkPar 12 5) tab12 [0, 4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 30 Block0338.g13542 ⟨trivial, trivial, trivial, trivial, a13541, trivial⟩

theorem a13543 : GoodAt (mkPar 12 5) tab12 [4, 0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13543 ⟨trivial, a13542, trivial⟩

theorem a13544 : GoodAt (mkPar 12 5) tab12 [0, 4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0338.g13544 ⟨trivial, a13543, trivial, trivial, trivial, trivial, trivial⟩

theorem a13545 : GoodAt (mkPar 12 5) tab12 [4, 5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0338.g13545 ⟨a13544, trivial⟩

theorem a13546 : GoodAt (mkPar 12 5) tab12 [5, 4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 47 Block0338.g13546 ⟨trivial, a13545, trivial, trivial, trivial, trivial, trivial⟩

theorem a13547 : GoodAt (mkPar 12 5) tab12 [4, 3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 14 Block0338.g13547 ⟨a13546, a13540, trivial, trivial, trivial, a13529, trivial⟩

theorem a13548 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0338.g13548 ⟨a13547, a13523, trivial, trivial, a13489, trivial⟩

theorem a13549 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 6 Block0338.g13549 ⟨a13548, trivial, trivial, a13469, trivial⟩

theorem a13550 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0338.g13550 ⟨a13549, a13421, trivial⟩

theorem a13551 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0338.g13551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13552 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0338.g13552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13553 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0338.g13553 ⟨a13552, a13551, trivial⟩

theorem a13554 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0338.g13554 ⟨a13553, trivial⟩

theorem a13555 : GoodAt (mkPar 12 5) tab12 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0338.g13555 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13556 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0338.g13556 ⟨trivial, a13555, trivial⟩

theorem a13557 : GoodAt (mkPar 12 5) tab12 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0338.g13557 ⟨a13556, trivial⟩

theorem a13558 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 1 Block0338.g13558 ⟨a13557, a13554, trivial, trivial⟩

theorem a13559 : GoodAt (mkPar 12 5) tab12 [0, 3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0338.g13559 ⟨trivial, trivial, trivial, trivial⟩

theorem a13560 : GoodAt (mkPar 12 5) tab12 [3, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13560 ⟨trivial, a13559, trivial⟩

theorem a13561 : GoodAt (mkPar 12 5) tab12 [4, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 7 127 Block0339.g13561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13562 : GoodAt (mkPar 12 5) tab12 [0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 7 Block0339.g13562 ⟨a13561, a13560, trivial, trivial, trivial, trivial⟩

theorem a13563 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0339.g13563 ⟨a13562, trivial⟩

theorem a13564 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0339.g13564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13565 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0339.g13565 ⟨a13564, trivial⟩

theorem a13566 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 3 Block0339.g13566 ⟨a13565, a13563, trivial, trivial, trivial⟩

theorem a13567 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13567 ⟨a13566, a13558, trivial⟩

theorem a13568 : GoodAt (mkPar 12 5) tab12 [0, 2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0339.g13568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13569 : GoodAt (mkPar 12 5) tab12 [2, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13569 ⟨trivial, a13568, trivial⟩

theorem a13570 : GoodAt (mkPar 12 5) tab12 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 11 Block0339.g13570 ⟨trivial, a13569, trivial, trivial, trivial⟩

theorem a13571 : GoodAt (mkPar 12 5) tab12 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 1 0 Block0339.g13571 ⟨a13570, trivial⟩

theorem a13572 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 23 Block0339.g13572 ⟨trivial, a13571, trivial, trivial, trivial, trivial⟩

theorem a13573 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0339.g13573 ⟨a13572, trivial, trivial, trivial⟩

theorem a13574 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13574 ⟨a13573, a13567, trivial⟩

theorem a13575 : GoodAt (mkPar 12 5) tab12 [2, 1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 31 Block0339.g13575 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13576 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 3 Block0339.g13576 ⟨a13575, trivial, trivial, trivial⟩

theorem a13577 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13577 ⟨a13576, a13574, trivial⟩

theorem a13578 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 6 63 Block0339.g13578 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13579 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 7 Block0339.g13579 ⟨a13578, trivial, trivial, trivial, trivial⟩

theorem a13580 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13580 ⟨a13579, a13577, trivial⟩

theorem a13581 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0339.g13581 ⟨trivial, trivial, trivial, trivial⟩

theorem a13582 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13582 ⟨trivial, a13581, trivial⟩

theorem a13583 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13583 ⟨trivial, a13582, trivial⟩

theorem a13584 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13584 ⟨trivial, a13583, trivial⟩

theorem a13585 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 6 Block0339.g13585 ⟨trivial, trivial, a13584, trivial⟩

theorem a13586 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0339.g13586 ⟨trivial, trivial, trivial⟩

theorem a13587 : GoodAt (mkPar 12 5) tab12 [0, 0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13587 ⟨trivial, a13586, trivial⟩

theorem a13588 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13588 ⟨trivial, a13587, trivial⟩

theorem a13589 : GoodAt (mkPar 12 5) tab12 [3, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 2 Block0339.g13589 ⟨trivial, a13588, trivial⟩

theorem a13590 : GoodAt (mkPar 12 5) tab12 [0, 4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0339.g13590 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13591 : GoodAt (mkPar 12 5) tab12 [4, 1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 9 510 Block0339.g13591 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, a13590, trivial⟩

theorem a13592 : GoodAt (mkPar 12 5) tab12 [1, 0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 5 6 Block0339.g13592 ⟨a13591, a13589, trivial, trivial, a13585, trivial⟩

theorem a13593 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13593 ⟨a13592, a13580, trivial⟩

theorem a13594 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0339.g13594 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13595 : GoodAt (mkPar 12 5) tab12 [0, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 1 Block0339.g13595 ⟨a13594, trivial, trivial⟩

theorem a13596 : GoodAt (mkPar 12 5) tab12 [1, 0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 4 15 Block0339.g13596 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13597 : GoodAt (mkPar 12 5) tab12 [0, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 0 Block0339.g13597 ⟨a13596, a13595, trivial⟩

theorem a13598 : GoodAt (mkPar 12 5) tab12 [0, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 3 7 Block0339.g13598 ⟨trivial, trivial, trivial, trivial⟩

theorem a13599 : GoodAt (mkPar 12 5) tab12 [0, 3, 1, 0, 1, 3, 1, 0, 0, 1, 0, 3, 1, 0, 1, 0] :=
  good_split _ _ 300 _ 2 3 Block0339.g13599 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5
