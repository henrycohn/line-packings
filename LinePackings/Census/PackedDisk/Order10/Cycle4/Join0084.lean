module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0336
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0337
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0338
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0339
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0083

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a13440 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13440 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13441 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13441 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13442 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13442 ⟨trivial, a13441, trivial⟩

theorem a13443 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13443 ⟨trivial, a13442, trivial⟩

theorem a13444 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13444 ⟨trivial, a13443, trivial⟩

theorem a13445 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0336.g13445 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13446 : GoodAt (mkPar 10 4) tab10 [0, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0336.g13446 ⟨a13445, a13444, a13440, a13439, a13438, trivial⟩

theorem a13447 : GoodAt (mkPar 10 4) tab10 [0, 6, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13447 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13448 : GoodAt (mkPar 10 4) tab10 [6, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0336.g13448 ⟨trivial, trivial, a13447, trivial⟩

theorem a13449 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0336.g13449 ⟨trivial, trivial, trivial⟩

theorem a13450 : GoodAt (mkPar 10 4) tab10 [0, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0336.g13450 ⟨trivial, a13449, trivial, trivial⟩

theorem a13451 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13451 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13452 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13452 ⟨trivial, a13451, trivial⟩

theorem a13453 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0336.g13453 ⟨trivial, trivial, a13452, trivial⟩

theorem a13454 : GoodAt (mkPar 10 4) tab10 [3, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13454 ⟨trivial, a13453, trivial⟩

theorem a13455 : GoodAt (mkPar 10 4) tab10 [4, 0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0336.g13455 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13456 : GoodAt (mkPar 10 4) tab10 [0, 7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0336.g13456 ⟨a13455, a13454, trivial, trivial, a13450, trivial⟩

theorem a13457 : GoodAt (mkPar 10 4) tab10 [7, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13457 ⟨trivial, a13456, trivial⟩

theorem a13458 : GoodAt (mkPar 10 4) tab10 [8, 4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 511 Block0336.g13458 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13459 : GoodAt (mkPar 10 4) tab10 [4, 0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 9 62 Block0336.g13459 ⟨a13458, a13457, a13448, trivial, trivial, trivial, trivial, trivial, a13446, trivial⟩

theorem a13460 : GoodAt (mkPar 10 4) tab10 [0, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 0 Block0336.g13460 ⟨a13459, a13437, a13390, a13384, a13383, trivial⟩

theorem a13461 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0336.g13461 ⟨trivial, trivial, trivial, trivial⟩

theorem a13462 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0336.g13462 ⟨a13461, trivial⟩

theorem a13463 : GoodAt (mkPar 10 4) tab10 [0, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0336.g13463 ⟨a13462, trivial, trivial⟩

theorem a13464 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0336.g13464 ⟨trivial, trivial, trivial, trivial⟩

theorem a13465 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0336.g13465 ⟨trivial, trivial, trivial, trivial⟩

theorem a13466 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0336.g13466 ⟨trivial, trivial, trivial, trivial⟩

theorem a13467 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0336.g13467 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13468 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0336.g13468 ⟨a13467, a13466, trivial, trivial, trivial⟩

theorem a13469 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13469 ⟨trivial, a13468, trivial⟩

theorem a13470 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13470 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13471 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0336.g13471 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13472 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13472 ⟨trivial, a13471, trivial⟩

theorem a13473 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0336.g13473 ⟨trivial, a13472, trivial, trivial, trivial, a13470, trivial⟩

theorem a13474 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0336.g13474 ⟨a13473, a13469, a13465, a13464, trivial⟩

theorem a13475 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0336.g13475 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13476 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13476 ⟨trivial, a13475, trivial⟩

theorem a13477 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0336.g13477 ⟨trivial, a13476, trivial⟩

theorem a13478 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0336.g13478 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13479 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0336.g13479 ⟨a13478, trivial, trivial, trivial, trivial⟩

theorem a13480 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0337.g13480 ⟨trivial, a13479, trivial⟩

theorem a13481 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0337.g13481 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13482 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 1 Block0337.g13482 ⟨a13481, a13480, a13477, trivial, trivial⟩

theorem a13483 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0337.g13483 ⟨trivial, a13482, trivial⟩

theorem a13484 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0337.g13484 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13485 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0337.g13485 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13486 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0337.g13486 ⟨trivial, a13485, trivial⟩

theorem a13487 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0337.g13487 ⟨trivial, a13486, trivial, trivial, trivial, a13484, trivial⟩

theorem a13488 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0337.g13488 ⟨a13487, a13483, a13474, trivial⟩

theorem a13489 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0337.g13489 ⟨trivial, trivial, trivial, trivial⟩

theorem a13490 : GoodAt (mkPar 10 4) tab10 [1, 1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0337.g13490 ⟨a13489, trivial⟩

theorem a13491 : GoodAt (mkPar 10 4) tab10 [1, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0337.g13491 ⟨a13490, a13488, trivial⟩

theorem a13492 : GoodAt (mkPar 10 4) tab10 [0, 2, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0337.g13492 ⟨trivial, trivial, trivial, trivial⟩

theorem a13493 : GoodAt (mkPar 10 4) tab10 [0, 2, 2, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0337.g13493 ⟨trivial, trivial, trivial, trivial⟩

theorem a13494 : GoodAt (mkPar 10 4) tab10 [2, 2, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0337.g13494 ⟨a13493, trivial⟩

theorem a13495 : GoodAt (mkPar 10 4) tab10 [2, 3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0337.g13495 ⟨trivial, a13494, trivial, a13492, trivial⟩

theorem a13496 : GoodAt (mkPar 10 4) tab10 [3, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0337.g13496 ⟨a13495, a13491, a13463, trivial⟩

theorem a13497 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0337.g13497 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13498 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0337.g13498 ⟨a13497, trivial⟩

theorem a13499 : GoodAt (mkPar 10 4) tab10 [0, 4, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0337.g13499 ⟨a13498, trivial⟩

theorem a13500 : GoodAt (mkPar 10 4) tab10 [1, 4, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0337.g13500 ⟨trivial, trivial, trivial, trivial⟩

theorem a13501 : GoodAt (mkPar 10 4) tab10 [4, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0337.g13501 ⟨a13500, a13499, trivial⟩

theorem a13502 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0337.g13502 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13503 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0337.g13503 ⟨trivial, trivial, a13502, trivial⟩

theorem a13504 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0337.g13504 ⟨trivial, a13503, trivial⟩

theorem a13505 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0337.g13505 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13506 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0337.g13506 ⟨a13505, a13504, trivial, trivial, trivial⟩

theorem a13507 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0337.g13507 ⟨a13506, trivial, trivial⟩

theorem a13508 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0337.g13508 ⟨trivial, trivial, trivial⟩

theorem a13509 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0337.g13509 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13510 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0337.g13510 ⟨a13509, a13508, trivial⟩

theorem a13511 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0337.g13511 ⟨trivial, trivial, trivial, trivial⟩

theorem a13512 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0337.g13512 ⟨a13511, trivial, a13510, trivial⟩

theorem a13513 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0337.g13513 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13514 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0337.g13514 ⟨a13513, trivial, trivial, trivial, trivial⟩

theorem a13515 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0337.g13515 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13516 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0337.g13516 ⟨a13515, trivial, a13514, trivial⟩

theorem a13517 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0337.g13517 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13518 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0337.g13518 ⟨a13517, trivial, trivial, trivial⟩

theorem a13519 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0337.g13519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13520 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0338.g13520 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13521 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0338.g13521 ⟨a13520, trivial, a13519, trivial⟩

theorem a13522 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13522 ⟨trivial, a13521, trivial⟩

theorem a13523 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0338.g13523 ⟨trivial, a13522, a13518, trivial⟩

theorem a13524 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0338.g13524 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13525 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0338.g13525 ⟨trivial, trivial, trivial, a13524, trivial⟩

theorem a13526 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13526 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13527 : GoodAt (mkPar 10 4) tab10 [0, 1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13527 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13528 : GoodAt (mkPar 10 4) tab10 [1, 4, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13528 ⟨trivial, a13527, trivial⟩

theorem a13529 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0338.g13529 ⟨trivial, a13528, a13526, trivial⟩

theorem a13530 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0338.g13530 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13531 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0338.g13531 ⟨trivial, trivial, a13530, trivial⟩

theorem a13532 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13532 ⟨trivial, a13531, trivial⟩

theorem a13533 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0338.g13533 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13534 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 14 Block0338.g13534 ⟨a13533, a13532, a13529, trivial, trivial, trivial, a13525, trivial⟩

theorem a13535 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0338.g13535 ⟨a13534, a13523, a13516, trivial⟩

theorem a13536 : GoodAt (mkPar 10 4) tab10 [0, 1, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0338.g13536 ⟨trivial, trivial, trivial, trivial⟩

theorem a13537 : GoodAt (mkPar 10 4) tab10 [1, 2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13537 ⟨trivial, a13536, trivial⟩

theorem a13538 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0338.g13538 ⟨a13537, a13535, trivial⟩

theorem a13539 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13539 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13540 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0338.g13540 ⟨trivial, trivial, a13539, trivial⟩

theorem a13541 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13541 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13542 : GoodAt (mkPar 10 4) tab10 [2, 0, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0338.g13542 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13543 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0338.g13543 ⟨a13542, a13541, a13540, trivial⟩

theorem a13544 : GoodAt (mkPar 10 4) tab10 [2, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13544 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13545 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0338.g13545 ⟨trivial, trivial, trivial, trivial⟩

theorem a13546 : GoodAt (mkPar 10 4) tab10 [3, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0338.g13546 ⟨trivial, trivial, a13545, trivial⟩

theorem a13547 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0338.g13547 ⟨trivial, trivial, trivial, trivial⟩

theorem a13548 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13548 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13549 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0338.g13549 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13550 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0338.g13550 ⟨trivial, trivial, a13549, trivial⟩

theorem a13551 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13551 ⟨trivial, a13550, trivial⟩

theorem a13552 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0338.g13552 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13553 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0338.g13553 ⟨a13552, a13551, a13548, a13547, trivial⟩

theorem a13554 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0338.g13554 ⟨trivial, a13553, trivial⟩

theorem a13555 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0338.g13555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13556 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 2 Block0338.g13556 ⟨a13555, a13554, a13546, a13544, trivial, a13543, trivial⟩

theorem a13557 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 0 Block0338.g13557 ⟨a13556, a13538, a13512, a13507, trivial⟩

theorem a13558 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0338.g13558 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13559 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0338.g13559 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13560 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0339.g13560 ⟨a13559, trivial, trivial⟩

theorem a13561 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0339.g13561 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13562 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0339.g13562 ⟨a13561, trivial, a13560, trivial⟩

theorem a13563 : GoodAt (mkPar 10 4) tab10 [2, 2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13563 ⟨trivial, trivial, trivial, trivial⟩

theorem a13564 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0339.g13564 ⟨a13563, trivial, a13562, trivial⟩

theorem a13565 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13565 ⟨trivial, trivial, trivial, trivial⟩

theorem a13566 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0339.g13566 ⟨trivial, a13565, trivial, trivial, trivial⟩

theorem a13567 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0339.g13567 ⟨a13566, trivial, trivial⟩

theorem a13568 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0339.g13568 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13569 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0339.g13569 ⟨a13568, trivial, trivial, trivial⟩

theorem a13570 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0339.g13570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13571 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0339.g13571 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13572 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0339.g13572 ⟨a13571, trivial, a13570, trivial⟩

theorem a13573 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13573 ⟨trivial, a13572, trivial⟩

theorem a13574 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0339.g13574 ⟨trivial, a13573, a13569, trivial⟩

theorem a13575 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13575 ⟨trivial, trivial, trivial, trivial⟩

theorem a13576 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0339.g13576 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13577 : GoodAt (mkPar 10 4) tab10 [1, 3, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13577 ⟨trivial, a13576, trivial⟩

theorem a13578 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0339.g13578 ⟨trivial, a13577, trivial, trivial⟩

theorem a13579 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13579 ⟨trivial, trivial, trivial, trivial⟩

theorem a13580 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13580 ⟨trivial, a13579, trivial⟩

theorem a13581 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0339.g13581 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13582 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 6 Block0339.g13582 ⟨a13581, a13580, a13578, trivial, trivial, a13575, trivial⟩

theorem a13583 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0339.g13583 ⟨a13582, a13574, a13567, trivial⟩

theorem a13584 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13584 ⟨trivial, trivial, trivial, trivial⟩

theorem a13585 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0339.g13585 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13586 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0339.g13586 ⟨a13585, trivial, a13584, trivial⟩

theorem a13587 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0339.g13587 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13588 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0339.g13588 ⟨a13587, trivial, trivial, trivial⟩

theorem a13589 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0339.g13589 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a13590 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0339.g13590 ⟨a13589, trivial, trivial, trivial⟩

theorem a13591 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13591 ⟨trivial, a13590, trivial⟩

theorem a13592 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0339.g13592 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13593 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0339.g13593 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a13594 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13594 ⟨trivial, a13593, trivial⟩

theorem a13595 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 6 46 Block0339.g13595 ⟨trivial, a13594, trivial, trivial, trivial, a13592, trivial⟩

theorem a13596 : GoodAt (mkPar 10 4) tab10 [0, 1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0339.g13596 ⟨a13595, a13591, a13588, trivial⟩

theorem a13597 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0339.g13597 ⟨trivial, a13596, trivial⟩

theorem a13598 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0339.g13598 ⟨trivial, trivial, trivial, trivial⟩

theorem a13599 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 0, 5, 6, 5, 2, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0339.g13599 ⟨a13598, a13597, a13586, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
