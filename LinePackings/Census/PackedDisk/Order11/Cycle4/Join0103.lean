module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order11
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0412
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0413
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0414
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Block0415
public import LinePackings.Census.PackedDisk.Order11.Cycle4.Join0102

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4

theorem a16480 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0412.g16480 ⟨a16479, trivial, trivial⟩

theorem a16481 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0412.g16481 ⟨trivial, trivial, trivial, trivial⟩

theorem a16482 : GoodAt (mkPar 11 4) tab11 [4, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16482 ⟨trivial, a16481, trivial⟩

theorem a16483 : GoodAt (mkPar 11 4) tab11 [5, 2, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0412.g16483 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16484 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 15 Block0412.g16484 ⟨a16483, a16482, trivial, trivial, trivial, trivial, trivial⟩

theorem a16485 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0412.g16485 ⟨a16484, trivial, a16480, trivial⟩

theorem a16486 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16486 ⟨a16485, a16478, trivial⟩

theorem a16487 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16487 ⟨trivial, a16486, trivial⟩

theorem a16488 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0412.g16488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16489 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0412.g16489 ⟨a16488, trivial, trivial, trivial⟩

theorem a16490 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0412.g16490 ⟨a16489, trivial, trivial⟩

theorem a16491 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0412.g16491 ⟨trivial, trivial, trivial⟩

theorem a16492 : GoodAt (mkPar 11 4) tab11 [4, 1, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0412.g16492 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16493 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0412.g16493 ⟨a16492, a16491, trivial, trivial, trivial, trivial⟩

theorem a16494 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16494 ⟨a16493, a16490, trivial⟩

theorem a16495 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0412.g16495 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16496 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0412.g16496 ⟨a16495, trivial, trivial, trivial⟩

theorem a16497 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0412.g16497 ⟨a16496, trivial, trivial⟩

theorem a16498 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16498 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16499 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0412.g16499 ⟨a16498, trivial, trivial⟩

theorem a16500 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16500 ⟨trivial, a16499, trivial⟩

theorem a16501 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16501 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16502 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0412.g16502 ⟨a16501, a16500, a16497, trivial⟩

theorem a16503 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16503 ⟨trivial, a16502, trivial⟩

theorem a16504 : GoodAt (mkPar 11 4) tab11 [0, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0412.g16504 ⟨trivial, trivial, trivial, trivial⟩

theorem a16505 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0412.g16505 ⟨trivial, trivial, trivial⟩

theorem a16506 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0412.g16506 ⟨trivial, trivial, trivial⟩

theorem a16507 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16507 ⟨trivial, a16506, trivial⟩

theorem a16508 : GoodAt (mkPar 11 4) tab11 [0, 5, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0412.g16508 ⟨trivial, a16507, trivial, a16505, trivial⟩

theorem a16509 : GoodAt (mkPar 11 4) tab11 [5, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16509 ⟨trivial, a16508, trivial⟩

theorem a16510 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16511 : GoodAt (mkPar 11 4) tab11 [5, 6, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16511 ⟨trivial, a16510, trivial⟩

theorem a16512 : GoodAt (mkPar 11 4) tab11 [6, 4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0412.g16512 ⟨trivial, a16511, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16513 : GoodAt (mkPar 11 4) tab11 [4, 2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 7 30 Block0412.g16513 ⟨a16512, a16509, trivial, trivial, trivial, trivial, a16504, trivial⟩

theorem a16514 : GoodAt (mkPar 11 4) tab11 [2, 0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 5 6 Block0412.g16514 ⟨a16513, a16503, trivial, trivial, a16494, trivial⟩

theorem a16515 : GoodAt (mkPar 11 4) tab11 [0, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0412.g16515 ⟨a16514, a16487, a16468, trivial⟩

theorem a16516 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0412.g16516 ⟨trivial, trivial, trivial, trivial⟩

theorem a16517 : GoodAt (mkPar 11 4) tab11 [1, 1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16517 ⟨trivial, a16516, trivial⟩

theorem a16518 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16518 ⟨a16517, a16515, trivial⟩

theorem a16519 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16519 ⟨a16518, a16445, trivial⟩

theorem a16520 : GoodAt (mkPar 11 4) tab11 [0, 5, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0413.g16520 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16521 : GoodAt (mkPar 11 4) tab11 [5, 1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16521 ⟨trivial, a16520, trivial⟩

theorem a16522 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0413.g16522 ⟨trivial, a16521, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16523 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0413.g16523 ⟨a16522, trivial, trivial⟩

theorem a16524 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16524 ⟨trivial, a16523, trivial⟩

theorem a16525 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0413.g16525 ⟨trivial, trivial, trivial, trivial⟩

theorem a16526 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16526 ⟨a16525, trivial⟩

theorem a16527 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0413.g16527 ⟨trivial, a16526, trivial, trivial⟩

theorem a16528 : GoodAt (mkPar 11 4) tab11 [0, 5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16528 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16529 : GoodAt (mkPar 11 4) tab11 [5, 2, 0, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16529 ⟨trivial, a16528, trivial⟩

theorem a16530 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0413.g16530 ⟨trivial, a16529, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16531 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 3 Block0413.g16531 ⟨a16530, trivial, trivial, trivial⟩

theorem a16532 : GoodAt (mkPar 11 4) tab11 [0, 6, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16532 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16533 : GoodAt (mkPar 11 4) tab11 [6, 1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16533 ⟨trivial, a16532, trivial⟩

theorem a16534 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0413.g16534 ⟨trivial, a16533, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16535 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0413.g16535 ⟨a16534, trivial, trivial⟩

theorem a16536 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16536 ⟨trivial, a16535, trivial⟩

theorem a16537 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0413.g16537 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16538 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16538 ⟨trivial, a16537, trivial⟩

theorem a16539 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0413.g16539 ⟨trivial, a16538, trivial, trivial, trivial, trivial⟩

theorem a16540 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0413.g16540 ⟨a16539, a16536, a16531, trivial⟩

theorem a16541 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16541 ⟨trivial, a16540, trivial⟩

theorem a16542 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0413.g16542 ⟨trivial, trivial, trivial, trivial⟩

theorem a16543 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 3, 4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0413.g16543 ⟨trivial, a16542, trivial, trivial, trivial⟩

theorem a16544 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16544 ⟨trivial, a16543, trivial⟩

theorem a16545 : GoodAt (mkPar 11 4) tab11 [0, 3, 4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0413.g16545 ⟨trivial, a16544, trivial, trivial, trivial⟩

theorem a16546 : GoodAt (mkPar 11 4) tab11 [3, 4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16546 ⟨a16545, trivial⟩

theorem a16547 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0413.g16547 ⟨trivial, a16546, trivial, trivial, trivial, trivial⟩

theorem a16548 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 4 Block0413.g16548 ⟨a16547, a16541, trivial, a16527, a16524, trivial⟩

theorem a16549 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16549 ⟨a16548, trivial⟩

theorem a16550 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16550 ⟨a16549, trivial⟩

theorem a16551 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0413.g16551 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16552 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0413.g16552 ⟨a16551, trivial, trivial⟩

theorem a16553 : GoodAt (mkPar 11 4) tab11 [0, 1, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16553 ⟨trivial, a16552, trivial⟩

theorem a16554 : GoodAt (mkPar 11 4) tab11 [1, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16554 ⟨trivial, trivial, a16553, trivial⟩

theorem a16555 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0413.g16555 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16556 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0413.g16556 ⟨a16555, trivial, trivial, trivial, trivial⟩

theorem a16557 : GoodAt (mkPar 11 4) tab11 [2, 0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0413.g16557 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16558 : GoodAt (mkPar 11 4) tab11 [0, 3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 2 Block0413.g16558 ⟨a16557, trivial, a16556, trivial⟩

theorem a16559 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16559 ⟨trivial, a16558, trivial⟩

theorem a16560 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0414.g16560 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16561 : GoodAt (mkPar 11 4) tab11 [0, 4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 14 Block0414.g16561 ⟨trivial, trivial, trivial, a16560, trivial⟩

theorem a16562 : GoodAt (mkPar 11 4) tab11 [4, 4, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16562 ⟨trivial, a16561, trivial⟩

theorem a16563 : GoodAt (mkPar 11 4) tab11 [4, 0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 47 Block0414.g16563 ⟨trivial, a16562, trivial, trivial, trivial, trivial, trivial⟩

theorem a16564 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 7 Block0414.g16564 ⟨a16563, a16559, trivial, trivial, trivial, trivial⟩

theorem a16565 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0414.g16565 ⟨a16564, trivial⟩

theorem a16566 : GoodAt (mkPar 11 4) tab11 [3, 0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0414.g16566 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16567 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 7 Block0414.g16567 ⟨a16566, trivial, trivial, trivial, trivial⟩

theorem a16568 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16568 ⟨trivial, trivial, a16567, trivial⟩

theorem a16569 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16569 ⟨trivial, a16568, trivial⟩

theorem a16570 : GoodAt (mkPar 11 4) tab11 [0, 6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0414.g16570 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16571 : GoodAt (mkPar 11 4) tab11 [6, 2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16571 ⟨trivial, a16570, trivial⟩

theorem a16572 : GoodAt (mkPar 11 4) tab11 [2, 0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0414.g16572 ⟨trivial, a16571, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16573 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0414.g16573 ⟨a16572, a16569, trivial, trivial⟩

theorem a16574 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16574 ⟨trivial, a16573, trivial⟩

theorem a16575 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0414.g16575 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16576 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16576 ⟨trivial, trivial, a16575, trivial⟩

theorem a16577 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16577 ⟨trivial, a16576, trivial⟩

theorem a16578 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 11 Block0414.g16578 ⟨trivial, a16577, trivial, trivial, trivial⟩

theorem a16579 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16579 ⟨trivial, a16578, trivial⟩

theorem a16580 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 95 Block0414.g16580 ⟨trivial, a16579, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16581 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 3 Block0414.g16581 ⟨a16580, a16574, trivial, trivial, trivial⟩

theorem a16582 : GoodAt (mkPar 11 4) tab11 [0, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0414.g16582 ⟨a16581, a16565, trivial⟩

theorem a16583 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0414.g16583 ⟨trivial, trivial, trivial⟩

theorem a16584 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 255 Block0414.g16584 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16585 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 2, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0414.g16585 ⟨a16584, trivial, trivial⟩

theorem a16586 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16586 ⟨trivial, a16585, trivial⟩

theorem a16587 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 5 Block0414.g16587 ⟨trivial, a16586, trivial, trivial⟩

theorem a16588 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16588 ⟨trivial, a16587, trivial⟩

theorem a16589 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0414.g16589 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16590 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16590 ⟨trivial, a16589, trivial⟩

theorem a16591 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 8 191 Block0414.g16591 ⟨trivial, a16590, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16592 : GoodAt (mkPar 11 4) tab11 [1, 0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 2 Block0414.g16592 ⟨a16591, a16588, trivial, a16583, trivial⟩

theorem a16593 : GoodAt (mkPar 11 4) tab11 [0, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0414.g16593 ⟨a16592, a16582, trivial⟩

theorem a16594 : GoodAt (mkPar 11 4) tab11 [1, 2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0414.g16594 ⟨trivial, trivial, trivial⟩

theorem a16595 : GoodAt (mkPar 11 4) tab11 [2, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0414.g16595 ⟨a16594, a16593, trivial⟩

theorem a16596 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0414.g16596 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16597 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 1 0 Block0414.g16597 ⟨a16596, trivial⟩

theorem a16598 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0414.g16598 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16599 : GoodAt (mkPar 11 4) tab11 [0, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0414.g16599 ⟨a16598, a16597, trivial⟩

theorem a16600 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0415.g16600 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16601 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0415.g16601 ⟨a16600, trivial, trivial⟩

theorem a16602 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16602 ⟨trivial, a16601, trivial⟩

theorem a16603 : GoodAt (mkPar 11 4) tab11 [1, 0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16603 ⟨trivial, a16602, trivial⟩

theorem a16604 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 4 Block0415.g16604 ⟨trivial, a16603, a16599, trivial⟩

theorem a16605 : GoodAt (mkPar 11 4) tab11 [2, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16606 : GoodAt (mkPar 11 4) tab11 [0, 0, 4, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16606 ⟨trivial, trivial, trivial⟩

theorem a16607 : GoodAt (mkPar 11 4) tab11 [0, 4, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0415.g16607 ⟨trivial, trivial, a16606, trivial⟩

theorem a16608 : GoodAt (mkPar 11 4) tab11 [4, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0415.g16608 ⟨trivial, trivial, a16607, trivial⟩

theorem a16609 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16609 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16610 : GoodAt (mkPar 11 4) tab11 [0, 0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 1 Block0415.g16610 ⟨a16609, trivial, trivial⟩

theorem a16611 : GoodAt (mkPar 11 4) tab11 [0, 3, 1, 0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16611 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16612 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16612 ⟨trivial, a16611, trivial⟩

theorem a16613 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0415.g16613 ⟨trivial, a16612, trivial, trivial, trivial, trivial⟩

theorem a16614 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0415.g16614 ⟨a16613, a16610, trivial⟩

theorem a16615 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16615 ⟨trivial, trivial, trivial, trivial⟩

theorem a16616 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16616 ⟨trivial, a16615, trivial⟩

theorem a16617 : GoodAt (mkPar 11 4) tab11 [1, 0, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16617 ⟨trivial, a16616, trivial⟩

theorem a16618 : GoodAt (mkPar 11 4) tab11 [2, 0, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 127 Block0415.g16618 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16619 : GoodAt (mkPar 11 4) tab11 [0, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 1 Block0415.g16619 ⟨a16618, a16617, trivial, trivial⟩

theorem a16620 : GoodAt (mkPar 11 4) tab11 [1, 0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 31 Block0415.g16620 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16621 : GoodAt (mkPar 11 4) tab11 [0, 1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 0 Block0415.g16621 ⟨a16620, a16619, trivial⟩

theorem a16622 : GoodAt (mkPar 11 4) tab11 [1, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16622 ⟨trivial, a16621, trivial⟩

theorem a16623 : GoodAt (mkPar 11 4) tab11 [0, 3, 2, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16623 ⟨trivial, trivial, trivial, trivial⟩

theorem a16624 : GoodAt (mkPar 11 4) tab11 [3, 2, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16624 ⟨trivial, a16623, trivial⟩

theorem a16625 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 5 23 Block0415.g16625 ⟨trivial, a16624, trivial, trivial, trivial, trivial⟩

theorem a16626 : GoodAt (mkPar 11 4) tab11 [0, 5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 0 Block0415.g16626 ⟨a16625, a16622, a16614, trivial⟩

theorem a16627 : GoodAt (mkPar 11 4) tab11 [5, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16627 ⟨trivial, a16626, trivial⟩

theorem a16628 : GoodAt (mkPar 11 4) tab11 [0, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16628 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16629 : GoodAt (mkPar 11 4) tab11 [2, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16629 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16630 : GoodAt (mkPar 11 4) tab11 [0, 4, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16630 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16631 : GoodAt (mkPar 11 4) tab11 [4, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 6 Block0415.g16631 ⟨trivial, trivial, a16630, trivial⟩

theorem a16632 : GoodAt (mkPar 11 4) tab11 [0, 0, 5, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16632 ⟨trivial, trivial, trivial, trivial⟩

theorem a16633 : GoodAt (mkPar 11 4) tab11 [0, 2, 0, 5, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16633 ⟨trivial, trivial, trivial, trivial⟩

theorem a16634 : GoodAt (mkPar 11 4) tab11 [2, 0, 5, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16634 ⟨trivial, a16633, trivial⟩

theorem a16635 : GoodAt (mkPar 11 4) tab11 [0, 5, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 4 10 Block0415.g16635 ⟨trivial, a16634, trivial, a16632, trivial⟩

theorem a16636 : GoodAt (mkPar 11 4) tab11 [5, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16636 ⟨trivial, a16635, trivial⟩

theorem a16637 : GoodAt (mkPar 11 4) tab11 [6, 6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16637 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16638 : GoodAt (mkPar 11 4) tab11 [6, 3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 10 Block0415.g16638 ⟨a16637, a16636, a16631, trivial, a16629, trivial, a16628, trivial⟩

theorem a16639 : GoodAt (mkPar 11 4) tab11 [3, 1, 0, 0, 3, 1, 0, 1] :=
  good_split _ _ 300 _ 7 10 Block0415.g16639 ⟨a16638, a16627, a16608, trivial, a16605, trivial, a16604, trivial⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4
