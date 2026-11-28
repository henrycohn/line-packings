module

public import LinePackings.Census.PackedDisk.Sound
public import LinePackings.Census.PackedDisk.Tables.Order10
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0412
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0413
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0414
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Block0415
public import LinePackings.Census.PackedDisk.Order10.Cycle4.Join0102

/-! # Coverage of the disk census cuts

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4

theorem a16480 : GoodAt (mkPar 10 4) tab10 [0, 3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0412.g16480 ⟨a16479, a16475, trivial, trivial, trivial, trivial⟩

theorem a16481 : GoodAt (mkPar 10 4) tab10 [3, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16481 ⟨trivial, a16480, trivial⟩

theorem a16482 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0412.g16482 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16483 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0412.g16483 ⟨trivial, trivial, a16482, trivial⟩

theorem a16484 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0412.g16484 ⟨trivial, trivial, a16483, trivial⟩

theorem a16485 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16485 ⟨trivial, a16484, trivial⟩

theorem a16486 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0412.g16486 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16487 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0412.g16487 ⟨a16486, a16485, trivial, trivial, trivial, trivial⟩

theorem a16488 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0412.g16488 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16489 : GoodAt (mkPar 10 4) tab10 [0, 2, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0412.g16489 ⟨a16488, trivial⟩

theorem a16490 : GoodAt (mkPar 10 4) tab10 [2, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16490 ⟨trivial, a16489, trivial⟩

theorem a16491 : GoodAt (mkPar 10 4) tab10 [4, 0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0412.g16491 ⟨trivial, trivial, trivial⟩

theorem a16492 : GoodAt (mkPar 10 4) tab10 [0, 3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0412.g16492 ⟨trivial, a16491, trivial, trivial, trivial, trivial, trivial⟩

theorem a16493 : GoodAt (mkPar 10 4) tab10 [3, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16493 ⟨trivial, a16492, trivial⟩

theorem a16494 : GoodAt (mkPar 10 4) tab10 [4, 4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16494 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16495 : GoodAt (mkPar 10 4) tab10 [4, 3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0412.g16495 ⟨a16494, a16493, a16490, trivial, a16487, trivial⟩

theorem a16496 : GoodAt (mkPar 10 4) tab10 [3, 1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 2 Block0412.g16496 ⟨a16495, a16481, a16471, trivial, a16464, trivial⟩

theorem a16497 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 2 Block0412.g16497 ⟨a16496, a16443, trivial, a16422, trivial⟩

theorem a16498 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16498 ⟨a16497, a16387, trivial⟩

theorem a16499 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0412.g16499 ⟨trivial, trivial, trivial, trivial⟩

theorem a16500 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16500 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16501 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16501 ⟨a16500, a16499, trivial⟩

theorem a16502 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16502 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16503 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16503 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16504 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0412.g16504 ⟨a16503, trivial, a16502, trivial⟩

theorem a16505 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0412.g16505 ⟨a16504, trivial⟩

theorem a16506 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16506 ⟨trivial, a16505, trivial⟩

theorem a16507 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16507 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16508 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16508 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16509 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 6 Block0412.g16509 ⟨a16508, trivial, trivial, a16507, trivial⟩

theorem a16510 : GoodAt (mkPar 10 4) tab10 [1, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16510 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16511 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16511 ⟨a16510, a16509, trivial⟩

theorem a16512 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0412.g16512 ⟨trivial, trivial, trivial, trivial⟩

theorem a16513 : GoodAt (mkPar 10 4) tab10 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 30 Block0412.g16513 ⟨trivial, trivial, trivial, trivial, a16512, trivial⟩

theorem a16514 : GoodAt (mkPar 10 4) tab10 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0412.g16514 ⟨a16513, a16511, trivial⟩

theorem a16515 : GoodAt (mkPar 10 4) tab10 [4, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0412.g16515 ⟨trivial, a16514, trivial⟩

theorem a16516 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0412.g16516 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16517 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0412.g16517 ⟨a16516, trivial⟩

theorem a16518 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0412.g16518 ⟨trivial, trivial, a16517, trivial⟩

theorem a16519 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0412.g16519 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16520 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16520 ⟨trivial, trivial, a16519, trivial⟩

theorem a16521 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16521 ⟨trivial, trivial, a16520, trivial⟩

theorem a16522 : GoodAt (mkPar 10 4) tab10 [5, 5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16522 ⟨trivial, a16521, trivial⟩

theorem a16523 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0413.g16523 ⟨trivial, a16522, trivial, trivial, trivial, trivial, a16518, trivial⟩

theorem a16524 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0413.g16524 ⟨a16523, a16515, trivial, trivial, trivial, a16506, trivial⟩

theorem a16525 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0413.g16525 ⟨a16524, a16501, trivial, trivial⟩

theorem a16526 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16526 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16527 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0413.g16527 ⟨a16526, trivial, trivial⟩

theorem a16528 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0413.g16528 ⟨trivial, trivial, trivial⟩

theorem a16529 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0413.g16529 ⟨trivial, trivial, trivial, a16528, trivial⟩

theorem a16530 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16530 ⟨trivial, a16529, trivial⟩

theorem a16531 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16531 ⟨trivial, trivial, a16530, trivial⟩

theorem a16532 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0413.g16532 ⟨trivial, trivial, trivial, trivial⟩

theorem a16533 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0413.g16533 ⟨trivial, trivial, trivial, a16532, trivial⟩

theorem a16534 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16534 ⟨trivial, a16533, trivial⟩

theorem a16535 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16535 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16536 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0413.g16536 ⟨a16535, a16534, trivial⟩

theorem a16537 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16537 ⟨trivial, a16536, trivial⟩

theorem a16538 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16538 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16539 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16539 ⟨trivial, trivial, a16538, trivial⟩

theorem a16540 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0413.g16540 ⟨trivial, trivial, trivial, a16539, trivial⟩

theorem a16541 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0413.g16541 ⟨trivial, trivial, trivial, trivial⟩

theorem a16542 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16542 ⟨trivial, trivial, a16541, trivial⟩

theorem a16543 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16543 ⟨trivial, a16542, trivial⟩

theorem a16544 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 190 Block0413.g16544 ⟨trivial, a16543, trivial, trivial, trivial, trivial, trivial, a16540, trivial⟩

theorem a16545 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0413.g16545 ⟨a16544, a16537, trivial, trivial, trivial, trivial, a16531, trivial⟩

theorem a16546 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 1 Block0413.g16546 ⟨a16545, a16527, trivial, trivial⟩

theorem a16547 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0413.g16547 ⟨trivial, trivial, trivial⟩

theorem a16548 : GoodAt (mkPar 10 4) tab10 [1, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0413.g16548 ⟨a16547, a16546, trivial⟩

theorem a16549 : GoodAt (mkPar 10 4) tab10 [1, 1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0413.g16549 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16550 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 1 Block0413.g16550 ⟨a16549, trivial, trivial⟩

theorem a16551 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0413.g16551 ⟨trivial, trivial, trivial, trivial⟩

theorem a16552 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0413.g16552 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16553 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0413.g16553 ⟨a16552, trivial, a16551, trivial⟩

theorem a16554 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16554 ⟨a16553, trivial⟩

theorem a16555 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16555 ⟨trivial, a16554, trivial⟩

theorem a16556 : GoodAt (mkPar 10 4) tab10 [2, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0413.g16556 ⟨trivial, a16555, trivial⟩

theorem a16557 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0413.g16557 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16558 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0413.g16558 ⟨a16557, trivial⟩

theorem a16559 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0413.g16559 ⟨trivial, trivial, a16558, trivial⟩

theorem a16560 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0414.g16560 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16561 : GoodAt (mkPar 10 4) tab10 [0, 0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0414.g16561 ⟨a16560, trivial⟩

theorem a16562 : GoodAt (mkPar 10 4) tab10 [0, 5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16562 ⟨trivial, trivial, a16561, trivial⟩

theorem a16563 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16563 ⟨trivial, a16562, trivial⟩

theorem a16564 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0414.g16564 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16565 : GoodAt (mkPar 10 4) tab10 [3, 0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 30 Block0414.g16565 ⟨a16564, a16563, trivial, trivial, trivial, trivial, a16559, trivial⟩

theorem a16566 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0414.g16566 ⟨a16565, a16556, a16550, trivial, trivial⟩

theorem a16567 : GoodAt (mkPar 10 4) tab10 [0, 3, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0414.g16567 ⟨trivial, trivial, trivial, trivial⟩

theorem a16568 : GoodAt (mkPar 10 4) tab10 [3, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16568 ⟨trivial, a16567, trivial⟩

theorem a16569 : GoodAt (mkPar 10 4) tab10 [1, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0414.g16569 ⟨trivial, trivial, trivial, trivial⟩

theorem a16570 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0414.g16570 ⟨trivial, trivial, trivial, trivial⟩

theorem a16571 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 14 Block0414.g16571 ⟨trivial, trivial, trivial, a16570, trivial⟩

theorem a16572 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16572 ⟨trivial, a16571, trivial⟩

theorem a16573 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0414.g16573 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16574 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0414.g16574 ⟨a16573, a16572, trivial⟩

theorem a16575 : GoodAt (mkPar 10 4) tab10 [2, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16575 ⟨trivial, a16574, trivial⟩

theorem a16576 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0414.g16576 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16577 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16577 ⟨trivial, a16576, trivial⟩

theorem a16578 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16578 ⟨trivial, trivial, a16577, trivial⟩

theorem a16579 : GoodAt (mkPar 10 4) tab10 [0, 0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0414.g16579 ⟨trivial, trivial, trivial, trivial⟩

theorem a16580 : GoodAt (mkPar 10 4) tab10 [0, 6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16580 ⟨trivial, trivial, a16579, trivial⟩

theorem a16581 : GoodAt (mkPar 10 4) tab10 [6, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16581 ⟨trivial, a16580, trivial⟩

theorem a16582 : GoodAt (mkPar 10 4) tab10 [7, 3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0414.g16582 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16583 : GoodAt (mkPar 10 4) tab10 [3, 0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0414.g16583 ⟨a16582, a16581, trivial, trivial, trivial, trivial, trivial, a16578, trivial⟩

theorem a16584 : GoodAt (mkPar 10 4) tab10 [0, 5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 1 Block0414.g16584 ⟨a16583, a16575, a16569, trivial, trivial⟩

theorem a16585 : GoodAt (mkPar 10 4) tab10 [5, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16585 ⟨trivial, a16584, trivial⟩

theorem a16586 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0414.g16586 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16587 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0414.g16587 ⟨a16586, trivial⟩

theorem a16588 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16588 ⟨trivial, trivial, a16587, trivial⟩

theorem a16589 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16589 ⟨trivial, a16588, trivial⟩

theorem a16590 : GoodAt (mkPar 10 4) tab10 [0, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0414.g16590 ⟨trivial, a16589, trivial, trivial, trivial, trivial⟩

theorem a16591 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 31 Block0414.g16591 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16592 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16592 ⟨trivial, a16591, trivial⟩

theorem a16593 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0414.g16593 ⟨trivial, trivial, a16592, trivial⟩

theorem a16594 : GoodAt (mkPar 10 4) tab10 [3, 0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16594 ⟨trivial, a16593, trivial⟩

theorem a16595 : GoodAt (mkPar 10 4) tab10 [0, 6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 23 Block0414.g16595 ⟨trivial, a16594, trivial, trivial, trivial, trivial⟩

theorem a16596 : GoodAt (mkPar 10 4) tab10 [6, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0414.g16596 ⟨trivial, a16595, trivial⟩

theorem a16597 : GoodAt (mkPar 10 4) tab10 [7, 6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0414.g16597 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16598 : GoodAt (mkPar 10 4) tab10 [6, 2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 62 Block0414.g16598 ⟨a16597, a16596, trivial, trivial, trivial, trivial, trivial, a16590, trivial⟩

theorem a16599 : GoodAt (mkPar 10 4) tab10 [2, 0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 22 Block0414.g16599 ⟨a16598, a16585, trivial, a16568, trivial, trivial, a16566, trivial⟩

theorem a16600 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 0 Block0415.g16600 ⟨a16599, a16548, a16525, trivial⟩

theorem a16601 : GoodAt (mkPar 10 4) tab10 [0, 2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16601 ⟨trivial, trivial, trivial⟩

theorem a16602 : GoodAt (mkPar 10 4) tab10 [2, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16602 ⟨trivial, a16601, trivial⟩

theorem a16603 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16603 ⟨trivial, trivial, trivial, trivial⟩

theorem a16604 : GoodAt (mkPar 10 4) tab10 [0, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16604 ⟨trivial, a16603, trivial⟩

theorem a16605 : GoodAt (mkPar 10 4) tab10 [0, 0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16605 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16606 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0415.g16606 ⟨trivial, trivial, a16605, trivial⟩

theorem a16607 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16607 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16608 : GoodAt (mkPar 10 4) tab10 [1, 0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 14 Block0415.g16608 ⟨a16607, trivial, trivial, trivial, a16606, trivial⟩

theorem a16609 : GoodAt (mkPar 10 4) tab10 [0, 2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0415.g16609 ⟨a16608, a16604, trivial⟩

theorem a16610 : GoodAt (mkPar 10 4) tab10 [2, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16610 ⟨trivial, a16609, trivial⟩

theorem a16611 : GoodAt (mkPar 10 4) tab10 [0, 0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 7 Block0415.g16611 ⟨trivial, trivial, trivial, trivial⟩

theorem a16612 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 1 0 Block0415.g16612 ⟨a16611, trivial⟩

theorem a16613 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16613 ⟨trivial, a16612, trivial⟩

theorem a16614 : GoodAt (mkPar 10 4) tab10 [0, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16614 ⟨trivial, trivial, trivial⟩

theorem a16615 : GoodAt (mkPar 10 4) tab10 [2, 0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16615 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16616 : GoodAt (mkPar 10 4) tab10 [0, 4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 2 Block0415.g16616 ⟨a16615, trivial, a16614, trivial⟩

theorem a16617 : GoodAt (mkPar 10 4) tab10 [4, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16617 ⟨trivial, a16616, trivial⟩

theorem a16618 : GoodAt (mkPar 10 4) tab10 [0, 4, 5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 15 Block0415.g16618 ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem a16619 : GoodAt (mkPar 10 4) tab10 [4, 5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16619 ⟨trivial, a16618, trivial⟩

theorem a16620 : GoodAt (mkPar 10 4) tab10 [5, 3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 47 Block0415.g16620 ⟨trivial, a16619, trivial, trivial, trivial, trivial, trivial⟩

theorem a16621 : GoodAt (mkPar 10 4) tab10 [3, 0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0415.g16621 ⟨a16620, a16617, trivial, trivial, trivial, a16613, trivial⟩

theorem a16622 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 4 3 Block0415.g16622 ⟨a16621, a16610, trivial, trivial, trivial⟩

theorem a16623 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16623 ⟨trivial, trivial, trivial⟩

theorem a16624 : GoodAt (mkPar 10 4) tab10 [3, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16624 ⟨trivial, a16623, trivial⟩

theorem a16625 : GoodAt (mkPar 10 4) tab10 [4, 0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 127 Block0415.g16625 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16626 : GoodAt (mkPar 10 4) tab10 [0, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0415.g16626 ⟨a16625, a16624, trivial, trivial, trivial, trivial⟩

theorem a16627 : GoodAt (mkPar 10 4) tab10 [0, 0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16627 ⟨trivial, trivial, trivial⟩

theorem a16628 : GoodAt (mkPar 10 4) tab10 [0, 3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 3 6 Block0415.g16628 ⟨trivial, trivial, a16627, trivial⟩

theorem a16629 : GoodAt (mkPar 10 4) tab10 [3, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16629 ⟨trivial, a16628, trivial⟩

theorem a16630 : GoodAt (mkPar 10 4) tab10 [4, 0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 8 255 Block0415.g16630 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16631 : GoodAt (mkPar 10 4) tab10 [0, 4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 5 7 Block0415.g16631 ⟨a16630, a16629, trivial, trivial, trivial, trivial⟩

theorem a16632 : GoodAt (mkPar 10 4) tab10 [4, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16632 ⟨trivial, a16631, trivial⟩

theorem a16633 : GoodAt (mkPar 10 4) tab10 [0, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16633 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16634 : GoodAt (mkPar 10 4) tab10 [0, 5, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 63 Block0415.g16634 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem a16635 : GoodAt (mkPar 10 4) tab10 [5, 5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 2 Block0415.g16635 ⟨trivial, a16634, trivial⟩

theorem a16636 : GoodAt (mkPar 10 4) tab10 [5, 1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 7 94 Block0415.g16636 ⟨trivial, a16635, trivial, trivial, trivial, trivial, a16633, trivial⟩

theorem a16637 : GoodAt (mkPar 10 4) tab10 [1, 0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 6 14 Block0415.g16637 ⟨a16636, a16632, trivial, trivial, trivial, a16626, trivial⟩

theorem a16638 : GoodAt (mkPar 10 4) tab10 [0, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 0 Block0415.g16638 ⟨a16637, a16622, trivial⟩

theorem a16639 : GoodAt (mkPar 10 4) tab10 [0, 1, 3, 1, 0, 1, 0, 0, 4, 1] :=
  good_split _ _ 300 _ 2 3 Block0415.g16639 ⟨trivial, trivial, trivial⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4
