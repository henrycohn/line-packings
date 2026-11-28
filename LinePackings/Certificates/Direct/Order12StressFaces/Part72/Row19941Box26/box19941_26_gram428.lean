module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_26_gram428_run : box19941_26_gram427_left.bind (run row19941Orientation.signs 0 0x0) = box19941_26_gram427_left :=
  run_from_zero row19941Orientation.signs 0 box19941_26_gram427_left

private def box19941_26_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram427_left 0 0 4 11 (72955536047272) false).map Grid.toRows)
private def box19941_26_gram428_left : Option (Grid 12) := box19941_26_gram428_leftRows.map Grid.ofRows
private theorem box19941_26_gram428_left_eq : splitChild? row19941Orientation.signs box19941_26_gram427_left 0 0 4 11 (72955536047272) false = box19941_26_gram428_left := by decide +kernel

private def box19941_26_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram427_left 0 0 4 11 (72955536047272) true).map Grid.toRows)
private def box19941_26_gram428_right : Option (Grid 12) := box19941_26_gram428_rightRows.map Grid.ofRows
private theorem box19941_26_gram428_right_eq : splitChild? row19941Orientation.signs box19941_26_gram427_left 0 0 4 11 (72955536047272) true = box19941_26_gram428_right := by decide +kernel

private def box19941_26_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram428_left.bind (run row19941Orientation.signs 4 0xa2434231a1b443b1))).map Grid.toRows)
private def box19941_26_gram429_run0 : Option (Grid 12) := box19941_26_gram429_run0Rows.map Grid.ofRows
private theorem box19941_26_gram429_run0_eq : (box19941_26_gram428_left.bind (run row19941Orientation.signs 4 0xa2434231a1b443b1)) = box19941_26_gram429_run0 := by decide +kernel

private theorem box19941_26_gram429_run : box19941_26_gram428_left.bind (run row19941Orientation.signs 4 0xa2434231a1b443b1) = box19941_26_gram429_run0 :=
  box19941_26_gram429_run0_eq

private def box19941_26_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram429_run0 0 0 1 11 (149231526956097) false).map Grid.toRows)
private def box19941_26_gram429_left : Option (Grid 12) := box19941_26_gram429_leftRows.map Grid.ofRows
private theorem box19941_26_gram429_left_eq : splitChild? row19941Orientation.signs box19941_26_gram429_run0 0 0 1 11 (149231526956097) false = box19941_26_gram429_left := by decide +kernel

private def box19941_26_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram429_run0 0 0 1 11 (149231526956097) true).map Grid.toRows)
private def box19941_26_gram429_right : Option (Grid 12) := box19941_26_gram429_rightRows.map Grid.ofRows
private theorem box19941_26_gram429_right_eq : splitChild? row19941Orientation.signs box19941_26_gram429_run0 0 0 1 11 (149231526956097) true = box19941_26_gram429_right := by decide +kernel

private def box19941_26_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram429_left.bind (run row19941Orientation.signs 6 0xa043a5b143b1b251b051b731))).map Grid.toRows)
private def box19941_26_gram430_run0 : Option (Grid 12) := box19941_26_gram430_run0Rows.map Grid.ofRows
private theorem box19941_26_gram430_run0_eq : (box19941_26_gram429_left.bind (run row19941Orientation.signs 6 0xa043a5b143b1b251b051b731)) = box19941_26_gram430_run0 := by decide +kernel

private theorem box19941_26_gram430_run : box19941_26_gram429_left.bind (run row19941Orientation.signs 6 0xa043a5b143b1b251b051b731) = box19941_26_gram430_run0 :=
  box19941_26_gram430_run0_eq

private def box19941_26_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram430_run0 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram430_left : Option (Grid 12) := box19941_26_gram430_leftRows.map Grid.ofRows
private theorem box19941_26_gram430_left_eq : splitChild? row19941Orientation.signs box19941_26_gram430_run0 0 0 4 11 (50318914074800) false = box19941_26_gram430_left := by decide +kernel

private def box19941_26_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram430_run0 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram430_right : Option (Grid 12) := box19941_26_gram430_rightRows.map Grid.ofRows
private theorem box19941_26_gram430_right_eq : splitChild? row19941Orientation.signs box19941_26_gram430_run0 0 0 4 11 (50318914074800) true = box19941_26_gram430_right := by decide +kernel

private def box19941_26_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram430_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341))).map Grid.toRows)
private def box19941_26_gram431_run0 : Option (Grid 12) := box19941_26_gram431_run0Rows.map Grid.ofRows
private theorem box19941_26_gram431_run0_eq : (box19941_26_gram430_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341)) = box19941_26_gram431_run0 := by decide +kernel

private theorem box19941_26_gram431_run : box19941_26_gram430_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341) = box19941_26_gram431_run0 :=
  box19941_26_gram431_run0_eq

def box19941_26_gram431 : Tree 12 := .close 3 0xb3a443b1b341
private theorem box19941_26_gram431_checked : box19941_26_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram430_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram431_run (by decide +kernel)

private def box19941_26_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram430_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043bab6a750b4a1b381b3a653a253605265326381b671b341b0414031612043ba50b4a5b381b3a0b361836052b341a341b0415041a531403143baa1b481b354b1b341))).map Grid.toRows)
private def box19941_26_gram432_run0 : Option (Grid 12) := box19941_26_gram432_run0Rows.map Grid.ofRows
private theorem box19941_26_gram432_run0_eq : (box19941_26_gram430_right.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043bab6a750b4a1b381b3a653a253605265326381b671b341b0414031612043ba50b4a5b381b3a0b361836052b341a341b0415041a531403143baa1b481b354b1b341)) = box19941_26_gram432_run0 := by decide +kernel

private def box19941_26_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram432_run0.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043ba))).map Grid.toRows)
private def box19941_26_gram432_run32 : Option (Grid 12) := box19941_26_gram432_run32Rows.map Grid.ofRows
private theorem box19941_26_gram432_run32_eq : (box19941_26_gram432_run0.bind (run row19941Orientation.signs 32 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043ba)) = box19941_26_gram432_run32 := by decide +kernel

private def box19941_26_gram432_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram432_run32.bind (run row19941Orientation.signs 6 0x206560b450b4b6a365a3b0a3))).map Grid.toRows)
private def box19941_26_gram432_run64 : Option (Grid 12) := box19941_26_gram432_run64Rows.map Grid.ofRows
private theorem box19941_26_gram432_run64_eq : (box19941_26_gram432_run32.bind (run row19941Orientation.signs 6 0x206560b450b4b6a365a3b0a3)) = box19941_26_gram432_run64 := by decide +kernel

private theorem box19941_26_gram432_run : box19941_26_gram430_right.bind (run row19941Orientation.signs 70 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043bab6a750b4a1b381b3a653a253605265326381b671b341b0414031612043ba50b4a5b381b3a0b361836052b341a341b0415041a531403143baa1b481b354b1b341) = box19941_26_gram432_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043bab6a750b4a1b381b3a653a253605265326381b671b341b0414031612043ba50b4a5b381b3a0b361836052b341a341b0415041a531403143baa1b481b354b1b341 box19941_26_gram432_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043ba box19941_26_gram432_run32_eq (box19941_26_gram432_run64_eq))

def box19941_26_gram432 : Tree 12 := .close 70 0x206560b450b4b6a365a3b0a3a063a653a362653263b0a2536052b63265326381b341b0414031612043bab6a760b450b4a5b381b36183b2536052a632b671b341b041a031403164b0612043bab6a750b4a1b381b3a653a253605265326381b671b341b0414031612043ba50b4a5b381b3a0b361836052b341a341b0415041a531403143baa1b481b354b1b341
private theorem box19941_26_gram432_checked : box19941_26_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram430_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram432_run (by decide +kernel)

def box19941_26_gram430 : Tree 12 := .split 6 0xa043a5b143b1b251b051b731 4 11 (50318914074800) box19941_26_gram431 box19941_26_gram432
private theorem box19941_26_gram430_checked : box19941_26_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram429_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram430_run box19941_26_gram430_left_eq box19941_26_gram430_right_eq box19941_26_gram431_checked box19941_26_gram432_checked

private def box19941_26_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram429_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram433_run0 : Option (Grid 12) := box19941_26_gram433_run0Rows.map Grid.ofRows
private theorem box19941_26_gram433_run0_eq : (box19941_26_gram429_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram433_run0 := by decide +kernel

private theorem box19941_26_gram433_run : box19941_26_gram429_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram433_run0 :=
  box19941_26_gram433_run0_eq

def box19941_26_gram433 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram433_checked : box19941_26_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram429_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram433_run (by decide +kernel)

def box19941_26_gram429 : Tree 12 := .split 4 0xa2434231a1b443b1 1 11 (149231526956097) box19941_26_gram430 box19941_26_gram433
private theorem box19941_26_gram429_checked : box19941_26_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram428_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram429_run box19941_26_gram429_left_eq box19941_26_gram429_right_eq box19941_26_gram430_checked box19941_26_gram433_checked

private def box19941_26_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram428_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_26_gram434_run0 : Option (Grid 12) := box19941_26_gram434_run0Rows.map Grid.ofRows
private theorem box19941_26_gram434_run0_eq : (box19941_26_gram428_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_26_gram434_run0 := by decide +kernel

private theorem box19941_26_gram434_run : box19941_26_gram428_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_26_gram434_run0 :=
  box19941_26_gram434_run0_eq

private def box19941_26_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram434_run0 0 0 1 11 (147602539140687) false).map Grid.toRows)
private def box19941_26_gram434_left : Option (Grid 12) := box19941_26_gram434_leftRows.map Grid.ofRows
private theorem box19941_26_gram434_left_eq : splitChild? row19941Orientation.signs box19941_26_gram434_run0 0 0 1 11 (147602539140687) false = box19941_26_gram434_left := by decide +kernel

private def box19941_26_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram434_run0 0 0 1 11 (147602539140687) true).map Grid.toRows)
private def box19941_26_gram434_right : Option (Grid 12) := box19941_26_gram434_rightRows.map Grid.ofRows
private theorem box19941_26_gram434_right_eq : splitChild? row19941Orientation.signs box19941_26_gram434_run0 0 0 1 11 (147602539140687) true = box19941_26_gram434_right := by decide +kernel

private def box19941_26_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram434_left.bind (run row19941Orientation.signs 32 0x63b8b6a7a6b3b6326381b671b6a7a6536152653263816152653263816152653263816152653263816152653263816152653263816152653263816183615265326381b031a3b781b36183b253b3414031a5b381b34351b341a3b7a5b454b143b1b051b341b731))).map Grid.toRows)
private def box19941_26_gram435_run0 : Option (Grid 12) := box19941_26_gram435_run0Rows.map Grid.ofRows
private theorem box19941_26_gram435_run0_eq : (box19941_26_gram434_left.bind (run row19941Orientation.signs 32 0x63b8b6a7a6b3b6326381b671b6a7a6536152653263816152653263816152653263816152653263816152653263816152653263816152653263816183615265326381b031a3b781b36183b253b3414031a5b381b34351b341a3b7a5b454b143b1b051b341b731)) = box19941_26_gram435_run0 := by decide +kernel

private def box19941_26_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram435_run0.bind (run row19941Orientation.signs 19 0x63b8b6a7a6b3b6326381b671b6a7a65361526532638161526532638161526532638161526532))).map Grid.toRows)
private def box19941_26_gram435_run32 : Option (Grid 12) := box19941_26_gram435_run32Rows.map Grid.ofRows
private theorem box19941_26_gram435_run32_eq : (box19941_26_gram435_run0.bind (run row19941Orientation.signs 19 0x63b8b6a7a6b3b6326381b671b6a7a65361526532638161526532638161526532638161526532)) = box19941_26_gram435_run32 := by decide +kernel

private theorem box19941_26_gram435_run : box19941_26_gram434_left.bind (run row19941Orientation.signs 51 0x63b8b6a7a6b3b6326381b671b6a7a6536152653263816152653263816152653263816152653263816152653263816152653263816152653263816183615265326381b031a3b781b36183b253b3414031a5b381b34351b341a3b7a5b454b143b1b051b341b731) = box19941_26_gram435_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x63b8b6a7a6b3b6326381b671b6a7a6536152653263816152653263816152653263816152653263816152653263816152653263816152653263816183615265326381b031a3b781b36183b253b3414031a5b381b34351b341a3b7a5b454b143b1b051b341b731 box19941_26_gram435_run0_eq (box19941_26_gram435_run32_eq)

private def box19941_26_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram435_run32 0 0 4 11 (95592158019744) false).map Grid.toRows)
private def box19941_26_gram435_left : Option (Grid 12) := box19941_26_gram435_leftRows.map Grid.ofRows
private theorem box19941_26_gram435_left_eq : splitChild? row19941Orientation.signs box19941_26_gram435_run32 0 0 4 11 (95592158019744) false = box19941_26_gram435_left := by decide +kernel

private def box19941_26_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram435_run32 0 0 4 11 (95592158019744) true).map Grid.toRows)
private def box19941_26_gram435_right : Option (Grid 12) := box19941_26_gram435_rightRows.map Grid.ofRows
private theorem box19941_26_gram435_right_eq : splitChild? row19941Orientation.signs box19941_26_gram435_run32 0 0 4 11 (95592158019744) true = box19941_26_gram435_right := by decide +kernel

private def box19941_26_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram435_left.bind (run row19941Orientation.signs 32 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba63a7a365a6b3a5b3b6536532b341a34143ba63b8b653653243b163b8b6536532b34143ba63b8b6536532b34163b043ba63b8b6a7a1b460b4a6b3b653653264b1))).map Grid.toRows)
private def box19941_26_gram436_run0 : Option (Grid 12) := box19941_26_gram436_run0Rows.map Grid.ofRows
private theorem box19941_26_gram436_run0_eq : (box19941_26_gram435_left.bind (run row19941Orientation.signs 32 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba63a7a365a6b3a5b3b6536532b341a34143ba63b8b653653243b163b8b6536532b34143ba63b8b6536532b34163b043ba63b8b6a7a1b460b4a6b3b653653264b1)) = box19941_26_gram436_run0 := by decide +kernel

private def box19941_26_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram436_run0.bind (run row19941Orientation.signs 10 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba))).map Grid.toRows)
private def box19941_26_gram436_run32 : Option (Grid 12) := box19941_26_gram436_run32Rows.map Grid.ofRows
private theorem box19941_26_gram436_run32_eq : (box19941_26_gram436_run0.bind (run row19941Orientation.signs 10 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba)) = box19941_26_gram436_run32 := by decide +kernel

private theorem box19941_26_gram436_run : box19941_26_gram435_left.bind (run row19941Orientation.signs 42 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba63a7a365a6b3a5b3b6536532b341a34143ba63b8b653653243b163b8b6536532b34143ba63b8b6536532b34163b043ba63b8b6a7a1b460b4a6b3b653653264b1) = box19941_26_gram436_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba63a7a365a6b3a5b3b6536532b341a34143ba63b8b653653243b163b8b6536532b34143ba63b8b6536532b34163b043ba63b8b6a7a1b460b4a6b3b653653264b1 box19941_26_gram436_run0_eq (box19941_26_gram436_run32_eq)

def box19941_26_gram436 : Tree 12 := .close 42 0xb3a663a5a365a6b3a5b3b6536532b34163ba43ba63a7a365a6b3a5b3b6536532b341a34143ba63b8b653653243b163b8b6536532b34143ba63b8b6536532b34163b043ba63b8b6a7a1b460b4a6b3b653653264b1
private theorem box19941_26_gram436_checked : box19941_26_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram435_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram436_run (by decide +kernel)

private def box19941_26_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram435_right.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081b0319031403143ba63b8a3b761b460b49174b653b253653264b197819371b34163b891a4b974a974b6536532435174ba63b8b6a7a1b487b3a6b3b63254b1b341))).map Grid.toRows)
private def box19941_26_gram437_run0 : Option (Grid 12) := box19941_26_gram437_run0Rows.map Grid.ofRows
private theorem box19941_26_gram437_run0_eq : (box19941_26_gram435_right.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081b0319031403143ba63b8a3b761b460b49174b653b253653264b197819371b34163b891a4b974a974b6536532435174ba63b8b6a7a1b487b3a6b3b63254b1b341)) = box19941_26_gram437_run0 := by decide +kernel

private def box19941_26_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_run0.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081))).map Grid.toRows)
private def box19941_26_gram437_run32 : Option (Grid 12) := box19941_26_gram437_run32Rows.map Grid.ofRows
private theorem box19941_26_gram437_run32_eq : (box19941_26_gram437_run0.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081)) = box19941_26_gram437_run32 := by decide +kernel

private def box19941_26_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_run32.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074))).map Grid.toRows)
private def box19941_26_gram437_run64 : Option (Grid 12) := box19941_26_gram437_run64Rows.map Grid.ofRows
private theorem box19941_26_gram437_run64_eq : (box19941_26_gram437_run32.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074)) = box19941_26_gram437_run64 := by decide +kernel

private def box19941_26_gram437_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_run64.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b47094))).map Grid.toRows)
private def box19941_26_gram437_run96 : Option (Grid 12) := box19941_26_gram437_run96Rows.map Grid.ofRows
private theorem box19941_26_gram437_run96_eq : (box19941_26_gram437_run64.bind (run row19941Orientation.signs 32 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b47094)) = box19941_26_gram437_run96 := by decide +kernel

private def box19941_26_gram437_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_run96.bind (run row19941Orientation.signs 10 0x6497a296219661b561b49174b653b25390626052))).map Grid.toRows)
private def box19941_26_gram437_run128 : Option (Grid 12) := box19941_26_gram437_run128Rows.map Grid.ofRows
private theorem box19941_26_gram437_run128_eq : (box19941_26_gram437_run96.bind (run row19941Orientation.signs 10 0x6497a296219661b561b49174b653b25390626052)) = box19941_26_gram437_run128 := by decide +kernel

private theorem box19941_26_gram437_run : box19941_26_gram435_right.bind (run row19941Orientation.signs 138 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081b0319031403143ba63b8a3b761b460b49174b653b253653264b197819371b34163b891a4b974a974b6536532435174ba63b8b6a7a1b487b3a6b3b63254b1b341) = box19941_26_gram437_run128 :=
  run_from_eq row19941Orientation.signs 32 106 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081b0319031403143ba63b8a3b761b460b49174b653b253653264b197819371b34163b891a4b974a974b6536532435174ba63b8b6a7a1b487b3a6b3b63254b1b341 box19941_26_gram437_run0_eq (run_from_eq row19941Orientation.signs 32 74 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081 box19941_26_gram437_run32_eq (run_from_eq row19941Orientation.signs 32 42 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074 box19941_26_gram437_run64_eq (run_from_eq row19941Orientation.signs 32 10 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b47094 box19941_26_gram437_run96_eq (box19941_26_gram437_run128_eq))))

private def box19941_26_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram437_run128 0 0 1 11 (132915659566452) false).map Grid.toRows)
private def box19941_26_gram437_left : Option (Grid 12) := box19941_26_gram437_leftRows.map Grid.ofRows
private theorem box19941_26_gram437_left_eq : splitChild? row19941Orientation.signs box19941_26_gram437_run128 0 0 1 11 (132915659566452) false = box19941_26_gram437_left := by decide +kernel

private def box19941_26_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram437_run128 0 0 1 11 (132915659566452) true).map Grid.toRows)
private def box19941_26_gram437_right : Option (Grid 12) := box19941_26_gram437_rightRows.map Grid.ofRows
private theorem box19941_26_gram437_right_eq : splitChild? row19941Orientation.signs box19941_26_gram437_run128 0 0 1 11 (132915659566452) true = box19941_26_gram437_right := by decide +kernel

private def box19941_26_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_left.bind (run row19941Orientation.signs 15 0xa276a6b47294a2b3b653b2535362653264b142b1726163b0974021303210))).map Grid.toRows)
private def box19941_26_gram438_run0 : Option (Grid 12) := box19941_26_gram438_run0Rows.map Grid.ofRows
private theorem box19941_26_gram438_run0_eq : (box19941_26_gram437_left.bind (run row19941Orientation.signs 15 0xa276a6b47294a2b3b653b2535362653264b142b1726163b0974021303210)) = box19941_26_gram438_run0 := by decide +kernel

private theorem box19941_26_gram438_run : box19941_26_gram437_left.bind (run row19941Orientation.signs 15 0xa276a6b47294a2b3b653b2535362653264b142b1726163b0974021303210) = box19941_26_gram438_run0 :=
  box19941_26_gram438_run0_eq

def box19941_26_gram438 : Tree 12 := .close 15 0xa276a6b47294a2b3b653b2535362653264b142b1726163b0974021303210
private theorem box19941_26_gram438_checked : box19941_26_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram437_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram438_run (by decide +kernel)

private def box19941_26_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram437_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram439_run0 : Option (Grid 12) := box19941_26_gram439_run0Rows.map Grid.ofRows
private theorem box19941_26_gram439_run0_eq : (box19941_26_gram437_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram439_run0 := by decide +kernel

private theorem box19941_26_gram439_run : box19941_26_gram437_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram439_run0 :=
  box19941_26_gram439_run0_eq

def box19941_26_gram439 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram439_checked : box19941_26_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram437_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram439_run (by decide +kernel)

def box19941_26_gram437 : Tree 12 := .split 138 0x6497a296219661b561b49174b653b25390626052653264b1502192b097402130321063b86497219661b561b460b491749074b65390626052653264b1502192b097402130321063b86497219661b561b460b4709491749074b65390626052653264b19761502192b02130321063b8219661b561b460b491749074b263b6539062653264b192b063b86497976161b561b491749074b263b653653264b1976163b861b561b460b49174b65390626532976192b063b861b561b460b49174b6539062653264b1976163b8b263b6536152653292b19081b0319031403143ba63b8a3b761b460b49174b653b253653264b197819371b34163b891a4b974a974b6536532435174ba63b8b6a7a1b487b3a6b3b63254b1b341 1 11 (132915659566452) box19941_26_gram438 box19941_26_gram439
private theorem box19941_26_gram437_checked : box19941_26_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram435_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram437_run box19941_26_gram437_left_eq box19941_26_gram437_right_eq box19941_26_gram438_checked box19941_26_gram439_checked

def box19941_26_gram435 : Tree 12 := .split 51 0x63b8b6a7a6b3b6326381b671b6a7a6536152653263816152653263816152653263816152653263816152653263816152653263816152653263816183615265326381b031a3b781b36183b253b3414031a5b381b34351b341a3b7a5b454b143b1b051b341b731 4 11 (95592158019744) box19941_26_gram436 box19941_26_gram437
private theorem box19941_26_gram435_checked : box19941_26_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram434_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram435_run box19941_26_gram435_left_eq box19941_26_gram435_right_eq box19941_26_gram436_checked box19941_26_gram437_checked

private def box19941_26_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram434_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_26_gram440_run0 : Option (Grid 12) := box19941_26_gram440_run0Rows.map Grid.ofRows
private theorem box19941_26_gram440_run0_eq : (box19941_26_gram434_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_26_gram440_run0 := by decide +kernel

private theorem box19941_26_gram440_run : box19941_26_gram434_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_26_gram440_run0 :=
  box19941_26_gram440_run0_eq

def box19941_26_gram440 : Tree 12 := .close 1 0xb031
private theorem box19941_26_gram440_checked : box19941_26_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram440_run (by decide +kernel)

def box19941_26_gram434 : Tree 12 := .split 2 0xb251b153 1 11 (147602539140687) box19941_26_gram435 box19941_26_gram440
private theorem box19941_26_gram434_checked : box19941_26_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram428_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram434_run box19941_26_gram434_left_eq box19941_26_gram434_right_eq box19941_26_gram435_checked box19941_26_gram440_checked

def box19941_26_gram428 : Tree 12 := .split 0 0x0 4 11 (72955536047272) box19941_26_gram429 box19941_26_gram434
theorem box19941_26_gram428_checked : box19941_26_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram427_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram428_run box19941_26_gram428_left_eq box19941_26_gram428_right_eq box19941_26_gram429_checked box19941_26_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
