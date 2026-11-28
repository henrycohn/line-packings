module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram423_run : box19941_27_gram422_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram422_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram422_left

private def box19941_27_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_left 0 0 3 11 (-79327539981587) false).map Grid.toRows)
private def box19941_27_gram423_left : Option (Grid 12) := box19941_27_gram423_leftRows.map Grid.ofRows
private theorem box19941_27_gram423_left_eq : splitChild? row19941Orientation.signs box19941_27_gram422_left 0 0 3 11 (-79327539981587) false = box19941_27_gram423_left := by decide +kernel

private def box19941_27_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram422_left 0 0 3 11 (-79327539981587) true).map Grid.toRows)
private def box19941_27_gram423_right : Option (Grid 12) := box19941_27_gram423_rightRows.map Grid.ofRows
private theorem box19941_27_gram423_right_eq : splitChild? row19941Orientation.signs box19941_27_gram422_left 0 0 3 11 (-79327539981587) true = box19941_27_gram423_right := by decide +kernel

private theorem box19941_27_gram424_run : box19941_27_gram423_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram423_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram423_left

private def box19941_27_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram423_left 0 0 4 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram424_left : Option (Grid 12) := box19941_27_gram424_leftRows.map Grid.ofRows
private theorem box19941_27_gram424_left_eq : splitChild? row19941Orientation.signs box19941_27_gram423_left 0 0 4 11 (73412560012546) false = box19941_27_gram424_left := by decide +kernel

private def box19941_27_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram423_left 0 0 4 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram424_right : Option (Grid 12) := box19941_27_gram424_rightRows.map Grid.ofRows
private theorem box19941_27_gram424_right_eq : splitChild? row19941Orientation.signs box19941_27_gram423_left 0 0 4 11 (73412560012546) true = box19941_27_gram424_right := by decide +kernel

private def box19941_27_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram424_left.bind (run row19941Orientation.signs 3 0xa243423143b1))).map Grid.toRows)
private def box19941_27_gram425_run0 : Option (Grid 12) := box19941_27_gram425_run0Rows.map Grid.ofRows
private theorem box19941_27_gram425_run0_eq : (box19941_27_gram424_left.bind (run row19941Orientation.signs 3 0xa243423143b1)) = box19941_27_gram425_run0 := by decide +kernel

private theorem box19941_27_gram425_run : box19941_27_gram424_left.bind (run row19941Orientation.signs 3 0xa243423143b1) = box19941_27_gram425_run0 :=
  box19941_27_gram425_run0_eq

private def box19941_27_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram425_run0 0 0 1 11 (149491511409231) false).map Grid.toRows)
private def box19941_27_gram425_left : Option (Grid 12) := box19941_27_gram425_leftRows.map Grid.ofRows
private theorem box19941_27_gram425_left_eq : splitChild? row19941Orientation.signs box19941_27_gram425_run0 0 0 1 11 (149491511409231) false = box19941_27_gram425_left := by decide +kernel

private def box19941_27_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram425_run0 0 0 1 11 (149491511409231) true).map Grid.toRows)
private def box19941_27_gram425_right : Option (Grid 12) := box19941_27_gram425_rightRows.map Grid.ofRows
private theorem box19941_27_gram425_right_eq : splitChild? row19941Orientation.signs box19941_27_gram425_run0 0 0 1 11 (149491511409231) true = box19941_27_gram425_right := by decide +kernel

private def box19941_27_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram425_left.bind (run row19941Orientation.signs 3 0x43b1b051b731))).map Grid.toRows)
private def box19941_27_gram426_run0 : Option (Grid 12) := box19941_27_gram426_run0Rows.map Grid.ofRows
private theorem box19941_27_gram426_run0_eq : (box19941_27_gram425_left.bind (run row19941Orientation.signs 3 0x43b1b051b731)) = box19941_27_gram426_run0 := by decide +kernel

private theorem box19941_27_gram426_run : box19941_27_gram425_left.bind (run row19941Orientation.signs 3 0x43b1b051b731) = box19941_27_gram426_run0 :=
  box19941_27_gram426_run0_eq

private def box19941_27_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram426_run0 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram426_left : Option (Grid 12) := box19941_27_gram426_leftRows.map Grid.ofRows
private theorem box19941_27_gram426_left_eq : splitChild? row19941Orientation.signs box19941_27_gram426_run0 0 0 4 11 (50821322375375) false = box19941_27_gram426_left := by decide +kernel

private def box19941_27_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram426_run0 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram426_right : Option (Grid 12) := box19941_27_gram426_rightRows.map Grid.ofRows
private theorem box19941_27_gram426_right_eq : splitChild? row19941Orientation.signs box19941_27_gram426_run0 0 0 4 11 (50821322375375) true = box19941_27_gram426_right := by decide +kernel

private def box19941_27_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram426_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341))).map Grid.toRows)
private def box19941_27_gram427_run0 : Option (Grid 12) := box19941_27_gram427_run0Rows.map Grid.ofRows
private theorem box19941_27_gram427_run0_eq : (box19941_27_gram426_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341)) = box19941_27_gram427_run0 := by decide +kernel

private theorem box19941_27_gram427_run : box19941_27_gram426_left.bind (run row19941Orientation.signs 3 0xb3a443b1b341) = box19941_27_gram427_run0 :=
  box19941_27_gram427_run0_eq

def box19941_27_gram427 : Tree 12 := .close 3 0xb3a443b1b341
private theorem box19941_27_gram427_checked : box19941_27_gram427.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram426_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram427_run (by decide +kernel)

private def box19941_27_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram426_right.bind (run row19941Orientation.signs 32 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041403164b0612043bab6a750b4a653a253605265326381b341b0414031612043ba50b4a5b381b361836052b341a341b0415041a531403143baa1b481b354b1b341))).map Grid.toRows)
private def box19941_27_gram428_run0 : Option (Grid 12) := box19941_27_gram428_run0Rows.map Grid.ofRows
private theorem box19941_27_gram428_run0_eq : (box19941_27_gram426_right.bind (run row19941Orientation.signs 32 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041403164b0612043bab6a750b4a653a253605265326381b341b0414031612043ba50b4a5b381b361836052b341a341b0415041a531403143baa1b481b354b1b341)) = box19941_27_gram428_run0 := by decide +kernel

private def box19941_27_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram428_run0.bind (run row19941Orientation.signs 29 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041))).map Grid.toRows)
private def box19941_27_gram428_run32 : Option (Grid 12) := box19941_27_gram428_run32Rows.map Grid.ofRows
private theorem box19941_27_gram428_run32_eq : (box19941_27_gram428_run0.bind (run row19941Orientation.signs 29 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041)) = box19941_27_gram428_run32 := by decide +kernel

private theorem box19941_27_gram428_run : box19941_27_gram426_right.bind (run row19941Orientation.signs 61 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041403164b0612043bab6a750b4a653a253605265326381b341b0414031612043ba50b4a5b381b361836052b341a341b0415041a531403143baa1b481b354b1b341) = box19941_27_gram428_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041403164b0612043bab6a750b4a653a253605265326381b341b0414031612043ba50b4a5b381b361836052b341a341b0415041a531403143baa1b481b354b1b341 box19941_27_gram428_run0_eq (box19941_27_gram428_run32_eq)

def box19941_27_gram428 : Tree 12 := .close 61 0xa36263b0b63060b4a263a653a253605265326381b341b041403164b0612043bab6a760b450b4a5b381b361836052a63265326381b671b341b041403164b0612043bab6a750b4a653a253605265326381b341b0414031612043ba50b4a5b381b361836052b341a341b0415041a531403143baa1b481b354b1b341
private theorem box19941_27_gram428_checked : box19941_27_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram426_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram428_run (by decide +kernel)

def box19941_27_gram426 : Tree 12 := .split 3 0x43b1b051b731 4 11 (50821322375375) box19941_27_gram427 box19941_27_gram428
private theorem box19941_27_gram426_checked : box19941_27_gram426.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram425_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram426_run box19941_27_gram426_left_eq box19941_27_gram426_right_eq box19941_27_gram427_checked box19941_27_gram428_checked

private def box19941_27_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram425_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram429_run0 : Option (Grid 12) := box19941_27_gram429_run0Rows.map Grid.ofRows
private theorem box19941_27_gram429_run0_eq : (box19941_27_gram425_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram429_run0 := by decide +kernel

private theorem box19941_27_gram429_run : box19941_27_gram425_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram429_run0 :=
  box19941_27_gram429_run0_eq

def box19941_27_gram429 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram429_checked : box19941_27_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram425_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram429_run (by decide +kernel)

def box19941_27_gram425 : Tree 12 := .split 3 0xa243423143b1 1 11 (149491511409231) box19941_27_gram426 box19941_27_gram429
private theorem box19941_27_gram425_checked : box19941_27_gram425.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram424_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram425_run box19941_27_gram425_left_eq box19941_27_gram425_right_eq box19941_27_gram426_checked box19941_27_gram429_checked

private def box19941_27_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram424_right.bind (run row19941Orientation.signs 8 0x435154b1b153b3414351b251b15354b1))).map Grid.toRows)
private def box19941_27_gram430_run0 : Option (Grid 12) := box19941_27_gram430_run0Rows.map Grid.ofRows
private theorem box19941_27_gram430_run0_eq : (box19941_27_gram424_right.bind (run row19941Orientation.signs 8 0x435154b1b153b3414351b251b15354b1)) = box19941_27_gram430_run0 := by decide +kernel

private theorem box19941_27_gram430_run : box19941_27_gram424_right.bind (run row19941Orientation.signs 8 0x435154b1b153b3414351b251b15354b1) = box19941_27_gram430_run0 :=
  box19941_27_gram430_run0_eq

private def box19941_27_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram430_run0 0 0 1 11 (147878610856744) false).map Grid.toRows)
private def box19941_27_gram430_left : Option (Grid 12) := box19941_27_gram430_leftRows.map Grid.ofRows
private theorem box19941_27_gram430_left_eq : splitChild? row19941Orientation.signs box19941_27_gram430_run0 0 0 1 11 (147878610856744) false = box19941_27_gram430_left := by decide +kernel

private def box19941_27_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram430_run0 0 0 1 11 (147878610856744) true).map Grid.toRows)
private def box19941_27_gram430_right : Option (Grid 12) := box19941_27_gram430_rightRows.map Grid.ofRows
private theorem box19941_27_gram430_right_eq : splitChild? row19941Orientation.signs box19941_27_gram430_run0 0 0 1 11 (147878610856744) true = box19941_27_gram430_right := by decide +kernel

private def box19941_27_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram430_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653b6326381b67161526532638161526532638161526532638181b36152653263816571b341a5b381b36183b2534351b341a3b7a5b481b354b143b1b051b341b731))).map Grid.toRows)
private def box19941_27_gram431_run0 : Option (Grid 12) := box19941_27_gram431_run0Rows.map Grid.ofRows
private theorem box19941_27_gram431_run0_eq : (box19941_27_gram430_left.bind (run row19941Orientation.signs 32 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653b6326381b67161526532638161526532638161526532638181b36152653263816571b341a5b381b36183b2534351b341a3b7a5b481b354b143b1b051b341b731)) = box19941_27_gram431_run0 := by decide +kernel

private def box19941_27_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram431_run0.bind (run row19941Orientation.signs 19 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653))).map Grid.toRows)
private def box19941_27_gram431_run32 : Option (Grid 12) := box19941_27_gram431_run32Rows.map Grid.ofRows
private theorem box19941_27_gram431_run32_eq : (box19941_27_gram431_run0.bind (run row19941Orientation.signs 19 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653)) = box19941_27_gram431_run32 := by decide +kernel

private theorem box19941_27_gram431_run : box19941_27_gram430_left.bind (run row19941Orientation.signs 51 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653b6326381b67161526532638161526532638161526532638181b36152653263816571b341a5b381b36183b2534351b341a3b7a5b481b354b143b1b051b341b731) = box19941_27_gram431_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653b6326381b67161526532638161526532638161526532638181b36152653263816571b341a5b381b36183b2534351b341a3b7a5b481b354b143b1b051b341b731 box19941_27_gram431_run0_eq (box19941_27_gram431_run32_eq)

private def box19941_27_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram431_run32 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram431_left : Option (Grid 12) := box19941_27_gram431_leftRows.map Grid.ofRows
private theorem box19941_27_gram431_left_eq : splitChild? row19941Orientation.signs box19941_27_gram431_run32 0 0 4 11 (96003797649717) false = box19941_27_gram431_left := by decide +kernel

private def box19941_27_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram431_run32 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram431_right : Option (Grid 12) := box19941_27_gram431_rightRows.map Grid.ofRows
private theorem box19941_27_gram431_right_eq : splitChild? row19941Orientation.signs box19941_27_gram431_run32 0 0 4 11 (96003797649717) true = box19941_27_gram431_right := by decide +kernel

private def box19941_27_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram431_left.bind (run row19941Orientation.signs 28 0xb3a7a365a6b3a5b3b6536532b34143ba63b8a365a5b3a563b6536532b341a34143ba63b8b653a653653243b1b34143ba63b8a1b4b6536532))).map Grid.toRows)
private def box19941_27_gram432_run0 : Option (Grid 12) := box19941_27_gram432_run0Rows.map Grid.ofRows
private theorem box19941_27_gram432_run0_eq : (box19941_27_gram431_left.bind (run row19941Orientation.signs 28 0xb3a7a365a6b3a5b3b6536532b34143ba63b8a365a5b3a563b6536532b341a34143ba63b8b653a653653243b1b34143ba63b8a1b4b6536532)) = box19941_27_gram432_run0 := by decide +kernel

private theorem box19941_27_gram432_run : box19941_27_gram431_left.bind (run row19941Orientation.signs 28 0xb3a7a365a6b3a5b3b6536532b34143ba63b8a365a5b3a563b6536532b341a34143ba63b8b653a653653243b1b34143ba63b8a1b4b6536532) = box19941_27_gram432_run0 :=
  box19941_27_gram432_run0_eq

def box19941_27_gram432 : Tree 12 := .close 28 0xb3a7a365a6b3a5b3b6536532b34143ba63b8a365a5b3a563b6536532b341a34143ba63b8b653a653653243b1b34143ba63b8a1b4b6536532
private theorem box19941_27_gram432_checked : box19941_27_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram431_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram432_run (by decide +kernel)

private def box19941_27_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram431_right.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041b031403163b8a3b761b59174b653b25365329781b34163b861b491a4b974a974b653653264b1435174ba43ba63b8a1b461b487b3b6536152653264b154b1b341))).map Grid.toRows)
private def box19941_27_gram433_run0 : Option (Grid 12) := box19941_27_gram433_run0Rows.map Grid.ofRows
private theorem box19941_27_gram433_run0_eq : (box19941_27_gram431_right.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041b031403163b8a3b761b59174b653b25365329781b34163b861b491a4b974a974b653653264b1435174ba43ba63b8a1b461b487b3b6536152653264b154b1b341)) = box19941_27_gram433_run0 := by decide +kernel

private def box19941_27_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram433_run0.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041))).map Grid.toRows)
private def box19941_27_gram433_run32 : Option (Grid 12) := box19941_27_gram433_run32Rows.map Grid.ofRows
private theorem box19941_27_gram433_run32_eq : (box19941_27_gram433_run0.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041)) = box19941_27_gram433_run32 := by decide +kernel

private def box19941_27_gram433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram433_run32.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b4))).map Grid.toRows)
private def box19941_27_gram433_run64 : Option (Grid 12) := box19941_27_gram433_run64Rows.map Grid.ofRows
private theorem box19941_27_gram433_run64_eq : (box19941_27_gram433_run32.bind (run row19941Orientation.signs 32 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b4)) = box19941_27_gram433_run64 := by decide +kernel

private def box19941_27_gram433_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram433_run64.bind (run row19941Orientation.signs 30 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174))).map Grid.toRows)
private def box19941_27_gram433_run96 : Option (Grid 12) := box19941_27_gram433_run96Rows.map Grid.ofRows
private theorem box19941_27_gram433_run96_eq : (box19941_27_gram433_run64.bind (run row19941Orientation.signs 30 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174)) = box19941_27_gram433_run96 := by decide +kernel

private theorem box19941_27_gram433_run : box19941_27_gram431_right.bind (run row19941Orientation.signs 126 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041b031403163b8a3b761b59174b653b25365329781b34163b861b491a4b974a974b653653264b1435174ba43ba63b8a1b461b487b3b6536152653264b154b1b341) = box19941_27_gram433_run96 :=
  run_from_eq row19941Orientation.signs 32 94 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041b031403163b8a3b761b59174b653b25365329781b34163b861b491a4b974a974b653653264b1435174ba43ba63b8a1b461b487b3b6536152653264b154b1b341 box19941_27_gram433_run0_eq (run_from_eq row19941Orientation.signs 32 62 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041 box19941_27_gram433_run32_eq (run_from_eq row19941Orientation.signs 32 30 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b4 box19941_27_gram433_run64_eq (box19941_27_gram433_run96_eq)))

def box19941_27_gram433 : Tree 12 := .close 126 0x32a663a5a365a6b3a5b3a2b3b653b25353626532321063b8a296219661b561b49174b6535362653264b197402130321063b86497219661b561b49174b653906260526532502197402130321063b86497219661b561b460b470949174b65390626052653264b19761502192b02130321063b86497219661b561b460b491749074b6539062653264b1976192b063b8649761b561b491749074b263b6539062653264b1976163b861b561b460b49174b653653264b192b1908197619041b031403163b8a3b761b59174b653b25365329781b34163b861b491a4b974a974b653653264b1435174ba43ba63b8a1b461b487b3b6536152653264b154b1b341
private theorem box19941_27_gram433_checked : box19941_27_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram431_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram433_run (by decide +kernel)

def box19941_27_gram431 : Tree 12 := .split 51 0x63b8b653653263b8b653653263b8b653653263b8b653653263b8b6a7a6b3b63263b8b6a7a653b6326381b67161526532638161526532638161526532638181b36152653263816571b341a5b381b36183b2534351b341a3b7a5b481b354b143b1b051b341b731 4 11 (96003797649717) box19941_27_gram432 box19941_27_gram433
private theorem box19941_27_gram431_checked : box19941_27_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram430_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram431_run box19941_27_gram431_left_eq box19941_27_gram431_right_eq box19941_27_gram432_checked box19941_27_gram433_checked

private def box19941_27_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram430_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram434_run0 : Option (Grid 12) := box19941_27_gram434_run0Rows.map Grid.ofRows
private theorem box19941_27_gram434_run0_eq : (box19941_27_gram430_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram434_run0 := by decide +kernel

private theorem box19941_27_gram434_run : box19941_27_gram430_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram434_run0 :=
  box19941_27_gram434_run0_eq

def box19941_27_gram434 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram434_checked : box19941_27_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram430_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram434_run (by decide +kernel)

def box19941_27_gram430 : Tree 12 := .split 8 0x435154b1b153b3414351b251b15354b1 1 11 (147878610856744) box19941_27_gram431 box19941_27_gram434
private theorem box19941_27_gram430_checked : box19941_27_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram424_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram430_run box19941_27_gram430_left_eq box19941_27_gram430_right_eq box19941_27_gram431_checked box19941_27_gram434_checked

def box19941_27_gram424 : Tree 12 := .split 0 0x0 4 11 (73412560012546) box19941_27_gram425 box19941_27_gram430
private theorem box19941_27_gram424_checked : box19941_27_gram424.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram423_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram424_run box19941_27_gram424_left_eq box19941_27_gram424_right_eq box19941_27_gram425_checked box19941_27_gram430_checked

private def box19941_27_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram423_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_27_gram435_run0 : Option (Grid 12) := box19941_27_gram435_run0Rows.map Grid.ofRows
private theorem box19941_27_gram435_run0_eq : (box19941_27_gram423_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_27_gram435_run0 := by decide +kernel

private theorem box19941_27_gram435_run : box19941_27_gram423_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_27_gram435_run0 :=
  box19941_27_gram435_run0_eq

private def box19941_27_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram435_run0 0 0 1 11 (163777510561230) false).map Grid.toRows)
private def box19941_27_gram435_left : Option (Grid 12) := box19941_27_gram435_leftRows.map Grid.ofRows
private theorem box19941_27_gram435_left_eq : splitChild? row19941Orientation.signs box19941_27_gram435_run0 0 0 1 11 (163777510561230) false = box19941_27_gram435_left := by decide +kernel

private def box19941_27_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram435_run0 0 0 1 11 (163777510561230) true).map Grid.toRows)
private def box19941_27_gram435_right : Option (Grid 12) := box19941_27_gram435_rightRows.map Grid.ofRows
private theorem box19941_27_gram435_right_eq : splitChild? row19941Orientation.signs box19941_27_gram435_run0 0 0 1 11 (163777510561230) true = box19941_27_gram435_right := by decide +kernel

private def box19941_27_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram435_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram436_run0 : Option (Grid 12) := box19941_27_gram436_run0Rows.map Grid.ofRows
private theorem box19941_27_gram436_run0_eq : (box19941_27_gram435_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram436_run0 := by decide +kernel

private theorem box19941_27_gram436_run : box19941_27_gram435_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram436_run0 :=
  box19941_27_gram436_run0_eq

private def box19941_27_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram436_run0 0 0 4 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram436_left : Option (Grid 12) := box19941_27_gram436_leftRows.map Grid.ofRows
private theorem box19941_27_gram436_left_eq : splitChild? row19941Orientation.signs box19941_27_gram436_run0 0 0 4 11 (73412560012546) false = box19941_27_gram436_left := by decide +kernel

private def box19941_27_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram436_run0 0 0 4 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram436_right : Option (Grid 12) := box19941_27_gram436_rightRows.map Grid.ofRows
private theorem box19941_27_gram436_right_eq : splitChild? row19941Orientation.signs box19941_27_gram436_run0 0 0 4 11 (73412560012546) true = box19941_27_gram436_right := by decide +kernel

private def box19941_27_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram436_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a3515341504140316520632075ba54ba43bab4a5b3a5b754a5b3b7a36052a5327541a341743043b550b4b35454b3a2b3a2437081a341b041a5314231403181b043ba43b5a1b454b1))).map Grid.toRows)
private def box19941_27_gram437_run0 : Option (Grid 12) := box19941_27_gram437_run0Rows.map Grid.ofRows
private theorem box19941_27_gram437_run0_eq : (box19941_27_gram436_left.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a3515341504140316520632075ba54ba43bab4a5b3a5b754a5b3b7a36052a5327541a341743043b550b4b35454b3a2b3a2437081a341b041a5314231403181b043ba43b5a1b454b1)) = box19941_27_gram437_run0 := by decide +kernel

private def box19941_27_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram437_run0.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a351534150414031))).map Grid.toRows)
private def box19941_27_gram437_run32 : Option (Grid 12) := box19941_27_gram437_run32Rows.map Grid.ofRows
private theorem box19941_27_gram437_run32_eq : (box19941_27_gram437_run0.bind (run row19941Orientation.signs 32 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a351534150414031)) = box19941_27_gram437_run32 := by decide +kernel

private def box19941_27_gram437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram437_run32.bind (run row19941Orientation.signs 3 0x32a6a6756375))).map Grid.toRows)
private def box19941_27_gram437_run64 : Option (Grid 12) := box19941_27_gram437_run64Rows.map Grid.ofRows
private theorem box19941_27_gram437_run64_eq : (box19941_27_gram437_run32.bind (run row19941Orientation.signs 3 0x32a6a6756375)) = box19941_27_gram437_run64 := by decide +kernel

private theorem box19941_27_gram437_run : box19941_27_gram436_left.bind (run row19941Orientation.signs 67 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a3515341504140316520632075ba54ba43bab4a5b3a5b754a5b3b7a36052a5327541a341743043b550b4b35454b3a2b3a2437081a341b041a5314231403181b043ba43b5a1b454b1) = box19941_27_gram437_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a3515341504140316520632075ba54ba43bab4a5b3a5b754a5b3b7a36052a5327541a341743043b550b4b35454b3a2b3a2437081a341b041a5314231403181b043ba43b5a1b454b1 box19941_27_gram437_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a351534150414031 box19941_27_gram437_run32_eq (box19941_27_gram437_run64_eq))

def box19941_27_gram437 : Tree 12 := .close 67 0x32a6a675637575b4b754a5b354b3b7a3b4537453a2535362a6326532a3514351534154316320321054ba53ba43ba65a7b4a5b3a5a5b3a653215360526532a3515341504140316520632075ba54ba43bab4a5b3a5b754a5b3b7a36052a5327541a341743043b550b4b35454b3a2b3a2437081a341b041a5314231403181b043ba43b5a1b454b1
private theorem box19941_27_gram437_checked : box19941_27_gram437.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram436_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram437_run (by decide +kernel)

private def box19941_27_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram436_right.bind (run row19941Orientation.signs 3 0x43baa2b554b1))).map Grid.toRows)
private def box19941_27_gram438_run0 : Option (Grid 12) := box19941_27_gram438_run0Rows.map Grid.ofRows
private theorem box19941_27_gram438_run0_eq : (box19941_27_gram436_right.bind (run row19941Orientation.signs 3 0x43baa2b554b1)) = box19941_27_gram438_run0 := by decide +kernel

private theorem box19941_27_gram438_run : box19941_27_gram436_right.bind (run row19941Orientation.signs 3 0x43baa2b554b1) = box19941_27_gram438_run0 :=
  box19941_27_gram438_run0_eq

private def box19941_27_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram438_run0 0 0 3 11 (-53778812359896) false).map Grid.toRows)
private def box19941_27_gram438_left : Option (Grid 12) := box19941_27_gram438_leftRows.map Grid.ofRows
private theorem box19941_27_gram438_left_eq : splitChild? row19941Orientation.signs box19941_27_gram438_run0 0 0 3 11 (-53778812359896) false = box19941_27_gram438_left := by decide +kernel

private def box19941_27_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram438_run0 0 0 3 11 (-53778812359896) true).map Grid.toRows)
private def box19941_27_gram438_right : Option (Grid 12) := box19941_27_gram438_rightRows.map Grid.ofRows
private theorem box19941_27_gram438_right_eq : splitChild? row19941Orientation.signs box19941_27_gram438_run0 0 0 3 11 (-53778812359896) true = box19941_27_gram438_right := by decide +kernel

private def box19941_27_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram438_left.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_27_gram439_run0 : Option (Grid 12) := box19941_27_gram439_run0Rows.map Grid.ofRows
private theorem box19941_27_gram439_run0_eq : (box19941_27_gram438_left.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_27_gram439_run0 := by decide +kernel

private theorem box19941_27_gram439_run : box19941_27_gram438_left.bind (run row19941Orientation.signs 1 0x81b3) = box19941_27_gram439_run0 :=
  box19941_27_gram439_run0_eq

private def box19941_27_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram439_run0 0 0 1 11 (141186272924059) false).map Grid.toRows)
private def box19941_27_gram439_left : Option (Grid 12) := box19941_27_gram439_leftRows.map Grid.ofRows
private theorem box19941_27_gram439_left_eq : splitChild? row19941Orientation.signs box19941_27_gram439_run0 0 0 1 11 (141186272924059) false = box19941_27_gram439_left := by decide +kernel

private def box19941_27_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram439_run0 0 0 1 11 (141186272924059) true).map Grid.toRows)
private def box19941_27_gram439_right : Option (Grid 12) := box19941_27_gram439_rightRows.map Grid.ofRows
private theorem box19941_27_gram439_right_eq : splitChild? row19941Orientation.signs box19941_27_gram439_run0 0 0 1 11 (141186272924059) true = box19941_27_gram439_right := by decide +kernel

private def box19941_27_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram439_left.bind (run row19941Orientation.signs 6 0xb73070817541a5b4b051b731))).map Grid.toRows)
private def box19941_27_gram440_run0 : Option (Grid 12) := box19941_27_gram440_run0Rows.map Grid.ofRows
private theorem box19941_27_gram440_run0_eq : (box19941_27_gram439_left.bind (run row19941Orientation.signs 6 0xb73070817541a5b4b051b731)) = box19941_27_gram440_run0 := by decide +kernel

private theorem box19941_27_gram440_run : box19941_27_gram439_left.bind (run row19941Orientation.signs 6 0xb73070817541a5b4b051b731) = box19941_27_gram440_run0 :=
  box19941_27_gram440_run0_eq

private def box19941_27_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram440_run0 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram440_left : Option (Grid 12) := box19941_27_gram440_leftRows.map Grid.ofRows
private theorem box19941_27_gram440_left_eq : splitChild? row19941Orientation.signs box19941_27_gram440_run0 0 0 4 11 (96003797649717) false = box19941_27_gram440_left := by decide +kernel

private def box19941_27_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram440_run0 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram440_right : Option (Grid 12) := box19941_27_gram440_rightRows.map Grid.ofRows
private theorem box19941_27_gram440_right_eq : splitChild? row19941Orientation.signs box19941_27_gram440_run0 0 0 4 11 (96003797649717) true = box19941_27_gram440_right := by decide +kernel

private def box19941_27_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram440_left.bind (run row19941Orientation.signs 23 0x70b46532632074ba60526532657150414031b73063206120a5b360524351a341b0415041403143b043baa1b454b1))).map Grid.toRows)
private def box19941_27_gram441_run0 : Option (Grid 12) := box19941_27_gram441_run0Rows.map Grid.ofRows
private theorem box19941_27_gram441_run0_eq : (box19941_27_gram440_left.bind (run row19941Orientation.signs 23 0x70b46532632074ba60526532657150414031b73063206120a5b360524351a341b0415041403143b043baa1b454b1)) = box19941_27_gram441_run0 := by decide +kernel

private theorem box19941_27_gram441_run : box19941_27_gram440_left.bind (run row19941Orientation.signs 23 0x70b46532632074ba60526532657150414031b73063206120a5b360524351a341b0415041403143b043baa1b454b1) = box19941_27_gram441_run0 :=
  box19941_27_gram441_run0_eq

private def box19941_27_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram441_run0 0 0 3 11 (-66553176170742) false).map Grid.toRows)
private def box19941_27_gram441_left : Option (Grid 12) := box19941_27_gram441_leftRows.map Grid.ofRows
private theorem box19941_27_gram441_left_eq : splitChild? row19941Orientation.signs box19941_27_gram441_run0 0 0 3 11 (-66553176170742) false = box19941_27_gram441_left := by decide +kernel

private def box19941_27_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram441_run0 0 0 3 11 (-66553176170742) true).map Grid.toRows)
private def box19941_27_gram441_right : Option (Grid 12) := box19941_27_gram441_rightRows.map Grid.ofRows
private theorem box19941_27_gram441_right_eq : splitChild? row19941Orientation.signs box19941_27_gram441_run0 0 0 3 11 (-66553176170742) true = box19941_27_gram441_right := by decide +kernel

private def box19941_27_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram441_left.bind (run row19941Orientation.signs 15 0xa35174bab6a7a5b3b7a3a653a351b730a5b3a351b041403143baa5b3b253))).map Grid.toRows)
private def box19941_27_gram442_run0 : Option (Grid 12) := box19941_27_gram442_run0Rows.map Grid.ofRows
private theorem box19941_27_gram442_run0_eq : (box19941_27_gram441_left.bind (run row19941Orientation.signs 15 0xa35174bab6a7a5b3b7a3a653a351b730a5b3a351b041403143baa5b3b253)) = box19941_27_gram442_run0 := by decide +kernel

private theorem box19941_27_gram442_run : box19941_27_gram441_left.bind (run row19941Orientation.signs 15 0xa35174bab6a7a5b3b7a3a653a351b730a5b3a351b041403143baa5b3b253) = box19941_27_gram442_run0 :=
  box19941_27_gram442_run0_eq

private def box19941_27_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram442_run0 0 0 1 11 (129890654105473) false).map Grid.toRows)
private def box19941_27_gram442_left : Option (Grid 12) := box19941_27_gram442_leftRows.map Grid.ofRows
private theorem box19941_27_gram442_left_eq : splitChild? row19941Orientation.signs box19941_27_gram442_run0 0 0 1 11 (129890654105473) false = box19941_27_gram442_left := by decide +kernel

private def box19941_27_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram442_run0 0 0 1 11 (129890654105473) true).map Grid.toRows)
private def box19941_27_gram442_right : Option (Grid 12) := box19941_27_gram442_rightRows.map Grid.ofRows
private theorem box19941_27_gram442_right_eq : splitChild? row19941Orientation.signs box19941_27_gram442_run0 0 0 1 11 (129890654105473) true = box19941_27_gram442_right := by decide +kernel

private def box19941_27_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram442_left.bind (run row19941Orientation.signs 25 0x536263b0321063b865a721b575b4a5b3b7a3b2535362b632b671a3515341b730213063206120321021b5605254b150b1b051))).map Grid.toRows)
private def box19941_27_gram443_run0 : Option (Grid 12) := box19941_27_gram443_run0Rows.map Grid.ofRows
private theorem box19941_27_gram443_run0_eq : (box19941_27_gram442_left.bind (run row19941Orientation.signs 25 0x536263b0321063b865a721b575b4a5b3b7a3b2535362b632b671a3515341b730213063206120321021b5605254b150b1b051)) = box19941_27_gram443_run0 := by decide +kernel

private theorem box19941_27_gram443_run : box19941_27_gram442_left.bind (run row19941Orientation.signs 25 0x536263b0321063b865a721b575b4a5b3b7a3b2535362b632b671a3515341b730213063206120321021b5605254b150b1b051) = box19941_27_gram443_run0 :=
  box19941_27_gram443_run0_eq

def box19941_27_gram443 : Tree 12 := .close 25 0x536263b0321063b865a721b575b4a5b3b7a3b2535362b632b671a3515341b730213063206120321021b5605254b150b1b051
private theorem box19941_27_gram443_checked : box19941_27_gram443.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram442_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram443_run (by decide +kernel)

private def box19941_27_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram442_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_27_gram444_run0 : Option (Grid 12) := box19941_27_gram444_run0Rows.map Grid.ofRows
private theorem box19941_27_gram444_run0_eq : (box19941_27_gram442_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731)) = box19941_27_gram444_run0 := by decide +kernel

private theorem box19941_27_gram444_run : box19941_27_gram442_right.bind (run row19941Orientation.signs 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731) = box19941_27_gram444_run0 :=
  box19941_27_gram444_run0_eq

def box19941_27_gram444 : Tree 12 := .close 24 0x53626381534132b0618043ba86a765a775b4a8b387b3a5b381b361b3b7a3b253605254b153b150b1b051b341b041b731
private theorem box19941_27_gram444_checked : box19941_27_gram444.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram442_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram444_run (by decide +kernel)

def box19941_27_gram442 : Tree 12 := .split 15 0xa35174bab6a7a5b3b7a3a653a351b730a5b3a351b041403143baa5b3b253 1 11 (129890654105473) box19941_27_gram443 box19941_27_gram444
private theorem box19941_27_gram442_checked : box19941_27_gram442.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram441_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram442_run box19941_27_gram442_left_eq box19941_27_gram442_right_eq box19941_27_gram443_checked box19941_27_gram444_checked

private def box19941_27_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram441_right.bind (run row19941Orientation.signs 15 0x536263525341321043ba65a721b575b4a5b3b7a3a653b253a34143b0b730))).map Grid.toRows)
private def box19941_27_gram445_run0 : Option (Grid 12) := box19941_27_gram445_run0Rows.map Grid.ofRows
private theorem box19941_27_gram445_run0_eq : (box19941_27_gram441_right.bind (run row19941Orientation.signs 15 0x536263525341321043ba65a721b575b4a5b3b7a3a653b253a34143b0b730)) = box19941_27_gram445_run0 := by decide +kernel

private theorem box19941_27_gram445_run : box19941_27_gram441_right.bind (run row19941Orientation.signs 15 0x536263525341321043ba65a721b575b4a5b3b7a3a653b253a34143b0b730) = box19941_27_gram445_run0 :=
  box19941_27_gram445_run0_eq

def box19941_27_gram445 : Tree 12 := .close 15 0x536263525341321043ba65a721b575b4a5b3b7a3a653b253a34143b0b730
private theorem box19941_27_gram445_checked : box19941_27_gram445.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram441_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram445_run (by decide +kernel)

def box19941_27_gram441 : Tree 12 := .split 23 0x70b46532632074ba60526532657150414031b73063206120a5b360524351a341b0415041403143b043baa1b454b1 3 11 (-66553176170742) box19941_27_gram442 box19941_27_gram445
private theorem box19941_27_gram441_checked : box19941_27_gram441.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram440_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram441_run box19941_27_gram441_left_eq box19941_27_gram441_right_eq box19941_27_gram442_checked box19941_27_gram445_checked

private def box19941_27_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram440_right.bind (run row19941Orientation.signs 26 0x74ba93b887b3b74174bab74174bab74174bab74174bab74174ba91a4b974a974b74174bab73070b4a354435174baa9b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram446_run0 : Option (Grid 12) := box19941_27_gram446_run0Rows.map Grid.ofRows
private theorem box19941_27_gram446_run0_eq : (box19941_27_gram440_right.bind (run row19941Orientation.signs 26 0x74ba93b887b3b74174bab74174bab74174bab74174bab74174ba91a4b974a974b74174bab73070b4a354435174baa9b4a1b454b1)) = box19941_27_gram446_run0 := by decide +kernel

private theorem box19941_27_gram446_run : box19941_27_gram440_right.bind (run row19941Orientation.signs 26 0x74ba93b887b3b74174bab74174bab74174bab74174bab74174ba91a4b974a974b74174bab73070b4a354435174baa9b4a1b454b1) = box19941_27_gram446_run0 :=
  box19941_27_gram446_run0_eq

private def box19941_27_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram446_run0 0 0 3 11 (-66553176170742) false).map Grid.toRows)
private def box19941_27_gram446_left : Option (Grid 12) := box19941_27_gram446_leftRows.map Grid.ofRows
private theorem box19941_27_gram446_left_eq : splitChild? row19941Orientation.signs box19941_27_gram446_run0 0 0 3 11 (-66553176170742) false = box19941_27_gram446_left := by decide +kernel

private def box19941_27_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram446_run0 0 0 3 11 (-66553176170742) true).map Grid.toRows)
private def box19941_27_gram446_right : Option (Grid 12) := box19941_27_gram446_rightRows.map Grid.ofRows
private theorem box19941_27_gram446_right_eq : splitChild? row19941Orientation.signs box19941_27_gram446_run0 0 0 3 11 (-66553176170742) true = box19941_27_gram446_right := by decide +kernel

private def box19941_27_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram446_left.bind (run row19941Orientation.signs 7 0x74bab74174ba43baa5b3b253b741))).map Grid.toRows)
private def box19941_27_gram447_run0 : Option (Grid 12) := box19941_27_gram447_run0Rows.map Grid.ofRows
private theorem box19941_27_gram447_run0_eq : (box19941_27_gram446_left.bind (run row19941Orientation.signs 7 0x74bab74174ba43baa5b3b253b741)) = box19941_27_gram447_run0 := by decide +kernel

private theorem box19941_27_gram447_run : box19941_27_gram446_left.bind (run row19941Orientation.signs 7 0x74bab74174ba43baa5b3b253b741) = box19941_27_gram447_run0 :=
  box19941_27_gram447_run0_eq

private def box19941_27_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram447_run0 0 0 1 11 (129890654105473) false).map Grid.toRows)
private def box19941_27_gram447_left : Option (Grid 12) := box19941_27_gram447_leftRows.map Grid.ofRows
private theorem box19941_27_gram447_left_eq : splitChild? row19941Orientation.signs box19941_27_gram447_run0 0 0 1 11 (129890654105473) false = box19941_27_gram447_left := by decide +kernel

private def box19941_27_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram447_run0 0 0 1 11 (129890654105473) true).map Grid.toRows)
private def box19941_27_gram447_right : Option (Grid 12) := box19941_27_gram447_rightRows.map Grid.ofRows
private theorem box19941_27_gram447_right_eq : splitChild? row19941Orientation.signs box19941_27_gram447_run0 0 0 1 11 (129890654105473) true = box19941_27_gram447_right := by decide +kernel

private def box19941_27_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram447_left.bind (run row19941Orientation.signs 32 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b360b39783b683a653b25361535362605265326032b67193714351b741502121306120321074ba93b863b821b5b9749174a35487b39783a5b154b1b671b051b741))).map Grid.toRows)
private def box19941_27_gram448_run0 : Option (Grid 12) := box19941_27_gram448_run0Rows.map Grid.ofRows
private theorem box19941_27_gram448_run0_eq : (box19941_27_gram447_left.bind (run row19941Orientation.signs 32 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b360b39783b683a653b25361535362605265326032b67193714351b741502121306120321074ba93b863b821b5b9749174a35487b39783a5b154b1b671b051b741)) = box19941_27_gram448_run0 := by decide +kernel

private def box19941_27_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram448_run0.bind (run row19941Orientation.signs 24 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b3))).map Grid.toRows)
private def box19941_27_gram448_run32 : Option (Grid 12) := box19941_27_gram448_run32Rows.map Grid.ofRows
private theorem box19941_27_gram448_run32_eq : (box19941_27_gram448_run0.bind (run row19941Orientation.signs 24 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b3)) = box19941_27_gram448_run32 := by decide +kernel

private theorem box19941_27_gram448_run : box19941_27_gram447_left.bind (run row19941Orientation.signs 56 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b360b39783b683a653b25361535362605265326032b67193714351b741502121306120321074ba93b863b821b5b9749174a35487b39783a5b154b1b671b051b741) = box19941_27_gram448_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b360b39783b683a653b25361535362605265326032b67193714351b741502121306120321074ba93b863b821b5b9749174a35487b39783a5b154b1b671b051b741 box19941_27_gram448_run0_eq (box19941_27_gram448_run32_eq)

def box19941_27_gram448 : Tree 12 := .close 56 0xa276a67575b47294a5b3a2b3b2535362a632653242b163916120321074ba93b8a296729621b5b9749174a354a2b392b360b39783b683a653b25361535362605265326032b67193714351b741502121306120321074ba93b863b821b5b9749174a35487b39783a5b154b1b671b051b741
private theorem box19941_27_gram448_checked : box19941_27_gram448.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram447_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram448_run (by decide +kernel)

private def box19941_27_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram447_right.bind (run row19941Orientation.signs 27 0xa362a63263b063b8b6a7a354a2b3a653b2536052b63265326381435132b0b6206120a35481b3605254b153b150b1b671b051b731b031))).map Grid.toRows)
private def box19941_27_gram449_run0 : Option (Grid 12) := box19941_27_gram449_run0Rows.map Grid.ofRows
private theorem box19941_27_gram449_run0_eq : (box19941_27_gram447_right.bind (run row19941Orientation.signs 27 0xa362a63263b063b8b6a7a354a2b3a653b2536052b63265326381435132b0b6206120a35481b3605254b153b150b1b671b051b731b031)) = box19941_27_gram449_run0 := by decide +kernel

private theorem box19941_27_gram449_run : box19941_27_gram447_right.bind (run row19941Orientation.signs 27 0xa362a63263b063b8b6a7a354a2b3a653b2536052b63265326381435132b0b6206120a35481b3605254b153b150b1b671b051b731b031) = box19941_27_gram449_run0 :=
  box19941_27_gram449_run0_eq

def box19941_27_gram449 : Tree 12 := .close 27 0xa362a63263b063b8b6a7a354a2b3a653b2536052b63265326381435132b0b6206120a35481b3605254b153b150b1b671b051b731b031
private theorem box19941_27_gram449_checked : box19941_27_gram449.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram447_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram449_run (by decide +kernel)

def box19941_27_gram447 : Tree 12 := .split 7 0x74bab74174ba43baa5b3b253b741 1 11 (129890654105473) box19941_27_gram448 box19941_27_gram449
private theorem box19941_27_gram447_checked : box19941_27_gram447.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram446_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram447_run box19941_27_gram447_left_eq box19941_27_gram447_right_eq box19941_27_gram448_checked box19941_27_gram449_checked

private def box19941_27_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram446_right.bind (run row19941Orientation.signs 32 0xa2767294a2b3b2535362a63242b1a3512130632032107296a27621b57294a5b3a2b392b39783a653b25353626052653242b150b19371a35142312130321043ba93b863b821b5b974917487b3a5b39783b083b253b671b741))).map Grid.toRows)
private def box19941_27_gram450_run0 : Option (Grid 12) := box19941_27_gram450_run0Rows.map Grid.ofRows
private theorem box19941_27_gram450_run0_eq : (box19941_27_gram446_right.bind (run row19941Orientation.signs 32 0xa2767294a2b3b2535362a63242b1a3512130632032107296a27621b57294a5b3a2b392b39783a653b25353626052653242b150b19371a35142312130321043ba93b863b821b5b974917487b3a5b39783b083b253b671b741)) = box19941_27_gram450_run0 := by decide +kernel

private def box19941_27_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram450_run0.bind (run row19941Orientation.signs 12 0xa2767294a2b3b2535362a63242b1a3512130632032107296))).map Grid.toRows)
private def box19941_27_gram450_run32 : Option (Grid 12) := box19941_27_gram450_run32Rows.map Grid.ofRows
private theorem box19941_27_gram450_run32_eq : (box19941_27_gram450_run0.bind (run row19941Orientation.signs 12 0xa2767294a2b3b2535362a63242b1a3512130632032107296)) = box19941_27_gram450_run32 := by decide +kernel

private theorem box19941_27_gram450_run : box19941_27_gram446_right.bind (run row19941Orientation.signs 44 0xa2767294a2b3b2535362a63242b1a3512130632032107296a27621b57294a5b3a2b392b39783a653b25353626052653242b150b19371a35142312130321043ba93b863b821b5b974917487b3a5b39783b083b253b671b741) = box19941_27_gram450_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xa2767294a2b3b2535362a63242b1a3512130632032107296a27621b57294a5b3a2b392b39783a653b25353626052653242b150b19371a35142312130321043ba93b863b821b5b974917487b3a5b39783b083b253b671b741 box19941_27_gram450_run0_eq (box19941_27_gram450_run32_eq)

def box19941_27_gram450 : Tree 12 := .close 44 0xa2767294a2b3b2535362a63242b1a3512130632032107296a27621b57294a5b3a2b392b39783a653b25353626052653242b150b19371a35142312130321043ba93b863b821b5b974917487b3a5b39783b083b253b671b741
private theorem box19941_27_gram450_checked : box19941_27_gram450.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram446_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram450_run (by decide +kernel)

def box19941_27_gram446 : Tree 12 := .split 26 0x74ba93b887b3b74174bab74174bab74174bab74174bab74174ba91a4b974a974b74174bab73070b4a354435174baa9b4a1b454b1 3 11 (-66553176170742) box19941_27_gram447 box19941_27_gram450
private theorem box19941_27_gram446_checked : box19941_27_gram446.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram440_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram446_run box19941_27_gram446_left_eq box19941_27_gram446_right_eq box19941_27_gram447_checked box19941_27_gram450_checked

def box19941_27_gram440 : Tree 12 := .split 6 0xb73070817541a5b4b051b731 4 11 (96003797649717) box19941_27_gram441 box19941_27_gram446
private theorem box19941_27_gram440_checked : box19941_27_gram440.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram439_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram440_run box19941_27_gram440_left_eq box19941_27_gram440_right_eq box19941_27_gram441_checked box19941_27_gram446_checked

private def box19941_27_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram439_right.bind (run row19941Orientation.signs 28 0xa36263ba63b8a6b3a2b3b683b6326381a354a5b381b3615361526532a5b163814351b341a34143baa1b481b3b25354b143b1b671b341b731))).map Grid.toRows)
private def box19941_27_gram451_run0 : Option (Grid 12) := box19941_27_gram451_run0Rows.map Grid.ofRows
private theorem box19941_27_gram451_run0_eq : (box19941_27_gram439_right.bind (run row19941Orientation.signs 28 0xa36263ba63b8a6b3a2b3b683b6326381a354a5b381b3615361526532a5b163814351b341a34143baa1b481b3b25354b143b1b671b341b731)) = box19941_27_gram451_run0 := by decide +kernel

private theorem box19941_27_gram451_run : box19941_27_gram439_right.bind (run row19941Orientation.signs 28 0xa36263ba63b8a6b3a2b3b683b6326381a354a5b381b3615361526532a5b163814351b341a34143baa1b481b3b25354b143b1b671b341b731) = box19941_27_gram451_run0 :=
  box19941_27_gram451_run0_eq

def box19941_27_gram451 : Tree 12 := .close 28 0xa36263ba63b8a6b3a2b3b683b6326381a354a5b381b3615361526532a5b163814351b341a34143baa1b481b3b25354b143b1b671b341b731
private theorem box19941_27_gram451_checked : box19941_27_gram451.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram439_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram451_run (by decide +kernel)

def box19941_27_gram439 : Tree 12 := .split 1 0x81b3 1 11 (141186272924059) box19941_27_gram440 box19941_27_gram451
private theorem box19941_27_gram439_checked : box19941_27_gram439.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram438_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram439_run box19941_27_gram439_left_eq box19941_27_gram439_right_eq box19941_27_gram440_checked box19941_27_gram451_checked

private def box19941_27_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram438_right.bind (run row19941Orientation.signs 24 0x1063615363b261b260b25362b6526152653260326320b683b25363b26052b671b72132b050b4b683b083b253403143b0))).map Grid.toRows)
private def box19941_27_gram452_run0 : Option (Grid 12) := box19941_27_gram452_run0Rows.map Grid.ofRows
private theorem box19941_27_gram452_run0_eq : (box19941_27_gram438_right.bind (run row19941Orientation.signs 24 0x1063615363b261b260b25362b6526152653260326320b683b25363b26052b671b72132b050b4b683b083b253403143b0)) = box19941_27_gram452_run0 := by decide +kernel

private theorem box19941_27_gram452_run : box19941_27_gram438_right.bind (run row19941Orientation.signs 24 0x1063615363b261b260b25362b6526152653260326320b683b25363b26052b671b72132b050b4b683b083b253403143b0) = box19941_27_gram452_run0 :=
  box19941_27_gram452_run0_eq

def box19941_27_gram452 : Tree 12 := .close 24 0x1063615363b261b260b25362b6526152653260326320b683b25363b26052b671b72132b050b4b683b083b253403143b0
private theorem box19941_27_gram452_checked : box19941_27_gram452.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram438_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram452_run (by decide +kernel)

def box19941_27_gram438 : Tree 12 := .split 3 0x43baa2b554b1 3 11 (-53778812359896) box19941_27_gram439 box19941_27_gram452
private theorem box19941_27_gram438_checked : box19941_27_gram438.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram436_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram438_run box19941_27_gram438_left_eq box19941_27_gram438_right_eq box19941_27_gram439_checked box19941_27_gram452_checked

def box19941_27_gram436 : Tree 12 := .split 1 0xb051 4 11 (73412560012546) box19941_27_gram437 box19941_27_gram438
private theorem box19941_27_gram436_checked : box19941_27_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram435_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram436_run box19941_27_gram436_left_eq box19941_27_gram436_right_eq box19941_27_gram437_checked box19941_27_gram438_checked

private def box19941_27_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram435_right.bind (run row19941Orientation.signs 1 0xb081))).map Grid.toRows)
private def box19941_27_gram453_run0 : Option (Grid 12) := box19941_27_gram453_run0Rows.map Grid.ofRows
private theorem box19941_27_gram453_run0_eq : (box19941_27_gram435_right.bind (run row19941Orientation.signs 1 0xb081)) = box19941_27_gram453_run0 := by decide +kernel

private theorem box19941_27_gram453_run : box19941_27_gram435_right.bind (run row19941Orientation.signs 1 0xb081) = box19941_27_gram453_run0 :=
  box19941_27_gram453_run0_eq

def box19941_27_gram453 : Tree 12 := .close 1 0xb081
private theorem box19941_27_gram453_checked : box19941_27_gram453.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram435_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram453_run (by decide +kernel)

def box19941_27_gram435 : Tree 12 := .split 2 0xb083b253 1 11 (163777510561230) box19941_27_gram436 box19941_27_gram453
private theorem box19941_27_gram435_checked : box19941_27_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram423_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram435_run box19941_27_gram435_left_eq box19941_27_gram435_right_eq box19941_27_gram436_checked box19941_27_gram453_checked

def box19941_27_gram423 : Tree 12 := .split 0 0x0 3 11 (-79327539981587) box19941_27_gram424 box19941_27_gram435
theorem box19941_27_gram423_checked : box19941_27_gram423.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram422_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram423_run box19941_27_gram423_left_eq box19941_27_gram423_right_eq box19941_27_gram424_checked box19941_27_gram435_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
