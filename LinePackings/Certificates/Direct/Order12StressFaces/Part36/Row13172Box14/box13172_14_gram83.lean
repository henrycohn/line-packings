module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram17_right.bind (run row13172Orientation.signs 15 0x70a3a031a072a231213032102130321021a3a273321021a3a273213032a7))).map Grid.toRows)
private def box13172_14_gram83_run0 : Option (Grid 12) := box13172_14_gram83_run0Rows.map Grid.ofRows
private theorem box13172_14_gram83_run0_eq : (box13172_14_gram17_right.bind (run row13172Orientation.signs 15 0x70a3a031a072a231213032102130321021a3a273321021a3a273213032a7)) = box13172_14_gram83_run0 := by decide +kernel

private theorem box13172_14_gram83_run : box13172_14_gram17_right.bind (run row13172Orientation.signs 15 0x70a3a031a072a231213032102130321021a3a273321021a3a273213032a7) = box13172_14_gram83_run0 :=
  box13172_14_gram83_run0_eq

private def box13172_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram83_run0 0 0 3 4 (68763200462175) false).map Grid.toRows)
private def box13172_14_gram83_left : Option (Grid 12) := box13172_14_gram83_leftRows.map Grid.ofRows
private theorem box13172_14_gram83_left_eq : splitChild? row13172Orientation.signs box13172_14_gram83_run0 0 0 3 4 (68763200462175) false = box13172_14_gram83_left := by decide +kernel

private def box13172_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram83_run0 0 0 3 4 (68763200462175) true).map Grid.toRows)
private def box13172_14_gram83_right : Option (Grid 12) := box13172_14_gram83_rightRows.map Grid.ofRows
private theorem box13172_14_gram83_right_eq : splitChild? row13172Orientation.signs box13172_14_gram83_run0 0 0 3 4 (68763200462175) true = box13172_14_gram83_right := by decide +kernel

private def box13172_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram83_left.bind (run row13172Orientation.signs 5 0x40a3a073407370437032))).map Grid.toRows)
private def box13172_14_gram84_run0 : Option (Grid 12) := box13172_14_gram84_run0Rows.map Grid.ofRows
private theorem box13172_14_gram84_run0_eq : (box13172_14_gram83_left.bind (run row13172Orientation.signs 5 0x40a3a073407370437032)) = box13172_14_gram84_run0 := by decide +kernel

private theorem box13172_14_gram84_run : box13172_14_gram83_left.bind (run row13172Orientation.signs 5 0x40a3a073407370437032) = box13172_14_gram84_run0 :=
  box13172_14_gram84_run0_eq

def box13172_14_gram84 : Tree 12 := .close 5 0x40a3a073407370437032
private theorem box13172_14_gram84_checked : box13172_14_gram84.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram84_run (by decide +kernel)

private def box13172_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram83_right.bind (run row13172Orientation.signs 1 0x21a3))).map Grid.toRows)
private def box13172_14_gram85_run0 : Option (Grid 12) := box13172_14_gram85_run0Rows.map Grid.ofRows
private theorem box13172_14_gram85_run0_eq : (box13172_14_gram83_right.bind (run row13172Orientation.signs 1 0x21a3)) = box13172_14_gram85_run0 := by decide +kernel

private theorem box13172_14_gram85_run : box13172_14_gram83_right.bind (run row13172Orientation.signs 1 0x21a3) = box13172_14_gram85_run0 :=
  box13172_14_gram85_run0_eq

private def box13172_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram85_run0 0 0 3 4 (88755619563908) false).map Grid.toRows)
private def box13172_14_gram85_left : Option (Grid 12) := box13172_14_gram85_leftRows.map Grid.ofRows
private theorem box13172_14_gram85_left_eq : splitChild? row13172Orientation.signs box13172_14_gram85_run0 0 0 3 4 (88755619563908) false = box13172_14_gram85_left := by decide +kernel

private def box13172_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram85_run0 0 0 3 4 (88755619563908) true).map Grid.toRows)
private def box13172_14_gram85_right : Option (Grid 12) := box13172_14_gram85_rightRows.map Grid.ofRows
private theorem box13172_14_gram85_right_eq : splitChild? row13172Orientation.signs box13172_14_gram85_run0 0 0 3 4 (88755619563908) true = box13172_14_gram85_right := by decide +kernel

private def box13172_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram85_left.bind (run row13172Orientation.signs 8 0x40a3a0737043a372a231403121303210))).map Grid.toRows)
private def box13172_14_gram86_run0 : Option (Grid 12) := box13172_14_gram86_run0Rows.map Grid.ofRows
private theorem box13172_14_gram86_run0_eq : (box13172_14_gram85_left.bind (run row13172Orientation.signs 8 0x40a3a0737043a372a231403121303210)) = box13172_14_gram86_run0 := by decide +kernel

private theorem box13172_14_gram86_run : box13172_14_gram85_left.bind (run row13172Orientation.signs 8 0x40a3a0737043a372a231403121303210) = box13172_14_gram86_run0 :=
  box13172_14_gram86_run0_eq

def box13172_14_gram86 : Tree 12 := .close 8 0x40a3a0737043a372a231403121303210
private theorem box13172_14_gram86_checked : box13172_14_gram86.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram85_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram86_run (by decide +kernel)

private def box13172_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram85_right.bind (run row13172Orientation.signs 2 0x70434031))).map Grid.toRows)
private def box13172_14_gram87_run0 : Option (Grid 12) := box13172_14_gram87_run0Rows.map Grid.ofRows
private theorem box13172_14_gram87_run0_eq : (box13172_14_gram85_right.bind (run row13172Orientation.signs 2 0x70434031)) = box13172_14_gram87_run0 := by decide +kernel

private theorem box13172_14_gram87_run : box13172_14_gram85_right.bind (run row13172Orientation.signs 2 0x70434031) = box13172_14_gram87_run0 :=
  box13172_14_gram87_run0_eq

private def box13172_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram87_run0 0 0 3 10 (-69275108967943) false).map Grid.toRows)
private def box13172_14_gram87_left : Option (Grid 12) := box13172_14_gram87_leftRows.map Grid.ofRows
private theorem box13172_14_gram87_left_eq : splitChild? row13172Orientation.signs box13172_14_gram87_run0 0 0 3 10 (-69275108967943) false = box13172_14_gram87_left := by decide +kernel

private def box13172_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram87_run0 0 0 3 10 (-69275108967943) true).map Grid.toRows)
private def box13172_14_gram87_right : Option (Grid 12) := box13172_14_gram87_rightRows.map Grid.ofRows
private theorem box13172_14_gram87_right_eq : splitChild? row13172Orientation.signs box13172_14_gram87_run0 0 0 3 10 (-69275108967943) true = box13172_14_gram87_right := by decide +kernel

private def box13172_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram87_left.bind (run row13172Orientation.signs 27 0x2130321042a621a3a273a23121306420321042a621a3a273a231423121306420321042a621a3a273607242312130321021a370a3a031))).map Grid.toRows)
private def box13172_14_gram88_run0 : Option (Grid 12) := box13172_14_gram88_run0Rows.map Grid.ofRows
private theorem box13172_14_gram88_run0_eq : (box13172_14_gram87_left.bind (run row13172Orientation.signs 27 0x2130321042a621a3a273a23121306420321042a621a3a273a231423121306420321042a621a3a273607242312130321021a370a3a031)) = box13172_14_gram88_run0 := by decide +kernel

private theorem box13172_14_gram88_run : box13172_14_gram87_left.bind (run row13172Orientation.signs 27 0x2130321042a621a3a273a23121306420321042a621a3a273a231423121306420321042a621a3a273607242312130321021a370a3a031) = box13172_14_gram88_run0 :=
  box13172_14_gram88_run0_eq

private def box13172_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram88_run0 0 0 3 4 (98751829114774) false).map Grid.toRows)
private def box13172_14_gram88_left : Option (Grid 12) := box13172_14_gram88_leftRows.map Grid.ofRows
private theorem box13172_14_gram88_left_eq : splitChild? row13172Orientation.signs box13172_14_gram88_run0 0 0 3 4 (98751829114774) false = box13172_14_gram88_left := by decide +kernel

private def box13172_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram88_run0 0 0 3 4 (98751829114774) true).map Grid.toRows)
private def box13172_14_gram88_right : Option (Grid 12) := box13172_14_gram88_rightRows.map Grid.ofRows
private theorem box13172_14_gram88_right_eq : splitChild? row13172Orientation.signs box13172_14_gram88_run0 0 0 3 4 (98751829114774) true = box13172_14_gram88_right := by decide +kernel

private def box13172_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram88_left.bind (run row13172Orientation.signs 4 0xa073a04370434031))).map Grid.toRows)
private def box13172_14_gram89_run0 : Option (Grid 12) := box13172_14_gram89_run0Rows.map Grid.ofRows
private theorem box13172_14_gram89_run0_eq : (box13172_14_gram88_left.bind (run row13172Orientation.signs 4 0xa073a04370434031)) = box13172_14_gram89_run0 := by decide +kernel

private theorem box13172_14_gram89_run : box13172_14_gram88_left.bind (run row13172Orientation.signs 4 0xa073a04370434031) = box13172_14_gram89_run0 :=
  box13172_14_gram89_run0_eq

def box13172_14_gram89 : Tree 12 := .close 4 0xa073a04370434031
private theorem box13172_14_gram89_checked : box13172_14_gram89.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram89_run (by decide +kernel)

private def box13172_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram88_right.bind (run row13172Orientation.signs 18 0xa36263b993b8b3a7b3a4b341a23163a0b740b140b0a4a073b04270324231403121303210))).map Grid.toRows)
private def box13172_14_gram90_run0 : Option (Grid 12) := box13172_14_gram90_run0Rows.map Grid.ofRows
private theorem box13172_14_gram90_run0_eq : (box13172_14_gram88_right.bind (run row13172Orientation.signs 18 0xa36263b993b8b3a7b3a4b341a23163a0b740b140b0a4a073b04270324231403121303210)) = box13172_14_gram90_run0 := by decide +kernel

private theorem box13172_14_gram90_run : box13172_14_gram88_right.bind (run row13172Orientation.signs 18 0xa36263b993b8b3a7b3a4b341a23163a0b740b140b0a4a073b04270324231403121303210) = box13172_14_gram90_run0 :=
  box13172_14_gram90_run0_eq

def box13172_14_gram90 : Tree 12 := .close 18 0xa36263b993b8b3a7b3a4b341a23163a0b740b140b0a4a073b04270324231403121303210
private theorem box13172_14_gram90_checked : box13172_14_gram90.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram90_run (by decide +kernel)

def box13172_14_gram88 : Tree 12 := .split 27 0x2130321042a621a3a273a23121306420321042a621a3a273a231423121306420321042a621a3a273607242312130321021a370a3a031 3 4 (98751829114774) box13172_14_gram89 box13172_14_gram90
private theorem box13172_14_gram88_checked : box13172_14_gram88.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram88_run box13172_14_gram88_left_eq box13172_14_gram88_right_eq box13172_14_gram89_checked box13172_14_gram90_checked

private def box13172_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram87_right.bind (run row13172Orientation.signs 4 0xa073a043a372a231))).map Grid.toRows)
private def box13172_14_gram91_run0 : Option (Grid 12) := box13172_14_gram91_run0Rows.map Grid.ofRows
private theorem box13172_14_gram91_run0_eq : (box13172_14_gram87_right.bind (run row13172Orientation.signs 4 0xa073a043a372a231)) = box13172_14_gram91_run0 := by decide +kernel

private theorem box13172_14_gram91_run : box13172_14_gram87_right.bind (run row13172Orientation.signs 4 0xa073a043a372a231) = box13172_14_gram91_run0 :=
  box13172_14_gram91_run0_eq

def box13172_14_gram91 : Tree 12 := .close 4 0xa073a043a372a231
private theorem box13172_14_gram91_checked : box13172_14_gram91.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram91_run (by decide +kernel)

def box13172_14_gram87 : Tree 12 := .split 2 0x70434031 3 10 (-69275108967943) box13172_14_gram88 box13172_14_gram91
private theorem box13172_14_gram87_checked : box13172_14_gram87.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram87_run box13172_14_gram87_left_eq box13172_14_gram87_right_eq box13172_14_gram88_checked box13172_14_gram91_checked

def box13172_14_gram85 : Tree 12 := .split 1 0x21a3 3 4 (88755619563908) box13172_14_gram86 box13172_14_gram87
private theorem box13172_14_gram85_checked : box13172_14_gram85.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram83_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram85_run box13172_14_gram85_left_eq box13172_14_gram85_right_eq box13172_14_gram86_checked box13172_14_gram87_checked

def box13172_14_gram83 : Tree 12 := .split 15 0x70a3a031a072a231213032102130321021a3a273321021a3a273213032a7 3 4 (68763200462175) box13172_14_gram84 box13172_14_gram85
theorem box13172_14_gram83_checked : box13172_14_gram83.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box13172_14_gram83_run box13172_14_gram83_left_eq box13172_14_gram83_right_eq box13172_14_gram84_checked box13172_14_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
