module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box23072_4_start : Option (Grid 12) := box23072_4_startRows.map Grid.ofRows
private theorem box23072_4_start_eq : (some (angleStart row23072Pattern row23072Cuts (205265626766245, 205635062673177))) = box23072_4_start := by decide +kernel

private def box23072_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_start.bind (run row23072Orientation.signs 14 0x746021303210718570647183215365727385a06476a2a06264903210))).map Grid.toRows)
private def box23072_4_gram0_run0 : Option (Grid 12) := box23072_4_gram0_run0Rows.map Grid.ofRows
private theorem box23072_4_gram0_run0_eq : (box23072_4_start.bind (run row23072Orientation.signs 14 0x746021303210718570647183215365727385a06476a2a06264903210)) = box23072_4_gram0_run0 := by decide +kernel

private theorem box23072_4_gram0_run : box23072_4_start.bind (run row23072Orientation.signs 14 0x746021303210718570647183215365727385a06476a2a06264903210) = box23072_4_gram0_run0 :=
  box23072_4_gram0_run0_eq

private def box23072_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram0_run0 0 0 1 11 (111770001300543) false).map Grid.toRows)
private def box23072_4_gram0_left : Option (Grid 12) := box23072_4_gram0_leftRows.map Grid.ofRows
private theorem box23072_4_gram0_left_eq : splitChild? row23072Orientation.signs box23072_4_gram0_run0 0 0 1 11 (111770001300543) false = box23072_4_gram0_left := by decide +kernel

private def box23072_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram0_run0 0 0 1 11 (111770001300543) true).map Grid.toRows)
private def box23072_4_gram0_right : Option (Grid 12) := box23072_4_gram0_rightRows.map Grid.ofRows
private theorem box23072_4_gram0_right_eq : splitChild? row23072Orientation.signs box23072_4_gram0_run0 0 0 1 11 (111770001300543) true = box23072_4_gram0_right := by decide +kernel

private def box23072_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box23072_4_gram1_run0 : Option (Grid 12) := box23072_4_gram1_run0Rows.map Grid.ofRows
private theorem box23072_4_gram1_run0_eq : (box23072_4_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23072_4_gram1_run0 := by decide +kernel

private theorem box23072_4_gram1_run : box23072_4_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23072_4_gram1_run0 :=
  box23072_4_gram1_run0_eq

private def box23072_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram1_run0 0 0 1 11 (64837470614226) false).map Grid.toRows)
private def box23072_4_gram1_left : Option (Grid 12) := box23072_4_gram1_leftRows.map Grid.ofRows
private theorem box23072_4_gram1_left_eq : splitChild? row23072Orientation.signs box23072_4_gram1_run0 0 0 1 11 (64837470614226) false = box23072_4_gram1_left := by decide +kernel

private def box23072_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram1_run0 0 0 1 11 (64837470614226) true).map Grid.toRows)
private def box23072_4_gram1_right : Option (Grid 12) := box23072_4_gram1_rightRows.map Grid.ofRows
private theorem box23072_4_gram1_right_eq : splitChild? row23072Orientation.signs box23072_4_gram1_run0 0 0 1 11 (64837470614226) true = box23072_4_gram1_right := by decide +kernel

private theorem box23072_4_gram2_run : box23072_4_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_4_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_4_gram1_left

private def box23072_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram1_left 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box23072_4_gram2_left : Option (Grid 12) := box23072_4_gram2_leftRows.map Grid.ofRows
private theorem box23072_4_gram2_left_eq : splitChild? row23072Orientation.signs box23072_4_gram1_left 0 0 0 5 (162541575793228) false = box23072_4_gram2_left := by decide +kernel

private def box23072_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram1_left 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box23072_4_gram2_right : Option (Grid 12) := box23072_4_gram2_rightRows.map Grid.ofRows
private theorem box23072_4_gram2_right_eq : splitChild? row23072Orientation.signs box23072_4_gram1_left 0 0 0 5 (162541575793228) true = box23072_4_gram2_right := by decide +kernel

private def box23072_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram2_left.bind (run row23072Orientation.signs 15 0x21b661a421303210a1b8a8b76152b781b751b25171207153705321505310))).map Grid.toRows)
private def box23072_4_gram3_run0 : Option (Grid 12) := box23072_4_gram3_run0Rows.map Grid.ofRows
private theorem box23072_4_gram3_run0_eq : (box23072_4_gram2_left.bind (run row23072Orientation.signs 15 0x21b661a421303210a1b8a8b76152b781b751b25171207153705321505310)) = box23072_4_gram3_run0 := by decide +kernel

private theorem box23072_4_gram3_run : box23072_4_gram2_left.bind (run row23072Orientation.signs 15 0x21b661a421303210a1b8a8b76152b781b751b25171207153705321505310) = box23072_4_gram3_run0 :=
  box23072_4_gram3_run0_eq

def box23072_4_gram3 : Tree 12 := .close 15 0x21b661a421303210a1b8a8b76152b781b751b25171207153705321505310
private theorem box23072_4_gram3_checked : box23072_4_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram3_run (by decide +kernel)

private def box23072_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051))).map Grid.toRows)
private def box23072_4_gram4_run0 : Option (Grid 12) := box23072_4_gram4_run0Rows.map Grid.ofRows
private theorem box23072_4_gram4_run0_eq : (box23072_4_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051)) = box23072_4_gram4_run0 := by decide +kernel

private theorem box23072_4_gram4_run : box23072_4_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051) = box23072_4_gram4_run0 :=
  box23072_4_gram4_run0_eq

private def box23072_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram4_run0 0 0 1 11 (41371205271068) false).map Grid.toRows)
private def box23072_4_gram4_left : Option (Grid 12) := box23072_4_gram4_leftRows.map Grid.ofRows
private theorem box23072_4_gram4_left_eq : splitChild? row23072Orientation.signs box23072_4_gram4_run0 0 0 1 11 (41371205271068) false = box23072_4_gram4_left := by decide +kernel

private def box23072_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram4_run0 0 0 1 11 (41371205271068) true).map Grid.toRows)
private def box23072_4_gram4_right : Option (Grid 12) := box23072_4_gram4_rightRows.map Grid.ofRows
private theorem box23072_4_gram4_right_eq : splitChild? row23072Orientation.signs box23072_4_gram4_run0 0 0 1 11 (41371205271068) true = box23072_4_gram4_right := by decide +kernel

private def box23072_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram4_left.bind (run row23072Orientation.signs 14 0xb094b06440b1b4a1b0a1b960a1b8a8b7a1b4b781b751b451b051b941))).map Grid.toRows)
private def box23072_4_gram5_run0 : Option (Grid 12) := box23072_4_gram5_run0Rows.map Grid.ofRows
private theorem box23072_4_gram5_run0_eq : (box23072_4_gram4_left.bind (run row23072Orientation.signs 14 0xb094b06440b1b4a1b0a1b960a1b8a8b7a1b4b781b751b451b051b941)) = box23072_4_gram5_run0 := by decide +kernel

private theorem box23072_4_gram5_run : box23072_4_gram4_left.bind (run row23072Orientation.signs 14 0xb094b06440b1b4a1b0a1b960a1b8a8b7a1b4b781b751b451b051b941) = box23072_4_gram5_run0 :=
  box23072_4_gram5_run0_eq

def box23072_4_gram5 : Tree 12 := .close 14 0xb094b06440b1b4a1b0a1b960a1b8a8b7a1b4b781b751b451b051b941
private theorem box23072_4_gram5_checked : box23072_4_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram5_run (by decide +kernel)

private def box23072_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram4_right.bind (run row23072Orientation.signs 10 0x81baa1b8a8b1a861a164a1b461b0b46061b5b051))).map Grid.toRows)
private def box23072_4_gram6_run0 : Option (Grid 12) := box23072_4_gram6_run0Rows.map Grid.ofRows
private theorem box23072_4_gram6_run0_eq : (box23072_4_gram4_right.bind (run row23072Orientation.signs 10 0x81baa1b8a8b1a861a164a1b461b0b46061b5b051)) = box23072_4_gram6_run0 := by decide +kernel

private theorem box23072_4_gram6_run : box23072_4_gram4_right.bind (run row23072Orientation.signs 10 0x81baa1b8a8b1a861a164a1b461b0b46061b5b051) = box23072_4_gram6_run0 :=
  box23072_4_gram6_run0_eq

def box23072_4_gram6 : Tree 12 := .close 10 0x81baa1b8a8b1a861a164a1b461b0b46061b5b051
private theorem box23072_4_gram6_checked : box23072_4_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box23072_4_gram6_run (by decide +kernel)

def box23072_4_gram4 : Tree 12 := .split 2 0xb460b051 1 11 (41371205271068) box23072_4_gram5 box23072_4_gram6
private theorem box23072_4_gram4_checked : box23072_4_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_4_gram4_run box23072_4_gram4_left_eq box23072_4_gram4_right_eq box23072_4_gram5_checked box23072_4_gram6_checked

def box23072_4_gram2 : Tree 12 := .split 0 0x0 0 5 (162541575793228) box23072_4_gram3 box23072_4_gram4
private theorem box23072_4_gram2_checked : box23072_4_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_4_gram2_run box23072_4_gram2_left_eq box23072_4_gram2_right_eq box23072_4_gram3_checked box23072_4_gram4_checked

private def box23072_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5))).map Grid.toRows)
private def box23072_4_gram7_run0 : Option (Grid 12) := box23072_4_gram7_run0Rows.map Grid.ofRows
private theorem box23072_4_gram7_run0_eq : (box23072_4_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5)) = box23072_4_gram7_run0 := by decide +kernel

private theorem box23072_4_gram7_run : box23072_4_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5) = box23072_4_gram7_run0 :=
  box23072_4_gram7_run0_eq

private def box23072_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram7_run0 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box23072_4_gram7_left : Option (Grid 12) := box23072_4_gram7_leftRows.map Grid.ofRows
private theorem box23072_4_gram7_left_eq : splitChild? row23072Orientation.signs box23072_4_gram7_run0 0 0 0 5 (162541575793228) false = box23072_4_gram7_left := by decide +kernel

private def box23072_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram7_run0 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box23072_4_gram7_right : Option (Grid 12) := box23072_4_gram7_rightRows.map Grid.ofRows
private theorem box23072_4_gram7_right_eq : splitChild? row23072Orientation.signs box23072_4_gram7_run0 0 0 0 5 (162541575793228) true = box23072_4_gram7_right := by decide +kernel

private def box23072_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram7_left.bind (run row23072Orientation.signs 32 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152605275327132a861502165b061b06490215021305310321061b57385a164657260527532b051502165b061b021502130532032107385b0518051502121505310))).map Grid.toRows)
private def box23072_4_gram8_run0 : Option (Grid 12) := box23072_4_gram8_run0Rows.map Grid.ofRows
private theorem box23072_4_gram8_run0_eq : (box23072_4_gram7_left.bind (run row23072Orientation.signs 32 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152605275327132a861502165b061b06490215021305310321061b57385a164657260527532b051502165b061b021502130532032107385b0518051502121505310)) = box23072_4_gram8_run0 := by decide +kernel

private def box23072_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram8_run0.bind (run row23072Orientation.signs 20 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152))).map Grid.toRows)
private def box23072_4_gram8_run32 : Option (Grid 12) := box23072_4_gram8_run32Rows.map Grid.ofRows
private theorem box23072_4_gram8_run32_eq : (box23072_4_gram8_run0.bind (run row23072Orientation.signs 20 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152)) = box23072_4_gram8_run32 := by decide +kernel

private theorem box23072_4_gram8_run : box23072_4_gram7_left.bind (run row23072Orientation.signs 52 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152605275327132a861502165b061b06490215021305310321061b57385a164657260527532b051502165b061b021502130532032107385b0518051502121505310) = box23072_4_gram8_run32 :=
  run_from_eq row23072Orientation.signs 32 20 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152605275327132a861502165b061b06490215021305310321061b57385a164657260527532b051502165b061b021502130532032107385b0518051502121505310 box23072_4_gram8_run0_eq (box23072_4_gram8_run32_eq)

def box23072_4_gram8 : Tree 12 := .close 52 0xa0727032a281a871a2718231a8212150813021303210a287a1877385a164a0648253715380536152605275327132a861502165b061b06490215021305310321061b57385a164657260527532b051502165b061b021502130532032107385b0518051502121505310
private theorem box23072_4_gram8_checked : box23072_4_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram8_run (by decide +kernel)

private theorem box23072_4_gram9_run : box23072_4_gram7_right.bind (run row23072Orientation.signs 0 0x0) = box23072_4_gram7_right :=
  run_from_zero row23072Orientation.signs 0 box23072_4_gram7_right

private def box23072_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram7_right 0 0 1 11 (88303735957384) false).map Grid.toRows)
private def box23072_4_gram9_left : Option (Grid 12) := box23072_4_gram9_leftRows.map Grid.ofRows
private theorem box23072_4_gram9_left_eq : splitChild? row23072Orientation.signs box23072_4_gram7_right 0 0 1 11 (88303735957384) false = box23072_4_gram9_left := by decide +kernel

private def box23072_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram7_right 0 0 1 11 (88303735957384) true).map Grid.toRows)
private def box23072_4_gram9_right : Option (Grid 12) := box23072_4_gram9_rightRows.map Grid.ofRows
private theorem box23072_4_gram9_right_eq : splitChild? row23072Orientation.signs box23072_4_gram7_right 0 0 1 11 (88303735957384) true = box23072_4_gram9_right := by decide +kernel

private theorem box23072_4_gram10_run : box23072_4_gram9_left.bind (run row23072Orientation.signs 0 0x0) = box23072_4_gram9_left :=
  run_from_zero row23072Orientation.signs 0 box23072_4_gram9_left

private def box23072_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram9_left 0 0 0 5 (184088319233202) false).map Grid.toRows)
private def box23072_4_gram10_left : Option (Grid 12) := box23072_4_gram10_leftRows.map Grid.ofRows
private theorem box23072_4_gram10_left_eq : splitChild? row23072Orientation.signs box23072_4_gram9_left 0 0 0 5 (184088319233202) false = box23072_4_gram10_left := by decide +kernel

private def box23072_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram9_left 0 0 0 5 (184088319233202) true).map Grid.toRows)
private def box23072_4_gram10_right : Option (Grid 12) := box23072_4_gram10_rightRows.map Grid.ofRows
private theorem box23072_4_gram10_right_eq : splitChild? row23072Orientation.signs box23072_4_gram9_left 0 0 0 5 (184088319233202) true = box23072_4_gram10_right := by decide +kernel

private def box23072_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram10_left.bind (run row23072Orientation.signs 17 0x81baa1b8a187a16471537132a8612130321061b57385a16465b061b0b05121505310))).map Grid.toRows)
private def box23072_4_gram11_run0 : Option (Grid 12) := box23072_4_gram11_run0Rows.map Grid.ofRows
private theorem box23072_4_gram11_run0_eq : (box23072_4_gram10_left.bind (run row23072Orientation.signs 17 0x81baa1b8a187a16471537132a8612130321061b57385a16465b061b0b05121505310)) = box23072_4_gram11_run0 := by decide +kernel

private theorem box23072_4_gram11_run : box23072_4_gram10_left.bind (run row23072Orientation.signs 17 0x81baa1b8a187a16471537132a8612130321061b57385a16465b061b0b05121505310) = box23072_4_gram11_run0 :=
  box23072_4_gram11_run0_eq

def box23072_4_gram11 : Tree 12 := .close 17 0x81baa1b8a187a16471537132a8612130321061b57385a16465b061b0b05121505310
private theorem box23072_4_gram11_checked : box23072_4_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram11_run (by decide +kernel)

private def box23072_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram10_right.bind (run row23072Orientation.signs 8 0x41baa1b8a861a16461b0b490b960b051))).map Grid.toRows)
private def box23072_4_gram12_run0 : Option (Grid 12) := box23072_4_gram12_run0Rows.map Grid.ofRows
private theorem box23072_4_gram12_run0_eq : (box23072_4_gram10_right.bind (run row23072Orientation.signs 8 0x41baa1b8a861a16461b0b490b960b051)) = box23072_4_gram12_run0 := by decide +kernel

private theorem box23072_4_gram12_run : box23072_4_gram10_right.bind (run row23072Orientation.signs 8 0x41baa1b8a861a16461b0b490b960b051) = box23072_4_gram12_run0 :=
  box23072_4_gram12_run0_eq

def box23072_4_gram12 : Tree 12 := .close 8 0x41baa1b8a861a16461b0b490b960b051
private theorem box23072_4_gram12_checked : box23072_4_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box23072_4_gram12_run (by decide +kernel)

def box23072_4_gram10 : Tree 12 := .split 0 0x0 0 5 (184088319233202) box23072_4_gram11 box23072_4_gram12
private theorem box23072_4_gram10_checked : box23072_4_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box23072_4_gram10_run box23072_4_gram10_left_eq box23072_4_gram10_right_eq box23072_4_gram11_checked box23072_4_gram12_checked

private def box23072_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram9_right.bind (run row23072Orientation.signs 23 0xa87585baa5b885a7a587a8b1a851a587a851a587a185a5b1a851a587a164a86161b5a5b16510a16461b061b5b051))).map Grid.toRows)
private def box23072_4_gram13_run0 : Option (Grid 12) := box23072_4_gram13_run0Rows.map Grid.ofRows
private theorem box23072_4_gram13_run0_eq : (box23072_4_gram9_right.bind (run row23072Orientation.signs 23 0xa87585baa5b885a7a587a8b1a851a587a851a587a185a5b1a851a587a164a86161b5a5b16510a16461b061b5b051)) = box23072_4_gram13_run0 := by decide +kernel

private theorem box23072_4_gram13_run : box23072_4_gram9_right.bind (run row23072Orientation.signs 23 0xa87585baa5b885a7a587a8b1a851a587a851a587a185a5b1a851a587a164a86161b5a5b16510a16461b061b5b051) = box23072_4_gram13_run0 :=
  box23072_4_gram13_run0_eq

def box23072_4_gram13 : Tree 12 := .close 23 0xa87585baa5b885a7a587a8b1a851a587a851a587a185a5b1a851a587a164a86161b5a5b16510a16461b061b5b051
private theorem box23072_4_gram13_checked : box23072_4_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box23072_4_gram13_run (by decide +kernel)

def box23072_4_gram9 : Tree 12 := .split 0 0x0 1 11 (88303735957384) box23072_4_gram10 box23072_4_gram13
private theorem box23072_4_gram9_checked : box23072_4_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram7_right = true :=
  Tree.checkToFrom_split_eq box23072_4_gram9_run box23072_4_gram9_left_eq box23072_4_gram9_right_eq box23072_4_gram10_checked box23072_4_gram13_checked

def box23072_4_gram7 : Tree 12 := .split 2 0xa16061b5 0 5 (162541575793228) box23072_4_gram8 box23072_4_gram9
private theorem box23072_4_gram7_checked : box23072_4_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_4_gram7_run box23072_4_gram7_left_eq box23072_4_gram7_right_eq box23072_4_gram8_checked box23072_4_gram9_checked

def box23072_4_gram1 : Tree 12 := .split 13 0x5021213032102153213032102153213032102153213032102153 1 11 (64837470614226) box23072_4_gram2 box23072_4_gram7
private theorem box23072_4_gram1_checked : box23072_4_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_4_gram1_run box23072_4_gram1_left_eq box23072_4_gram1_right_eq box23072_4_gram2_checked box23072_4_gram7_checked

private def box23072_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_4_gram14_run0 : Option (Grid 12) := box23072_4_gram14_run0Rows.map Grid.ofRows
private theorem box23072_4_gram14_run0_eq : (box23072_4_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_4_gram14_run0 := by decide +kernel

private theorem box23072_4_gram14_run : box23072_4_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_4_gram14_run0 :=
  box23072_4_gram14_run0_eq

private def box23072_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram14_run0 0 0 1 11 (158702531986860) false).map Grid.toRows)
private def box23072_4_gram14_left : Option (Grid 12) := box23072_4_gram14_leftRows.map Grid.ofRows
private theorem box23072_4_gram14_left_eq : splitChild? row23072Orientation.signs box23072_4_gram14_run0 0 0 1 11 (158702531986860) false = box23072_4_gram14_left := by decide +kernel

private def box23072_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram14_run0 0 0 1 11 (158702531986860) true).map Grid.toRows)
private def box23072_4_gram14_right : Option (Grid 12) := box23072_4_gram14_rightRows.map Grid.ofRows
private theorem box23072_4_gram14_right_eq : splitChild? row23072Orientation.signs box23072_4_gram14_run0 0 0 1 11 (158702531986860) true = box23072_4_gram14_right := by decide +kernel

private def box23072_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram14_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051))).map Grid.toRows)
private def box23072_4_gram15_run0 : Option (Grid 12) := box23072_4_gram15_run0Rows.map Grid.ofRows
private theorem box23072_4_gram15_run0_eq : (box23072_4_gram14_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051)) = box23072_4_gram15_run0 := by decide +kernel

private theorem box23072_4_gram15_run : box23072_4_gram14_left.bind (run row23072Orientation.signs 6 0x54b161b0b460a16061b5b051) = box23072_4_gram15_run0 :=
  box23072_4_gram15_run0_eq

private def box23072_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram15_run0 0 0 0 5 (162541575793228) false).map Grid.toRows)
private def box23072_4_gram15_left : Option (Grid 12) := box23072_4_gram15_leftRows.map Grid.ofRows
private theorem box23072_4_gram15_left_eq : splitChild? row23072Orientation.signs box23072_4_gram15_run0 0 0 0 5 (162541575793228) false = box23072_4_gram15_left := by decide +kernel

private def box23072_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram15_run0 0 0 0 5 (162541575793228) true).map Grid.toRows)
private def box23072_4_gram15_right : Option (Grid 12) := box23072_4_gram15_rightRows.map Grid.ofRows
private theorem box23072_4_gram15_right_eq : splitChild? row23072Orientation.signs box23072_4_gram15_run0 0 0 0 5 (162541575793228) true = box23072_4_gram15_right := by decide +kernel

private def box23072_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram15_left.bind (run row23072Orientation.signs 32 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a8617461b0614061b451b351b251b051502161b06490b46054602150213053207120321061b57385a1647153705365b260527532b251b05180515021215065405310))).map Grid.toRows)
private def box23072_4_gram16_run0 : Option (Grid 12) := box23072_4_gram16_run0Rows.map Grid.ofRows
private theorem box23072_4_gram16_run0_eq : (box23072_4_gram15_left.bind (run row23072Orientation.signs 32 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a8617461b0614061b451b351b251b051502161b06490b46054602150213053207120321061b57385a1647153705365b260527532b251b05180515021215065405310)) = box23072_4_gram16_run0 := by decide +kernel

private def box23072_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram16_run0.bind (run row23072Orientation.signs 25 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a861))).map Grid.toRows)
private def box23072_4_gram16_run32 : Option (Grid 12) := box23072_4_gram16_run32Rows.map Grid.ofRows
private theorem box23072_4_gram16_run32_eq : (box23072_4_gram16_run0.bind (run row23072Orientation.signs 25 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a861)) = box23072_4_gram16_run32 := by decide +kernel

private theorem box23072_4_gram16_run : box23072_4_gram15_left.bind (run row23072Orientation.signs 57 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a8617461b0614061b451b351b251b051502161b06490b46054602150213053207120321061b57385a1647153705365b260527532b251b05180515021215065405310) = box23072_4_gram16_run32 :=
  run_from_eq row23072Orientation.signs 32 25 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a8617461b0614061b451b351b251b051502161b06490b46054602150213053207120321061b57385a1647153705365b260527532b251b05180515021215065405310 box23072_4_gram16_run0_eq (box23072_4_gram16_run32_eq)

def box23072_4_gram16 : Tree 12 := .close 57 0x7641762164b061b076a0b4a074a0213071206120321074ba71ba70baa187a087b7a4a164a0647153805370536052b732a8617461b0614061b451b351b251b051502161b06490b46054602150213053207120321061b57385a1647153705365b260527532b251b05180515021215065405310
private theorem box23072_4_gram16_checked : box23072_4_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram16_run (by decide +kernel)

private def box23072_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram15_right.bind (run row23072Orientation.signs 11 0xa587a164a86161b56510a16461b0b46061b5b0516510))).map Grid.toRows)
private def box23072_4_gram17_run0 : Option (Grid 12) := box23072_4_gram17_run0Rows.map Grid.ofRows
private theorem box23072_4_gram17_run0_eq : (box23072_4_gram15_right.bind (run row23072Orientation.signs 11 0xa587a164a86161b56510a16461b0b46061b5b0516510)) = box23072_4_gram17_run0 := by decide +kernel

private theorem box23072_4_gram17_run : box23072_4_gram15_right.bind (run row23072Orientation.signs 11 0xa587a164a86161b56510a16461b0b46061b5b0516510) = box23072_4_gram17_run0 :=
  box23072_4_gram17_run0_eq

private def box23072_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram17_run0 0 0 1 11 (135236266643701) false).map Grid.toRows)
private def box23072_4_gram17_left : Option (Grid 12) := box23072_4_gram17_leftRows.map Grid.ofRows
private theorem box23072_4_gram17_left_eq : splitChild? row23072Orientation.signs box23072_4_gram17_run0 0 0 1 11 (135236266643701) false = box23072_4_gram17_left := by decide +kernel

private def box23072_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_4_gram17_run0 0 0 1 11 (135236266643701) true).map Grid.toRows)
private def box23072_4_gram17_right : Option (Grid 12) := box23072_4_gram17_rightRows.map Grid.ofRows
private theorem box23072_4_gram17_right_eq : splitChild? row23072Orientation.signs box23072_4_gram17_run0 0 0 1 11 (135236266643701) true = box23072_4_gram17_right := by decide +kernel

private def box23072_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram17_left.bind (run row23072Orientation.signs 18 0x7621761071bab7a861a886a7a185a875a5b1a851a587a1647064a86161b061b5a5b1b051))).map Grid.toRows)
private def box23072_4_gram18_run0 : Option (Grid 12) := box23072_4_gram18_run0Rows.map Grid.ofRows
private theorem box23072_4_gram18_run0_eq : (box23072_4_gram17_left.bind (run row23072Orientation.signs 18 0x7621761071bab7a861a886a7a185a875a5b1a851a587a1647064a86161b061b5a5b1b051)) = box23072_4_gram18_run0 := by decide +kernel

private theorem box23072_4_gram18_run : box23072_4_gram17_left.bind (run row23072Orientation.signs 18 0x7621761071bab7a861a886a7a185a875a5b1a851a587a1647064a86161b061b5a5b1b051) = box23072_4_gram18_run0 :=
  box23072_4_gram18_run0_eq

def box23072_4_gram18 : Tree 12 := .close 18 0x7621761071bab7a861a886a7a185a875a5b1a851a587a1647064a86161b061b5a5b1b051
private theorem box23072_4_gram18_checked : box23072_4_gram18.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box23072_4_gram18_run (by decide +kernel)

private def box23072_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram17_right.bind (run row23072Orientation.signs 15 0xa187a87571a4a164a5b1a861746161b074baa1b561b5b75365b2b351b251))).map Grid.toRows)
private def box23072_4_gram19_run0 : Option (Grid 12) := box23072_4_gram19_run0Rows.map Grid.ofRows
private theorem box23072_4_gram19_run0_eq : (box23072_4_gram17_right.bind (run row23072Orientation.signs 15 0xa187a87571a4a164a5b1a861746161b074baa1b561b5b75365b2b351b251)) = box23072_4_gram19_run0 := by decide +kernel

private theorem box23072_4_gram19_run : box23072_4_gram17_right.bind (run row23072Orientation.signs 15 0xa187a87571a4a164a5b1a861746161b074baa1b561b5b75365b2b351b251) = box23072_4_gram19_run0 :=
  box23072_4_gram19_run0_eq

def box23072_4_gram19 : Tree 12 := .close 15 0xa187a87571a4a164a5b1a861746161b074baa1b561b5b75365b2b351b251
private theorem box23072_4_gram19_checked : box23072_4_gram19.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box23072_4_gram19_run (by decide +kernel)

def box23072_4_gram17 : Tree 12 := .split 11 0xa587a164a86161b56510a16461b0b46061b5b0516510 1 11 (135236266643701) box23072_4_gram18 box23072_4_gram19
private theorem box23072_4_gram17_checked : box23072_4_gram17.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box23072_4_gram17_run box23072_4_gram17_left_eq box23072_4_gram17_right_eq box23072_4_gram18_checked box23072_4_gram19_checked

def box23072_4_gram15 : Tree 12 := .split 6 0x54b161b0b460a16061b5b051 0 5 (162541575793228) box23072_4_gram16 box23072_4_gram17
private theorem box23072_4_gram15_checked : box23072_4_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box23072_4_gram15_run box23072_4_gram15_left_eq box23072_4_gram15_right_eq box23072_4_gram16_checked box23072_4_gram17_checked

private def box23072_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_4_gram14_right.bind (run row23072Orientation.signs 28 0x647174617641762164707460764074ba61b521b5b26571a4a164706465b261b26152b732b46074baa1b5b753b25365b2b451b351b251b051))).map Grid.toRows)
private def box23072_4_gram20_run0 : Option (Grid 12) := box23072_4_gram20_run0Rows.map Grid.ofRows
private theorem box23072_4_gram20_run0_eq : (box23072_4_gram14_right.bind (run row23072Orientation.signs 28 0x647174617641762164707460764074ba61b521b5b26571a4a164706465b261b26152b732b46074baa1b5b753b25365b2b451b351b251b051)) = box23072_4_gram20_run0 := by decide +kernel

private theorem box23072_4_gram20_run : box23072_4_gram14_right.bind (run row23072Orientation.signs 28 0x647174617641762164707460764074ba61b521b5b26571a4a164706465b261b26152b732b46074baa1b5b753b25365b2b451b351b251b051) = box23072_4_gram20_run0 :=
  box23072_4_gram20_run0_eq

def box23072_4_gram20 : Tree 12 := .close 28 0x647174617641762164707460764074ba61b521b5b26571a4a164706465b261b26152b732b46074baa1b5b753b25365b2b451b351b251b051
private theorem box23072_4_gram20_checked : box23072_4_gram20.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box23072_4_gram20_run (by decide +kernel)

def box23072_4_gram14 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (158702531986860) box23072_4_gram15 box23072_4_gram20
private theorem box23072_4_gram14_checked : box23072_4_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_4_gram14_run box23072_4_gram14_left_eq box23072_4_gram14_right_eq box23072_4_gram15_checked box23072_4_gram20_checked

def box23072_4_gram0 : Tree 12 := .split 14 0x746021303210718570647183215365727385a06476a2a06264903210 1 11 (111770001300543) box23072_4_gram1 box23072_4_gram14
private theorem box23072_4_gram0_checked : box23072_4_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_4_start = true :=
  Tree.checkToFrom_split_eq box23072_4_gram0_run box23072_4_gram0_left_eq box23072_4_gram0_right_eq box23072_4_gram1_checked box23072_4_gram14_checked

def box23072_4 : CoherenceTree 12 := .box box23072_4_gram0

theorem box23072_4_checked : box23072_4.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23072_4_gram0)
    box23072_4_start_eq box23072_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
