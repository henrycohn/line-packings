module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box23072_3_start : Option (Grid 12) := box23072_3_startRows.map Grid.ofRows
private theorem box23072_3_start_eq : (some (angleStart row23072Pattern row23072Cuts (204896190859312, 205265626766245))) = box23072_3_start := by decide +kernel

private def box23072_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_start.bind (run row23072Orientation.signs 13 0x21536572746021303210718571837385a064215376a2a0626490))).map Grid.toRows)
private def box23072_3_gram0_run0 : Option (Grid 12) := box23072_3_gram0_run0Rows.map Grid.ofRows
private theorem box23072_3_gram0_run0_eq : (box23072_3_start.bind (run row23072Orientation.signs 13 0x21536572746021303210718571837385a064215376a2a0626490)) = box23072_3_gram0_run0 := by decide +kernel

private theorem box23072_3_gram0_run : box23072_3_start.bind (run row23072Orientation.signs 13 0x21536572746021303210718571837385a064215376a2a0626490) = box23072_3_gram0_run0 :=
  box23072_3_gram0_run0_eq

private def box23072_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram0_run0 0 0 1 11 (111046945961443) false).map Grid.toRows)
private def box23072_3_gram0_left : Option (Grid 12) := box23072_3_gram0_leftRows.map Grid.ofRows
private theorem box23072_3_gram0_left_eq : splitChild? row23072Orientation.signs box23072_3_gram0_run0 0 0 1 11 (111046945961443) false = box23072_3_gram0_left := by decide +kernel

private def box23072_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram0_run0 0 0 1 11 (111046945961443) true).map Grid.toRows)
private def box23072_3_gram0_right : Option (Grid 12) := box23072_3_gram0_rightRows.map Grid.ofRows
private theorem box23072_3_gram0_right_eq : splitChild? row23072Orientation.signs box23072_3_gram0_run0 0 0 1 11 (111046945961443) true = box23072_3_gram0_right := by decide +kernel

private def box23072_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram0_left.bind (run row23072Orientation.signs 11 0x50212130321021532130321021532130321021533210))).map Grid.toRows)
private def box23072_3_gram1_run0 : Option (Grid 12) := box23072_3_gram1_run0Rows.map Grid.ofRows
private theorem box23072_3_gram1_run0_eq : (box23072_3_gram0_left.bind (run row23072Orientation.signs 11 0x50212130321021532130321021532130321021533210)) = box23072_3_gram1_run0 := by decide +kernel

private theorem box23072_3_gram1_run : box23072_3_gram0_left.bind (run row23072Orientation.signs 11 0x50212130321021532130321021532130321021533210) = box23072_3_gram1_run0 :=
  box23072_3_gram1_run0_eq

private def box23072_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram1_run0 0 0 1 11 (63937605559042) false).map Grid.toRows)
private def box23072_3_gram1_left : Option (Grid 12) := box23072_3_gram1_leftRows.map Grid.ofRows
private theorem box23072_3_gram1_left_eq : splitChild? row23072Orientation.signs box23072_3_gram1_run0 0 0 1 11 (63937605559042) false = box23072_3_gram1_left := by decide +kernel

private def box23072_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram1_run0 0 0 1 11 (63937605559042) true).map Grid.toRows)
private def box23072_3_gram1_right : Option (Grid 12) := box23072_3_gram1_rightRows.map Grid.ofRows
private theorem box23072_3_gram1_right_eq : splitChild? row23072Orientation.signs box23072_3_gram1_run0 0 0 1 11 (63937605559042) true = box23072_3_gram1_right := by decide +kernel

private theorem box23072_3_gram2_run : box23072_3_gram1_left.bind (run row23072Orientation.signs 0 0x0) = box23072_3_gram1_left :=
  run_from_zero row23072Orientation.signs 0 box23072_3_gram1_left

private def box23072_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram1_left 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box23072_3_gram2_left : Option (Grid 12) := box23072_3_gram2_leftRows.map Grid.ofRows
private theorem box23072_3_gram2_left_eq : splitChild? row23072Orientation.signs box23072_3_gram1_left 0 0 0 5 (162140989275806) false = box23072_3_gram2_left := by decide +kernel

private def box23072_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram1_left 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box23072_3_gram2_right : Option (Grid 12) := box23072_3_gram2_rightRows.map Grid.ofRows
private theorem box23072_3_gram2_right_eq : splitChild? row23072Orientation.signs box23072_3_gram1_left 0 0 0 5 (162140989275806) true = box23072_3_gram2_right := by decide +kernel

private def box23072_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram2_left.bind (run row23072Orientation.signs 13 0x21b661a4a1b8a8b76152b781b751b25171207153705321505310))).map Grid.toRows)
private def box23072_3_gram3_run0 : Option (Grid 12) := box23072_3_gram3_run0Rows.map Grid.ofRows
private theorem box23072_3_gram3_run0_eq : (box23072_3_gram2_left.bind (run row23072Orientation.signs 13 0x21b661a4a1b8a8b76152b781b751b25171207153705321505310)) = box23072_3_gram3_run0 := by decide +kernel

private theorem box23072_3_gram3_run : box23072_3_gram2_left.bind (run row23072Orientation.signs 13 0x21b661a4a1b8a8b76152b781b751b25171207153705321505310) = box23072_3_gram3_run0 :=
  box23072_3_gram3_run0_eq

def box23072_3_gram3 : Tree 12 := .close 13 0x21b661a4a1b8a8b76152b781b751b25171207153705321505310
private theorem box23072_3_gram3_checked : box23072_3_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_3_gram3_run (by decide +kernel)

private def box23072_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051))).map Grid.toRows)
private def box23072_3_gram4_run0 : Option (Grid 12) := box23072_3_gram4_run0Rows.map Grid.ofRows
private theorem box23072_3_gram4_run0_eq : (box23072_3_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051)) = box23072_3_gram4_run0 := by decide +kernel

private theorem box23072_3_gram4_run : box23072_3_gram2_right.bind (run row23072Orientation.signs 2 0xb460b051) = box23072_3_gram4_run0 :=
  box23072_3_gram4_run0_eq

private def box23072_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram4_run0 0 0 1 11 (40382935357842) false).map Grid.toRows)
private def box23072_3_gram4_left : Option (Grid 12) := box23072_3_gram4_leftRows.map Grid.ofRows
private theorem box23072_3_gram4_left_eq : splitChild? row23072Orientation.signs box23072_3_gram4_run0 0 0 1 11 (40382935357842) false = box23072_3_gram4_left := by decide +kernel

private def box23072_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram4_run0 0 0 1 11 (40382935357842) true).map Grid.toRows)
private def box23072_3_gram4_right : Option (Grid 12) := box23072_3_gram4_rightRows.map Grid.ofRows
private theorem box23072_3_gram4_right_eq : splitChild? row23072Orientation.signs box23072_3_gram4_run0 0 0 1 11 (40382935357842) true = box23072_3_gram4_right := by decide +kernel

private def box23072_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram4_left.bind (run row23072Orientation.signs 13 0xa06440b1b4a1b0a1a051a541a1b8a8b781b5a1b454b1b781b751))).map Grid.toRows)
private def box23072_3_gram5_run0 : Option (Grid 12) := box23072_3_gram5_run0Rows.map Grid.ofRows
private theorem box23072_3_gram5_run0_eq : (box23072_3_gram4_left.bind (run row23072Orientation.signs 13 0xa06440b1b4a1b0a1a051a541a1b8a8b781b5a1b454b1b781b751)) = box23072_3_gram5_run0 := by decide +kernel

private theorem box23072_3_gram5_run : box23072_3_gram4_left.bind (run row23072Orientation.signs 13 0xa06440b1b4a1b0a1a051a541a1b8a8b781b5a1b454b1b781b751) = box23072_3_gram5_run0 :=
  box23072_3_gram5_run0_eq

def box23072_3_gram5 : Tree 12 := .close 13 0xa06440b1b4a1b0a1a051a541a1b8a8b781b5a1b454b1b781b751
private theorem box23072_3_gram5_checked : box23072_3_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box23072_3_gram5_run (by decide +kernel)

private def box23072_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram4_right.bind (run row23072Orientation.signs 8 0xa1b8a8b1a861a16461b0a16061b5b051))).map Grid.toRows)
private def box23072_3_gram6_run0 : Option (Grid 12) := box23072_3_gram6_run0Rows.map Grid.ofRows
private theorem box23072_3_gram6_run0_eq : (box23072_3_gram4_right.bind (run row23072Orientation.signs 8 0xa1b8a8b1a861a16461b0a16061b5b051)) = box23072_3_gram6_run0 := by decide +kernel

private theorem box23072_3_gram6_run : box23072_3_gram4_right.bind (run row23072Orientation.signs 8 0xa1b8a8b1a861a16461b0a16061b5b051) = box23072_3_gram6_run0 :=
  box23072_3_gram6_run0_eq

def box23072_3_gram6 : Tree 12 := .close 8 0xa1b8a8b1a861a16461b0a16061b5b051
private theorem box23072_3_gram6_checked : box23072_3_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box23072_3_gram6_run (by decide +kernel)

def box23072_3_gram4 : Tree 12 := .split 2 0xb460b051 1 11 (40382935357842) box23072_3_gram5 box23072_3_gram6
private theorem box23072_3_gram4_checked : box23072_3_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box23072_3_gram4_run box23072_3_gram4_left_eq box23072_3_gram4_right_eq box23072_3_gram5_checked box23072_3_gram6_checked

def box23072_3_gram2 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box23072_3_gram3 box23072_3_gram4
private theorem box23072_3_gram2_checked : box23072_3_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_3_gram2_run box23072_3_gram2_left_eq box23072_3_gram2_right_eq box23072_3_gram3_checked box23072_3_gram4_checked

private def box23072_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5))).map Grid.toRows)
private def box23072_3_gram7_run0 : Option (Grid 12) := box23072_3_gram7_run0Rows.map Grid.ofRows
private theorem box23072_3_gram7_run0_eq : (box23072_3_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5)) = box23072_3_gram7_run0 := by decide +kernel

private theorem box23072_3_gram7_run : box23072_3_gram1_right.bind (run row23072Orientation.signs 2 0xa16061b5) = box23072_3_gram7_run0 :=
  box23072_3_gram7_run0_eq

private def box23072_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram7_run0 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box23072_3_gram7_left : Option (Grid 12) := box23072_3_gram7_leftRows.map Grid.ofRows
private theorem box23072_3_gram7_left_eq : splitChild? row23072Orientation.signs box23072_3_gram7_run0 0 0 0 5 (162140989275806) false = box23072_3_gram7_left := by decide +kernel

private def box23072_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram7_run0 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box23072_3_gram7_right : Option (Grid 12) := box23072_3_gram7_rightRows.map Grid.ofRows
private theorem box23072_3_gram7_right_eq : splitChild? row23072Orientation.signs box23072_3_gram7_run0 0 0 0 5 (162140989275806) true = box23072_3_gram7_right := by decide +kernel

private def box23072_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram7_left.bind (run row23072Orientation.signs 32 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a16482537153615275327132a8618621502165b061b0215021305310321061b57385a164825365727532b051502161b0215021305320321061b5738565727532b051502121505310))).map Grid.toRows)
private def box23072_3_gram8_run0 : Option (Grid 12) := box23072_3_gram8_run0Rows.map Grid.ofRows
private theorem box23072_3_gram8_run0_eq : (box23072_3_gram7_left.bind (run row23072Orientation.signs 32 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a16482537153615275327132a8618621502165b061b0215021305310321061b57385a164825365727532b051502161b0215021305320321061b5738565727532b051502121505310)) = box23072_3_gram8_run0 := by decide +kernel

private def box23072_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram8_run0.bind (run row23072Orientation.signs 19 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a164825371536152))).map Grid.toRows)
private def box23072_3_gram8_run32 : Option (Grid 12) := box23072_3_gram8_run32Rows.map Grid.ofRows
private theorem box23072_3_gram8_run32_eq : (box23072_3_gram8_run0.bind (run row23072Orientation.signs 19 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a164825371536152)) = box23072_3_gram8_run32 := by decide +kernel

private theorem box23072_3_gram8_run : box23072_3_gram7_left.bind (run row23072Orientation.signs 51 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a16482537153615275327132a8618621502165b061b0215021305310321061b57385a164825365727532b051502161b0215021305320321061b5738565727532b051502121505310) = box23072_3_gram8_run32 :=
  run_from_eq row23072Orientation.signs 32 19 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a16482537153615275327132a8618621502165b061b0215021305310321061b57385a164825365727532b051502161b0215021305320321061b5738565727532b051502121505310 box23072_3_gram8_run0_eq (box23072_3_gram8_run32_eq)

def box23072_3_gram8 : Tree 12 := .close 51 0xa732a281a871a2718231a321215021303210a1b881a7a387a287a1877385a16482537153615275327132a8618621502165b061b0215021305310321061b57385a164825365727532b051502161b0215021305320321061b5738565727532b051502121505310
private theorem box23072_3_gram8_checked : box23072_3_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box23072_3_gram8_run (by decide +kernel)

private def box23072_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram7_right.bind (run row23072Orientation.signs 4 0x825361b0b0515310))).map Grid.toRows)
private def box23072_3_gram9_run0 : Option (Grid 12) := box23072_3_gram9_run0Rows.map Grid.ofRows
private theorem box23072_3_gram9_run0_eq : (box23072_3_gram7_right.bind (run row23072Orientation.signs 4 0x825361b0b0515310)) = box23072_3_gram9_run0 := by decide +kernel

private theorem box23072_3_gram9_run : box23072_3_gram7_right.bind (run row23072Orientation.signs 4 0x825361b0b0515310) = box23072_3_gram9_run0 :=
  box23072_3_gram9_run0_eq

private def box23072_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram9_run0 0 0 1 11 (87492275760242) false).map Grid.toRows)
private def box23072_3_gram9_left : Option (Grid 12) := box23072_3_gram9_leftRows.map Grid.ofRows
private theorem box23072_3_gram9_left_eq : splitChild? row23072Orientation.signs box23072_3_gram9_run0 0 0 1 11 (87492275760242) false = box23072_3_gram9_left := by decide +kernel

private def box23072_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram9_run0 0 0 1 11 (87492275760242) true).map Grid.toRows)
private def box23072_3_gram9_right : Option (Grid 12) := box23072_3_gram9_rightRows.map Grid.ofRows
private theorem box23072_3_gram9_right_eq : splitChild? row23072Orientation.signs box23072_3_gram9_run0 0 0 1 11 (87492275760242) true = box23072_3_gram9_right := by decide +kernel

private def box23072_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram9_left.bind (run row23072Orientation.signs 29 0x81baa1b8a8b1a851a587a851a587a164a5b1a851a58761b5a1646572a5b1a86161b576a26572a28776a2a861a287a164a86161b061b5a164b051))).map Grid.toRows)
private def box23072_3_gram10_run0 : Option (Grid 12) := box23072_3_gram10_run0Rows.map Grid.ofRows
private theorem box23072_3_gram10_run0_eq : (box23072_3_gram9_left.bind (run row23072Orientation.signs 29 0x81baa1b8a8b1a851a587a851a587a164a5b1a851a58761b5a1646572a5b1a86161b576a26572a28776a2a861a287a164a86161b061b5a164b051)) = box23072_3_gram10_run0 := by decide +kernel

private theorem box23072_3_gram10_run : box23072_3_gram9_left.bind (run row23072Orientation.signs 29 0x81baa1b8a8b1a851a587a851a587a164a5b1a851a58761b5a1646572a5b1a86161b576a26572a28776a2a861a287a164a86161b061b5a164b051) = box23072_3_gram10_run0 :=
  box23072_3_gram10_run0_eq

def box23072_3_gram10 : Tree 12 := .close 29 0x81baa1b8a8b1a851a587a851a587a164a5b1a851a58761b5a1646572a5b1a86161b576a26572a28776a2a861a287a164a86161b061b5a164b051
private theorem box23072_3_gram10_checked : box23072_3_gram10.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box23072_3_gram10_run (by decide +kernel)

private def box23072_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram9_right.bind (run row23072Orientation.signs 18 0xa5b885a7a587a8b1a5b1a851a587a185a5b1a851a587a164a5b1a86161b061b5a164b051))).map Grid.toRows)
private def box23072_3_gram11_run0 : Option (Grid 12) := box23072_3_gram11_run0Rows.map Grid.ofRows
private theorem box23072_3_gram11_run0_eq : (box23072_3_gram9_right.bind (run row23072Orientation.signs 18 0xa5b885a7a587a8b1a5b1a851a587a185a5b1a851a587a164a5b1a86161b061b5a164b051)) = box23072_3_gram11_run0 := by decide +kernel

private theorem box23072_3_gram11_run : box23072_3_gram9_right.bind (run row23072Orientation.signs 18 0xa5b885a7a587a8b1a5b1a851a587a185a5b1a851a587a164a5b1a86161b061b5a164b051) = box23072_3_gram11_run0 :=
  box23072_3_gram11_run0_eq

def box23072_3_gram11 : Tree 12 := .close 18 0xa5b885a7a587a8b1a5b1a851a587a185a5b1a851a587a164a5b1a86161b061b5a164b051
private theorem box23072_3_gram11_checked : box23072_3_gram11.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box23072_3_gram11_run (by decide +kernel)

def box23072_3_gram9 : Tree 12 := .split 4 0x825361b0b0515310 1 11 (87492275760242) box23072_3_gram10 box23072_3_gram11
private theorem box23072_3_gram9_checked : box23072_3_gram9.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box23072_3_gram9_run box23072_3_gram9_left_eq box23072_3_gram9_right_eq box23072_3_gram10_checked box23072_3_gram11_checked

def box23072_3_gram7 : Tree 12 := .split 2 0xa16061b5 0 5 (162140989275806) box23072_3_gram8 box23072_3_gram9
private theorem box23072_3_gram7_checked : box23072_3_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box23072_3_gram7_run box23072_3_gram7_left_eq box23072_3_gram7_right_eq box23072_3_gram8_checked box23072_3_gram9_checked

def box23072_3_gram1 : Tree 12 := .split 11 0x50212130321021532130321021532130321021533210 1 11 (63937605559042) box23072_3_gram2 box23072_3_gram7
private theorem box23072_3_gram1_checked : box23072_3_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_3_gram1_run box23072_3_gram1_left_eq box23072_3_gram1_right_eq box23072_3_gram2_checked box23072_3_gram7_checked

private def box23072_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_3_gram12_run0 : Option (Grid 12) := box23072_3_gram12_run0Rows.map Grid.ofRows
private theorem box23072_3_gram12_run0_eq : (box23072_3_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23072_3_gram12_run0 := by decide +kernel

private theorem box23072_3_gram12_run : box23072_3_gram0_right.bind (run row23072Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23072_3_gram12_run0 :=
  box23072_3_gram12_run0_eq

private def box23072_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram12_run0 0 0 1 11 (158156286363844) false).map Grid.toRows)
private def box23072_3_gram12_left : Option (Grid 12) := box23072_3_gram12_leftRows.map Grid.ofRows
private theorem box23072_3_gram12_left_eq : splitChild? row23072Orientation.signs box23072_3_gram12_run0 0 0 1 11 (158156286363844) false = box23072_3_gram12_left := by decide +kernel

private def box23072_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram12_run0 0 0 1 11 (158156286363844) true).map Grid.toRows)
private def box23072_3_gram12_right : Option (Grid 12) := box23072_3_gram12_rightRows.map Grid.ofRows
private theorem box23072_3_gram12_right_eq : splitChild? row23072Orientation.signs box23072_3_gram12_run0 0 0 1 11 (158156286363844) true = box23072_3_gram12_right := by decide +kernel

private def box23072_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram12_left.bind (run row23072Orientation.signs 5 0x54b161b0b46061b5b051))).map Grid.toRows)
private def box23072_3_gram13_run0 : Option (Grid 12) := box23072_3_gram13_run0Rows.map Grid.ofRows
private theorem box23072_3_gram13_run0_eq : (box23072_3_gram12_left.bind (run row23072Orientation.signs 5 0x54b161b0b46061b5b051)) = box23072_3_gram13_run0 := by decide +kernel

private theorem box23072_3_gram13_run : box23072_3_gram12_left.bind (run row23072Orientation.signs 5 0x54b161b0b46061b5b051) = box23072_3_gram13_run0 :=
  box23072_3_gram13_run0_eq

private def box23072_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram13_run0 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box23072_3_gram13_left : Option (Grid 12) := box23072_3_gram13_leftRows.map Grid.ofRows
private theorem box23072_3_gram13_left_eq : splitChild? row23072Orientation.signs box23072_3_gram13_run0 0 0 0 5 (162140989275806) false = box23072_3_gram13_left := by decide +kernel

private def box23072_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_3_gram13_run0 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box23072_3_gram13_right : Option (Grid 12) := box23072_3_gram13_rightRows.map Grid.ofRows
private theorem box23072_3_gram13_right_eq : splitChild? row23072Orientation.signs box23072_3_gram13_run0 0 0 0 5 (162140989275806) true = box23072_3_gram13_right := by decide +kernel

private def box23072_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram13_left.bind (run row23072Orientation.signs 32 0x74a0746074baa087a064805370536052b7327532a8614061b451b351b251502161b064905460215021305320321061b57385a16465b2615260527532b251b05180515021215065405310))).map Grid.toRows)
private def box23072_3_gram14_run0 : Option (Grid 12) := box23072_3_gram14_run0Rows.map Grid.ofRows
private theorem box23072_3_gram14_run0_eq : (box23072_3_gram13_left.bind (run row23072Orientation.signs 32 0x74a0746074baa087a064805370536052b7327532a8614061b451b351b251502161b064905460215021305320321061b57385a16465b2615260527532b251b05180515021215065405310)) = box23072_3_gram14_run0 := by decide +kernel

private def box23072_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram14_run0.bind (run row23072Orientation.signs 5 0x74a0746074baa087a064))).map Grid.toRows)
private def box23072_3_gram14_run32 : Option (Grid 12) := box23072_3_gram14_run32Rows.map Grid.ofRows
private theorem box23072_3_gram14_run32_eq : (box23072_3_gram14_run0.bind (run row23072Orientation.signs 5 0x74a0746074baa087a064)) = box23072_3_gram14_run32 := by decide +kernel

private theorem box23072_3_gram14_run : box23072_3_gram13_left.bind (run row23072Orientation.signs 37 0x74a0746074baa087a064805370536052b7327532a8614061b451b351b251502161b064905460215021305320321061b57385a16465b2615260527532b251b05180515021215065405310) = box23072_3_gram14_run32 :=
  run_from_eq row23072Orientation.signs 32 5 0x74a0746074baa087a064805370536052b7327532a8614061b451b351b251502161b064905460215021305320321061b57385a16465b2615260527532b251b05180515021215065405310 box23072_3_gram14_run0_eq (box23072_3_gram14_run32_eq)

def box23072_3_gram14 : Tree 12 := .close 37 0x74a0746074baa087a064805370536052b7327532a8614061b451b351b251502161b064905460215021305320321061b57385a16465b2615260527532b251b05180515021215065405310
private theorem box23072_3_gram14_checked : box23072_3_gram14.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box23072_3_gram14_run (by decide +kernel)

private def box23072_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram13_right.bind (run row23072Orientation.signs 32 0xba51a54154baa587a1b5b1a5a871a851a58771a4a5b1a8517460a587a1b5a5b1a851a587a1b5a164a861a58761b57064a5b1a8616510a16461b0b46061b5b0516510))).map Grid.toRows)
private def box23072_3_gram15_run0 : Option (Grid 12) := box23072_3_gram15_run0Rows.map Grid.ofRows
private theorem box23072_3_gram15_run0_eq : (box23072_3_gram13_right.bind (run row23072Orientation.signs 32 0xba51a54154baa587a1b5b1a5a871a851a58771a4a5b1a8517460a587a1b5a5b1a851a587a1b5a164a861a58761b57064a5b1a8616510a16461b0b46061b5b0516510)) = box23072_3_gram15_run0 := by decide +kernel

private def box23072_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram15_run0.bind (run row23072Orientation.signs 1 0xba51))).map Grid.toRows)
private def box23072_3_gram15_run32 : Option (Grid 12) := box23072_3_gram15_run32Rows.map Grid.ofRows
private theorem box23072_3_gram15_run32_eq : (box23072_3_gram15_run0.bind (run row23072Orientation.signs 1 0xba51)) = box23072_3_gram15_run32 := by decide +kernel

private theorem box23072_3_gram15_run : box23072_3_gram13_right.bind (run row23072Orientation.signs 33 0xba51a54154baa587a1b5b1a5a871a851a58771a4a5b1a8517460a587a1b5a5b1a851a587a1b5a164a861a58761b57064a5b1a8616510a16461b0b46061b5b0516510) = box23072_3_gram15_run32 :=
  run_from_eq row23072Orientation.signs 32 1 0xba51a54154baa587a1b5b1a5a871a851a58771a4a5b1a8517460a587a1b5a5b1a851a587a1b5a164a861a58761b57064a5b1a8616510a16461b0b46061b5b0516510 box23072_3_gram15_run0_eq (box23072_3_gram15_run32_eq)

def box23072_3_gram15 : Tree 12 := .close 33 0xba51a54154baa587a1b5b1a5a871a851a58771a4a5b1a8517460a587a1b5a5b1a851a587a1b5a164a861a58761b57064a5b1a8616510a16461b0b46061b5b0516510
private theorem box23072_3_gram15_checked : box23072_3_gram15.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box23072_3_gram15_run (by decide +kernel)

def box23072_3_gram13 : Tree 12 := .split 5 0x54b161b0b46061b5b051 0 5 (162140989275806) box23072_3_gram14 box23072_3_gram15
private theorem box23072_3_gram13_checked : box23072_3_gram13.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box23072_3_gram13_run box23072_3_gram13_left_eq box23072_3_gram13_right_eq box23072_3_gram14_checked box23072_3_gram15_checked

private def box23072_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_3_gram12_right.bind (run row23072Orientation.signs 22 0x7621764074ba61b521b5b26571a4a164706465b261b26152b46074baa1b5b753b25365b2b451b351b251b051))).map Grid.toRows)
private def box23072_3_gram16_run0 : Option (Grid 12) := box23072_3_gram16_run0Rows.map Grid.ofRows
private theorem box23072_3_gram16_run0_eq : (box23072_3_gram12_right.bind (run row23072Orientation.signs 22 0x7621764074ba61b521b5b26571a4a164706465b261b26152b46074baa1b5b753b25365b2b451b351b251b051)) = box23072_3_gram16_run0 := by decide +kernel

private theorem box23072_3_gram16_run : box23072_3_gram12_right.bind (run row23072Orientation.signs 22 0x7621764074ba61b521b5b26571a4a164706465b261b26152b46074baa1b5b753b25365b2b451b351b251b051) = box23072_3_gram16_run0 :=
  box23072_3_gram16_run0_eq

def box23072_3_gram16 : Tree 12 := .close 22 0x7621764074ba61b521b5b26571a4a164706465b261b26152b46074baa1b5b753b25365b2b451b351b251b051
private theorem box23072_3_gram16_checked : box23072_3_gram16.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box23072_3_gram16_run (by decide +kernel)

def box23072_3_gram12 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215321303210 1 11 (158156286363844) box23072_3_gram13 box23072_3_gram16
private theorem box23072_3_gram12_checked : box23072_3_gram12.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_3_gram12_run box23072_3_gram12_left_eq box23072_3_gram12_right_eq box23072_3_gram13_checked box23072_3_gram16_checked

def box23072_3_gram0 : Tree 12 := .split 13 0x21536572746021303210718571837385a064215376a2a0626490 1 11 (111046945961443) box23072_3_gram1 box23072_3_gram12
private theorem box23072_3_gram0_checked : box23072_3_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_3_start = true :=
  Tree.checkToFrom_split_eq box23072_3_gram0_run box23072_3_gram0_left_eq box23072_3_gram0_right_eq box23072_3_gram1_checked box23072_3_gram12_checked

def box23072_3 : CoherenceTree 12 := .box box23072_3_gram0

theorem box23072_3_checked : box23072_3.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23072_3_gram0)
    box23072_3_start_eq box23072_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
