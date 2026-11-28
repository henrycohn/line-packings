module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16955Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16955 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16955_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16955Pattern row16955Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box16955_4_start : Option (Grid 12) := box16955_4_startRows.map Grid.ofRows
private theorem box16955_4_start_eq : (some (angleStart row16955Pattern row16955Cuts (205635062673177, 206004498580110))) = box16955_4_start := by decide +kernel

private def box16955_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_start.bind (run row16955Orientation.signs 2 0x4021a8b6))).map Grid.toRows)
private def box16955_4_gram0_run0 : Option (Grid 12) := box16955_4_gram0_run0Rows.map Grid.ofRows
private theorem box16955_4_gram0_run0_eq : (box16955_4_start.bind (run row16955Orientation.signs 2 0x4021a8b6)) = box16955_4_gram0_run0 := by decide +kernel

private theorem box16955_4_gram0_run : box16955_4_start.bind (run row16955Orientation.signs 2 0x4021a8b6) = box16955_4_gram0_run0 :=
  box16955_4_gram0_run0_eq

private def box16955_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram0_run0 0 0 0 4 (67779508845100) false).map Grid.toRows)
private def box16955_4_gram0_left : Option (Grid 12) := box16955_4_gram0_leftRows.map Grid.ofRows
private theorem box16955_4_gram0_left_eq : splitChild? row16955Orientation.signs box16955_4_gram0_run0 0 0 0 4 (67779508845100) false = box16955_4_gram0_left := by decide +kernel

private def box16955_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram0_run0 0 0 0 4 (67779508845100) true).map Grid.toRows)
private def box16955_4_gram0_right : Option (Grid 12) := box16955_4_gram0_rightRows.map Grid.ofRows
private theorem box16955_4_gram0_right_eq : splitChild? row16955Orientation.signs box16955_4_gram0_run0 0 0 0 4 (67779508845100) true = box16955_4_gram0_right := by decide +kernel

private def box16955_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064))).map Grid.toRows)
private def box16955_4_gram1_run0 : Option (Grid 12) := box16955_4_gram1_run0Rows.map Grid.ofRows
private theorem box16955_4_gram1_run0_eq : (box16955_4_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064)) = box16955_4_gram1_run0 := by decide +kernel

private theorem box16955_4_gram1_run : box16955_4_gram0_left.bind (run row16955Orientation.signs 2 0xa1867064) = box16955_4_gram1_run0 :=
  box16955_4_gram1_run0_eq

private def box16955_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram1_run0 0 0 0 4 (43381531541393) false).map Grid.toRows)
private def box16955_4_gram1_left : Option (Grid 12) := box16955_4_gram1_leftRows.map Grid.ofRows
private theorem box16955_4_gram1_left_eq : splitChild? row16955Orientation.signs box16955_4_gram1_run0 0 0 0 4 (43381531541393) false = box16955_4_gram1_left := by decide +kernel

private def box16955_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram1_run0 0 0 0 4 (43381531541393) true).map Grid.toRows)
private def box16955_4_gram1_right : Option (Grid 12) := box16955_4_gram1_rightRows.map Grid.ofRows
private theorem box16955_4_gram1_right_eq : splitChild? row16955Orientation.signs box16955_4_gram1_run0 0 0 0 4 (43381531541393) true = box16955_4_gram1_right := by decide +kernel

private def box16955_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram1_left.bind (run row16955Orientation.signs 5 0xb0a6a08660727042a041))).map Grid.toRows)
private def box16955_4_gram2_run0 : Option (Grid 12) := box16955_4_gram2_run0Rows.map Grid.ofRows
private theorem box16955_4_gram2_run0_eq : (box16955_4_gram1_left.bind (run row16955Orientation.signs 5 0xb0a6a08660727042a041)) = box16955_4_gram2_run0 := by decide +kernel

private theorem box16955_4_gram2_run : box16955_4_gram1_left.bind (run row16955Orientation.signs 5 0xb0a6a08660727042a041) = box16955_4_gram2_run0 :=
  box16955_4_gram2_run0_eq

private def box16955_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram2_run0 0 0 0 4 (31182542889539) false).map Grid.toRows)
private def box16955_4_gram2_left : Option (Grid 12) := box16955_4_gram2_leftRows.map Grid.ofRows
private theorem box16955_4_gram2_left_eq : splitChild? row16955Orientation.signs box16955_4_gram2_run0 0 0 0 4 (31182542889539) false = box16955_4_gram2_left := by decide +kernel

private def box16955_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram2_run0 0 0 0 4 (31182542889539) true).map Grid.toRows)
private def box16955_4_gram2_right : Option (Grid 12) := box16955_4_gram2_rightRows.map Grid.ofRows
private theorem box16955_4_gram2_right_eq : splitChild? row16955Orientation.signs box16955_4_gram2_run0 0 0 0 4 (31182542889539) true = box16955_4_gram2_right := by decide +kernel

private def box16955_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram2_left.bind (run row16955Orientation.signs 20 0x54a2a2405420a0b6b0a6b08650a4a25380727042504254328271a341a041a3403240a14021404310))).map Grid.toRows)
private def box16955_4_gram3_run0 : Option (Grid 12) := box16955_4_gram3_run0Rows.map Grid.ofRows
private theorem box16955_4_gram3_run0_eq : (box16955_4_gram2_left.bind (run row16955Orientation.signs 20 0x54a2a2405420a0b6b0a6b08650a4a25380727042504254328271a341a041a3403240a14021404310)) = box16955_4_gram3_run0 := by decide +kernel

private theorem box16955_4_gram3_run : box16955_4_gram2_left.bind (run row16955Orientation.signs 20 0x54a2a2405420a0b6b0a6b08650a4a25380727042504254328271a341a041a3403240a14021404310) = box16955_4_gram3_run0 :=
  box16955_4_gram3_run0_eq

def box16955_4_gram3 : Tree 12 := .close 20 0x54a2a2405420a0b6b0a6b08650a4a25380727042504254328271a341a041a3403240a14021404310
private theorem box16955_4_gram3_checked : box16955_4_gram3.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box16955_4_gram3_run (by decide +kernel)

private def box16955_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram2_right.bind (run row16955Orientation.signs 5 0x42a55432a24032404310))).map Grid.toRows)
private def box16955_4_gram4_run0 : Option (Grid 12) := box16955_4_gram4_run0Rows.map Grid.ofRows
private theorem box16955_4_gram4_run0_eq : (box16955_4_gram2_right.bind (run row16955Orientation.signs 5 0x42a55432a24032404310)) = box16955_4_gram4_run0 := by decide +kernel

private theorem box16955_4_gram4_run : box16955_4_gram2_right.bind (run row16955Orientation.signs 5 0x42a55432a24032404310) = box16955_4_gram4_run0 :=
  box16955_4_gram4_run0_eq

def box16955_4_gram4 : Tree 12 := .close 5 0x42a55432a24032404310
private theorem box16955_4_gram4_checked : box16955_4_gram4.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box16955_4_gram4_run (by decide +kernel)

def box16955_4_gram2 : Tree 12 := .split 5 0xb0a6a08660727042a041 0 4 (31182542889539) box16955_4_gram3 box16955_4_gram4
private theorem box16955_4_gram2_checked : box16955_4_gram2.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box16955_4_gram2_run box16955_4_gram2_left_eq box16955_4_gram2_right_eq box16955_4_gram3_checked box16955_4_gram4_checked

private def box16955_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram1_right.bind (run row16955Orientation.signs 7 0x42a5a28654328271324021404310))).map Grid.toRows)
private def box16955_4_gram5_run0 : Option (Grid 12) := box16955_4_gram5_run0Rows.map Grid.ofRows
private theorem box16955_4_gram5_run0_eq : (box16955_4_gram1_right.bind (run row16955Orientation.signs 7 0x42a5a28654328271324021404310)) = box16955_4_gram5_run0 := by decide +kernel

private theorem box16955_4_gram5_run : box16955_4_gram1_right.bind (run row16955Orientation.signs 7 0x42a5a28654328271324021404310) = box16955_4_gram5_run0 :=
  box16955_4_gram5_run0_eq

def box16955_4_gram5 : Tree 12 := .close 7 0x42a5a28654328271324021404310
private theorem box16955_4_gram5_checked : box16955_4_gram5.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box16955_4_gram5_run (by decide +kernel)

def box16955_4_gram1 : Tree 12 := .split 2 0xa1867064 0 4 (43381531541393) box16955_4_gram2 box16955_4_gram5
private theorem box16955_4_gram1_checked : box16955_4_gram1.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box16955_4_gram1_run box16955_4_gram1_left_eq box16955_4_gram1_right_eq box16955_4_gram2_checked box16955_4_gram5_checked

private def box16955_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram0_right.bind (run row16955Orientation.signs 16 0x40212140b0a6607271427042a04140212140b096a18670646142604240212140))).map Grid.toRows)
private def box16955_4_gram6_run0 : Option (Grid 12) := box16955_4_gram6_run0Rows.map Grid.ofRows
private theorem box16955_4_gram6_run0_eq : (box16955_4_gram0_right.bind (run row16955Orientation.signs 16 0x40212140b0a6607271427042a04140212140b096a18670646142604240212140)) = box16955_4_gram6_run0 := by decide +kernel

private theorem box16955_4_gram6_run : box16955_4_gram0_right.bind (run row16955Orientation.signs 16 0x40212140b0a6607271427042a04140212140b096a18670646142604240212140) = box16955_4_gram6_run0 :=
  box16955_4_gram6_run0_eq

private def box16955_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram6_run0 0 0 0 4 (86422953186425) false).map Grid.toRows)
private def box16955_4_gram6_left : Option (Grid 12) := box16955_4_gram6_leftRows.map Grid.ofRows
private theorem box16955_4_gram6_left_eq : splitChild? row16955Orientation.signs box16955_4_gram6_run0 0 0 0 4 (86422953186425) false = box16955_4_gram6_left := by decide +kernel

private def box16955_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16955Orientation.signs box16955_4_gram6_run0 0 0 0 4 (86422953186425) true).map Grid.toRows)
private def box16955_4_gram6_right : Option (Grid 12) := box16955_4_gram6_rightRows.map Grid.ofRows
private theorem box16955_4_gram6_right_eq : splitChild? row16955Orientation.signs box16955_4_gram6_run0 0 0 0 4 (86422953186425) true = box16955_4_gram6_right := by decide +kernel

private def box16955_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram6_left.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310))).map Grid.toRows)
private def box16955_4_gram7_run0 : Option (Grid 12) := box16955_4_gram7_run0Rows.map Grid.ofRows
private theorem box16955_4_gram7_run0_eq : (box16955_4_gram6_left.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310)) = box16955_4_gram7_run0 := by decide +kernel

private theorem box16955_4_gram7_run : box16955_4_gram6_left.bind (run row16955Orientation.signs 6 0x42a55432a241324021404310) = box16955_4_gram7_run0 :=
  box16955_4_gram7_run0_eq

def box16955_4_gram7 : Tree 12 := .close 6 0x42a55432a241324021404310
private theorem box16955_4_gram7_checked : box16955_4_gram7.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box16955_4_gram7_run (by decide +kernel)

private def box16955_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16955_4_gram6_right.bind (run row16955Orientation.signs 17 0x32b882b6b396b386b2a5a2545493b283b5638271a2419460b3606340324021404310))).map Grid.toRows)
private def box16955_4_gram8_run0 : Option (Grid 12) := box16955_4_gram8_run0Rows.map Grid.ofRows
private theorem box16955_4_gram8_run0_eq : (box16955_4_gram6_right.bind (run row16955Orientation.signs 17 0x32b882b6b396b386b2a5a2545493b283b5638271a2419460b3606340324021404310)) = box16955_4_gram8_run0 := by decide +kernel

private theorem box16955_4_gram8_run : box16955_4_gram6_right.bind (run row16955Orientation.signs 17 0x32b882b6b396b386b2a5a2545493b283b5638271a2419460b3606340324021404310) = box16955_4_gram8_run0 :=
  box16955_4_gram8_run0_eq

def box16955_4_gram8 : Tree 12 := .close 17 0x32b882b6b396b386b2a5a2545493b283b5638271a2419460b3606340324021404310
private theorem box16955_4_gram8_checked : box16955_4_gram8.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box16955_4_gram8_run (by decide +kernel)

def box16955_4_gram6 : Tree 12 := .split 16 0x40212140b0a6607271427042a04140212140b096a18670646142604240212140 0 4 (86422953186425) box16955_4_gram7 box16955_4_gram8
private theorem box16955_4_gram6_checked : box16955_4_gram6.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box16955_4_gram6_run box16955_4_gram6_left_eq box16955_4_gram6_right_eq box16955_4_gram7_checked box16955_4_gram8_checked

def box16955_4_gram0 : Tree 12 := .split 2 0x4021a8b6 0 4 (67779508845100) box16955_4_gram1 box16955_4_gram6
private theorem box16955_4_gram0_checked : box16955_4_gram0.checkToFrom row16955Orientation.signs (fun _ => false) box16955_4_start = true :=
  Tree.checkToFrom_split_eq box16955_4_gram0_run box16955_4_gram0_left_eq box16955_4_gram0_right_eq box16955_4_gram1_checked box16955_4_gram6_checked

def box16955_4 : CoherenceTree 12 := .box box16955_4_gram0

theorem box16955_4_checked : box16955_4.withAngles row16955Pattern row16955Orientation.signs row16955Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16955Pattern) (s := row16955Orientation.signs) (cuts := row16955Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box16955_4_gram0)
    box16955_4_start_eq box16955_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
