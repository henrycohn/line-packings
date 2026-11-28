module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_13_gram56_run0 : Option (Grid 12) := box27031_13_gram56_run0Rows.map Grid.ofRows
private theorem box27031_13_gram56_run0_eq : (box27031_13_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_13_gram56_run0 := by decide +kernel

private theorem box27031_13_gram56_run : box27031_13_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_13_gram56_run0 :=
  box27031_13_gram56_run0_eq

private def box27031_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram56_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box27031_13_gram56_left : Option (Grid 12) := box27031_13_gram56_leftRows.map Grid.ofRows
private theorem box27031_13_gram56_left_eq : splitChild? row27031Orientation.signs box27031_13_gram56_run0 0 0 4 7 (-118321138968951) false = box27031_13_gram56_left := by decide +kernel

private def box27031_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram56_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box27031_13_gram56_right : Option (Grid 12) := box27031_13_gram56_rightRows.map Grid.ofRows
private theorem box27031_13_gram56_right_eq : splitChild? row27031Orientation.signs box27031_13_gram56_run0 0 0 4 7 (-118321138968951) true = box27031_13_gram56_right := by decide +kernel

private def box27031_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram56_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_13_gram57_run0 : Option (Grid 12) := box27031_13_gram57_run0Rows.map Grid.ofRows
private theorem box27031_13_gram57_run0_eq : (box27031_13_gram56_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_13_gram57_run0 := by decide +kernel

private theorem box27031_13_gram57_run : box27031_13_gram56_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_13_gram57_run0 :=
  box27031_13_gram57_run0_eq

private def box27031_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram57_run0 0 0 0 10 (-162390233900834) false).map Grid.toRows)
private def box27031_13_gram57_left : Option (Grid 12) := box27031_13_gram57_leftRows.map Grid.ofRows
private theorem box27031_13_gram57_left_eq : splitChild? row27031Orientation.signs box27031_13_gram57_run0 0 0 0 10 (-162390233900834) false = box27031_13_gram57_left := by decide +kernel

private def box27031_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram57_run0 0 0 0 10 (-162390233900834) true).map Grid.toRows)
private def box27031_13_gram57_right : Option (Grid 12) := box27031_13_gram57_rightRows.map Grid.ofRows
private theorem box27031_13_gram57_right_eq : splitChild? row27031Orientation.signs box27031_13_gram57_run0 0 0 0 10 (-162390233900834) true = box27031_13_gram57_right := by decide +kernel

private def box27031_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram57_left.bind (run row27031Orientation.signs 27 0x5320521032a7a253a37250a1a341a230a1303210a372a341a1302130321073a0a350a2502150a23050a1a341534154a0a130a320a410))).map Grid.toRows)
private def box27031_13_gram58_run0 : Option (Grid 12) := box27031_13_gram58_run0Rows.map Grid.ofRows
private theorem box27031_13_gram58_run0_eq : (box27031_13_gram57_left.bind (run row27031Orientation.signs 27 0x5320521032a7a253a37250a1a341a230a1303210a372a341a1302130321073a0a350a2502150a23050a1a341534154a0a130a320a410)) = box27031_13_gram58_run0 := by decide +kernel

private theorem box27031_13_gram58_run : box27031_13_gram57_left.bind (run row27031Orientation.signs 27 0x5320521032a7a253a37250a1a341a230a1303210a372a341a1302130321073a0a350a2502150a23050a1a341534154a0a130a320a410) = box27031_13_gram58_run0 :=
  box27031_13_gram58_run0_eq

def box27031_13_gram58 : Tree 12 := .close 27 0x5320521032a7a253a37250a1a341a230a1303210a372a341a1302130321073a0a350a2502150a23050a1a341534154a0a130a320a410
private theorem box27031_13_gram58_checked : box27031_13_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram58_run (by decide +kernel)

private theorem box27031_13_gram59_run : box27031_13_gram57_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram57_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram57_right

private def box27031_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram57_right 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram59_left : Option (Grid 12) := box27031_13_gram59_leftRows.map Grid.ofRows
private theorem box27031_13_gram59_left_eq : splitChild? row27031Orientation.signs box27031_13_gram57_right 0 0 0 7 (163640562402261) false = box27031_13_gram59_left := by decide +kernel

private def box27031_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram57_right 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram59_right : Option (Grid 12) := box27031_13_gram59_rightRows.map Grid.ofRows
private theorem box27031_13_gram59_right_eq : splitChild? row27031Orientation.signs box27031_13_gram57_right 0 0 0 7 (163640562402261) true = box27031_13_gram59_right := by decide +kernel

private theorem box27031_13_gram60_run : box27031_13_gram59_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram59_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram59_left

private def box27031_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram59_left 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram60_left : Option (Grid 12) := box27031_13_gram60_leftRows.map Grid.ofRows
private theorem box27031_13_gram60_left_eq : splitChild? row27031Orientation.signs box27031_13_gram59_left 0 0 4 7 (-163640562402262) false = box27031_13_gram60_left := by decide +kernel

private def box27031_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram59_left 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram60_right : Option (Grid 12) := box27031_13_gram60_rightRows.map Grid.ofRows
private theorem box27031_13_gram60_right_eq : splitChild? row27031Orientation.signs box27031_13_gram59_left 0 0 4 7 (-163640562402262) true = box27031_13_gram60_right := by decide +kernel

private def box27031_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_13_gram61_run0 : Option (Grid 12) := box27031_13_gram61_run0Rows.map Grid.ofRows
private theorem box27031_13_gram61_run0_eq : (box27031_13_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_13_gram61_run0 := by decide +kernel

private theorem box27031_13_gram61_run : box27031_13_gram60_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_13_gram61_run0 :=
  box27031_13_gram61_run0_eq

private def box27031_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram61_run0 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram61_left : Option (Grid 12) := box27031_13_gram61_leftRows.map Grid.ofRows
private theorem box27031_13_gram61_left_eq : splitChild? row27031Orientation.signs box27031_13_gram61_run0 0 0 0 10 (-139105357933464) false = box27031_13_gram61_left := by decide +kernel

private def box27031_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram61_run0 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram61_right : Option (Grid 12) := box27031_13_gram61_rightRows.map Grid.ofRows
private theorem box27031_13_gram61_right_eq : splitChild? row27031Orientation.signs box27031_13_gram61_run0 0 0 0 10 (-139105357933464) true = box27031_13_gram61_right := by decide +kernel

private def box27031_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram61_left.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_13_gram62_run0 : Option (Grid 12) := box27031_13_gram62_run0Rows.map Grid.ofRows
private theorem box27031_13_gram62_run0_eq : (box27031_13_gram61_left.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_13_gram62_run0 := by decide +kernel

private theorem box27031_13_gram62_run : box27031_13_gram61_left.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_13_gram62_run0 :=
  box27031_13_gram62_run0_eq

private def box27031_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram62_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram62_left : Option (Grid 12) := box27031_13_gram62_leftRows.map Grid.ofRows
private theorem box27031_13_gram62_left_eq : splitChild? row27031Orientation.signs box27031_13_gram62_run0 0 0 0 7 (140980850685605) false = box27031_13_gram62_left := by decide +kernel

private def box27031_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram62_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram62_right : Option (Grid 12) := box27031_13_gram62_rightRows.map Grid.ofRows
private theorem box27031_13_gram62_right_eq : splitChild? row27031Orientation.signs box27031_13_gram62_run0 0 0 0 7 (140980850685605) true = box27031_13_gram62_right := by decide +kernel

private def box27031_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram62_left.bind (run row27031Orientation.signs 29 0x9341934091409043937292a190313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_13_gram63_run0 : Option (Grid 12) := box27031_13_gram63_run0Rows.map Grid.ofRows
private theorem box27031_13_gram63_run0_eq : (box27031_13_gram62_left.bind (run row27031Orientation.signs 29 0x9341934091409043937292a190313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140)) = box27031_13_gram63_run0 := by decide +kernel

private theorem box27031_13_gram63_run : box27031_13_gram62_left.bind (run row27031Orientation.signs 29 0x9341934091409043937292a190313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140) = box27031_13_gram63_run0 :=
  box27031_13_gram63_run0_eq

def box27031_13_gram63 : Tree 12 := .close 29 0x9341934091409043937292a190313240429791439372907292a1a9719341423173a02130429791a4a97132a021a0a430a130a3209174a2707140
private theorem box27031_13_gram63_checked : box27031_13_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram62_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram63_run (by decide +kernel)

private def box27031_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram62_right.bind (run row27031Orientation.signs 21 0x3120214042104297219791a492a1a9714231a430a13071302130a32042979174a2703270734071407320))).map Grid.toRows)
private def box27031_13_gram64_run0 : Option (Grid 12) := box27031_13_gram64_run0Rows.map Grid.ofRows
private theorem box27031_13_gram64_run0_eq : (box27031_13_gram62_right.bind (run row27031Orientation.signs 21 0x3120214042104297219791a492a1a9714231a430a13071302130a32042979174a2703270734071407320)) = box27031_13_gram64_run0 := by decide +kernel

private theorem box27031_13_gram64_run : box27031_13_gram62_right.bind (run row27031Orientation.signs 21 0x3120214042104297219791a492a1a9714231a430a13071302130a32042979174a2703270734071407320) = box27031_13_gram64_run0 :=
  box27031_13_gram64_run0_eq

def box27031_13_gram64 : Tree 12 := .close 21 0x3120214042104297219791a492a1a9714231a430a13071302130a32042979174a2703270734071407320
private theorem box27031_13_gram64_checked : box27031_13_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram64_run (by decide +kernel)

def box27031_13_gram62 : Tree 12 := .split 2 0xa410a310 0 7 (140980850685605) box27031_13_gram63 box27031_13_gram64
private theorem box27031_13_gram62_checked : box27031_13_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram62_run box27031_13_gram62_left_eq box27031_13_gram62_right_eq box27031_13_gram63_checked box27031_13_gram64_checked

private def box27031_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram61_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_13_gram65_run0 : Option (Grid 12) := box27031_13_gram65_run0Rows.map Grid.ofRows
private theorem box27031_13_gram65_run0_eq : (box27031_13_gram61_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_13_gram65_run0 := by decide +kernel

private theorem box27031_13_gram65_run : box27031_13_gram61_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_13_gram65_run0 :=
  box27031_13_gram65_run0_eq

private def box27031_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram65_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram65_left : Option (Grid 12) := box27031_13_gram65_leftRows.map Grid.ofRows
private theorem box27031_13_gram65_left_eq : splitChild? row27031Orientation.signs box27031_13_gram65_run0 0 0 0 7 (140980850685605) false = box27031_13_gram65_left := by decide +kernel

private def box27031_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram65_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram65_right : Option (Grid 12) := box27031_13_gram65_rightRows.map Grid.ofRows
private theorem box27031_13_gram65_right_eq : splitChild? row27031Orientation.signs box27031_13_gram65_run0 0 0 0 7 (140980850685605) true = box27031_13_gram65_right := by decide +kernel

private def box27031_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270))).map Grid.toRows)
private def box27031_13_gram66_run0 : Option (Grid 12) := box27031_13_gram66_run0Rows.map Grid.ofRows
private theorem box27031_13_gram66_run0_eq : (box27031_13_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270)) = box27031_13_gram66_run0 := by decide +kernel

private theorem box27031_13_gram66_run : box27031_13_gram65_left.bind (run row27031Orientation.signs 5 0xa1302130a32032a0a270) = box27031_13_gram66_run0 :=
  box27031_13_gram66_run0_eq

private def box27031_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram66_run0 0 0 4 7 (-186300274118918) false).map Grid.toRows)
private def box27031_13_gram66_left : Option (Grid 12) := box27031_13_gram66_leftRows.map Grid.ofRows
private theorem box27031_13_gram66_left_eq : splitChild? row27031Orientation.signs box27031_13_gram66_run0 0 0 4 7 (-186300274118918) false = box27031_13_gram66_left := by decide +kernel

private def box27031_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram66_run0 0 0 4 7 (-186300274118918) true).map Grid.toRows)
private def box27031_13_gram66_right : Option (Grid 12) := box27031_13_gram66_rightRows.map Grid.ofRows
private theorem box27031_13_gram66_right_eq : splitChild? row27031Orientation.signs box27031_13_gram66_run0 0 0 4 7 (-186300274118918) true = box27031_13_gram66_right := by decide +kernel

private def box27031_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram66_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140))).map Grid.toRows)
private def box27031_13_gram67_run0 : Option (Grid 12) := box27031_13_gram67_run0Rows.map Grid.ofRows
private theorem box27031_13_gram67_run0_eq : (box27031_13_gram66_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140)) = box27031_13_gram67_run0 := by decide +kernel

private theorem box27031_13_gram67_run : box27031_13_gram66_left.bind (run row27031Orientation.signs 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140) = box27031_13_gram67_run0 :=
  box27031_13_gram67_run0_eq

def box27031_13_gram67 : Tree 12 := .close 17 0x93419340914090439372907292a1a9719071934132a0a340a4977194917473407140
private theorem box27031_13_gram67_checked : box27031_13_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram67_run (by decide +kernel)

private def box27031_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram66_right.bind (run row27031Orientation.signs 12 0x931090a49074907292a1a9719341a4309174a37073407140))).map Grid.toRows)
private def box27031_13_gram68_run0 : Option (Grid 12) := box27031_13_gram68_run0Rows.map Grid.ofRows
private theorem box27031_13_gram68_run0_eq : (box27031_13_gram66_right.bind (run row27031Orientation.signs 12 0x931090a49074907292a1a9719341a4309174a37073407140)) = box27031_13_gram68_run0 := by decide +kernel

private theorem box27031_13_gram68_run : box27031_13_gram66_right.bind (run row27031Orientation.signs 12 0x931090a49074907292a1a9719341a4309174a37073407140) = box27031_13_gram68_run0 :=
  box27031_13_gram68_run0_eq

def box27031_13_gram68 : Tree 12 := .close 12 0x931090a49074907292a1a9719341a4309174a37073407140
private theorem box27031_13_gram68_checked : box27031_13_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram68_run (by decide +kernel)

def box27031_13_gram66 : Tree 12 := .split 5 0xa1302130a32032a0a270 4 7 (-186300274118918) box27031_13_gram67 box27031_13_gram68
private theorem box27031_13_gram66_checked : box27031_13_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram66_run box27031_13_gram66_left_eq box27031_13_gram66_right_eq box27031_13_gram67_checked box27031_13_gram68_checked

private def box27031_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_13_gram69_run0 : Option (Grid 12) := box27031_13_gram69_run0Rows.map Grid.ofRows
private theorem box27031_13_gram69_run0_eq : (box27031_13_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320)) = box27031_13_gram69_run0 := by decide +kernel

private theorem box27031_13_gram69_run : box27031_13_gram65_right.bind (run row27031Orientation.signs 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320) = box27031_13_gram69_run0 :=
  box27031_13_gram69_run0_eq

def box27031_13_gram69 : Tree 12 := .close 24 0x93419340914090439372907292a1a971934191a490a4a971907132a0a430a1302130a3209174a2703270734071407320
private theorem box27031_13_gram69_checked : box27031_13_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram69_run (by decide +kernel)

def box27031_13_gram65 : Tree 12 := .split 1 0xa340 0 7 (140980850685605) box27031_13_gram66 box27031_13_gram69
private theorem box27031_13_gram65_checked : box27031_13_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram65_run box27031_13_gram65_left_eq box27031_13_gram65_right_eq box27031_13_gram66_checked box27031_13_gram69_checked

def box27031_13_gram61 : Tree 12 := .split 2 0xa4977194 0 10 (-139105357933464) box27031_13_gram62 box27031_13_gram65
private theorem box27031_13_gram61_checked : box27031_13_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram61_run box27031_13_gram61_left_eq box27031_13_gram61_right_eq box27031_13_gram62_checked box27031_13_gram65_checked

private def box27031_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram60_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_13_gram70_run0 : Option (Grid 12) := box27031_13_gram70_run0Rows.map Grid.ofRows
private theorem box27031_13_gram70_run0_eq : (box27031_13_gram60_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_13_gram70_run0 := by decide +kernel

private theorem box27031_13_gram70_run : box27031_13_gram60_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_13_gram70_run0 :=
  box27031_13_gram70_run0_eq

private def box27031_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram70_run0 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram70_left : Option (Grid 12) := box27031_13_gram70_leftRows.map Grid.ofRows
private theorem box27031_13_gram70_left_eq : splitChild? row27031Orientation.signs box27031_13_gram70_run0 0 0 0 10 (-139105357933464) false = box27031_13_gram70_left := by decide +kernel

private def box27031_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram70_run0 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram70_right : Option (Grid 12) := box27031_13_gram70_rightRows.map Grid.ofRows
private theorem box27031_13_gram70_right_eq : splitChild? row27031Orientation.signs box27031_13_gram70_run0 0 0 0 10 (-139105357933464) true = box27031_13_gram70_right := by decide +kernel

private def box27031_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310))).map Grid.toRows)
private def box27031_13_gram71_run0 : Option (Grid 12) := box27031_13_gram71_run0Rows.map Grid.ofRows
private theorem box27031_13_gram71_run0_eq : (box27031_13_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310)) = box27031_13_gram71_run0 := by decide +kernel

private theorem box27031_13_gram71_run : box27031_13_gram70_left.bind (run row27031Orientation.signs 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310) = box27031_13_gram71_run0 :=
  box27031_13_gram71_run0_eq

private def box27031_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram71_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram71_left : Option (Grid 12) := box27031_13_gram71_leftRows.map Grid.ofRows
private theorem box27031_13_gram71_left_eq : splitChild? row27031Orientation.signs box27031_13_gram71_run0 0 0 0 7 (140980850685605) false = box27031_13_gram71_left := by decide +kernel

private def box27031_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram71_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram71_right : Option (Grid 12) := box27031_13_gram71_rightRows.map Grid.ofRows
private theorem box27031_13_gram71_right_eq : splitChild? row27031Orientation.signs box27031_13_gram71_run0 0 0 0 7 (140980850685605) true = box27031_13_gram71_right := by decide +kernel

private def box27031_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram71_left.bind (run row27031Orientation.signs 8 0x429792a4a974a472a941a470a2704270))).map Grid.toRows)
private def box27031_13_gram72_run0 : Option (Grid 12) := box27031_13_gram72_run0Rows.map Grid.ofRows
private theorem box27031_13_gram72_run0_eq : (box27031_13_gram71_left.bind (run row27031Orientation.signs 8 0x429792a4a974a472a941a470a2704270)) = box27031_13_gram72_run0 := by decide +kernel

private theorem box27031_13_gram72_run : box27031_13_gram71_left.bind (run row27031Orientation.signs 8 0x429792a4a974a472a941a470a2704270) = box27031_13_gram72_run0 :=
  box27031_13_gram72_run0_eq

def box27031_13_gram72 : Tree 12 := .close 8 0x429792a4a974a472a941a470a2704270
private theorem box27031_13_gram72_checked : box27031_13_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram72_run (by decide +kernel)

private def box27031_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram71_right.bind (run row27031Orientation.signs 15 0x2140429792a492a1a97121a0a430a130a3209174a2704270714071307320))).map Grid.toRows)
private def box27031_13_gram73_run0 : Option (Grid 12) := box27031_13_gram73_run0Rows.map Grid.ofRows
private theorem box27031_13_gram73_run0_eq : (box27031_13_gram71_right.bind (run row27031Orientation.signs 15 0x2140429792a492a1a97121a0a430a130a3209174a2704270714071307320)) = box27031_13_gram73_run0 := by decide +kernel

private theorem box27031_13_gram73_run : box27031_13_gram71_right.bind (run row27031Orientation.signs 15 0x2140429792a492a1a97121a0a430a130a3209174a2704270714071307320) = box27031_13_gram73_run0 :=
  box27031_13_gram73_run0_eq

def box27031_13_gram73 : Tree 12 := .close 15 0x2140429792a492a1a97121a0a430a130a3209174a2704270714071307320
private theorem box27031_13_gram73_checked : box27031_13_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram73_run (by decide +kernel)

def box27031_13_gram71 : Tree 12 := .split 14 0x4231213042a732a0a4304230a130a32073a032a0a270a230a410a310 0 7 (140980850685605) box27031_13_gram72 box27031_13_gram73
private theorem box27031_13_gram71_checked : box27031_13_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram71_run box27031_13_gram71_left_eq box27031_13_gram71_right_eq box27031_13_gram72_checked box27031_13_gram73_checked

private def box27031_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram70_right.bind (run row27031Orientation.signs 6 0x4230213032a0a270a410a310))).map Grid.toRows)
private def box27031_13_gram74_run0 : Option (Grid 12) := box27031_13_gram74_run0Rows.map Grid.ofRows
private theorem box27031_13_gram74_run0_eq : (box27031_13_gram70_right.bind (run row27031Orientation.signs 6 0x4230213032a0a270a410a310)) = box27031_13_gram74_run0 := by decide +kernel

private theorem box27031_13_gram74_run : box27031_13_gram70_right.bind (run row27031Orientation.signs 6 0x4230213032a0a270a410a310) = box27031_13_gram74_run0 :=
  box27031_13_gram74_run0_eq

private def box27031_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram74_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram74_left : Option (Grid 12) := box27031_13_gram74_leftRows.map Grid.ofRows
private theorem box27031_13_gram74_left_eq : splitChild? row27031Orientation.signs box27031_13_gram74_run0 0 0 0 7 (140980850685605) false = box27031_13_gram74_left := by decide +kernel

private def box27031_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram74_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram74_right : Option (Grid 12) := box27031_13_gram74_rightRows.map Grid.ofRows
private theorem box27031_13_gram74_right_eq : splitChild? row27031Orientation.signs box27031_13_gram74_run0 0 0 0 7 (140980850685605) true = box27031_13_gram74_right := by decide +kernel

private def box27031_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram74_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_13_gram75_run0 : Option (Grid 12) := box27031_13_gram75_run0Rows.map Grid.ofRows
private theorem box27031_13_gram75_run0_eq : (box27031_13_gram74_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_13_gram75_run0 := by decide +kernel

private theorem box27031_13_gram75_run : box27031_13_gram74_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_13_gram75_run0 :=
  box27031_13_gram75_run0_eq

private def box27031_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram75_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram75_left : Option (Grid 12) := box27031_13_gram75_leftRows.map Grid.ofRows
private theorem box27031_13_gram75_left_eq : splitChild? row27031Orientation.signs box27031_13_gram75_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram75_left := by decide +kernel

private def box27031_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram75_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram75_right : Option (Grid 12) := box27031_13_gram75_rightRows.map Grid.ofRows
private theorem box27031_13_gram75_right_eq : splitChild? row27031Orientation.signs box27031_13_gram75_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram75_right := by decide +kernel

private def box27031_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram75_left.bind (run row27031Orientation.signs 14 0xa094a9749074907292a1a971a470a430a13071309174a37073407140))).map Grid.toRows)
private def box27031_13_gram76_run0 : Option (Grid 12) := box27031_13_gram76_run0Rows.map Grid.ofRows
private theorem box27031_13_gram76_run0_eq : (box27031_13_gram75_left.bind (run row27031Orientation.signs 14 0xa094a9749074907292a1a971a470a430a13071309174a37073407140)) = box27031_13_gram76_run0 := by decide +kernel

private theorem box27031_13_gram76_run : box27031_13_gram75_left.bind (run row27031Orientation.signs 14 0xa094a9749074907292a1a971a470a430a13071309174a37073407140) = box27031_13_gram76_run0 :=
  box27031_13_gram76_run0_eq

def box27031_13_gram76 : Tree 12 := .close 14 0xa094a9749074907292a1a971a470a430a13071309174a37073407140
private theorem box27031_13_gram76_checked : box27031_13_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram76_run (by decide +kernel)

private def box27031_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_13_gram77_run0 : Option (Grid 12) := box27031_13_gram77_run0Rows.map Grid.ofRows
private theorem box27031_13_gram77_run0_eq : (box27031_13_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_13_gram77_run0 := by decide +kernel

private theorem box27031_13_gram77_run : box27031_13_gram75_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_13_gram77_run0 :=
  box27031_13_gram77_run0_eq

def box27031_13_gram77 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_13_gram77_checked : box27031_13_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram77_run (by decide +kernel)

def box27031_13_gram75 : Tree 12 := .split 1 0xa270 4 7 (-140980850685607) box27031_13_gram76 box27031_13_gram77
private theorem box27031_13_gram75_checked : box27031_13_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram75_run box27031_13_gram75_left_eq box27031_13_gram75_right_eq box27031_13_gram76_checked box27031_13_gram77_checked

private def box27031_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram74_right.bind (run row27031Orientation.signs 13 0x213032a0a430a130a3209174423132a021a0a370a27071407320))).map Grid.toRows)
private def box27031_13_gram78_run0 : Option (Grid 12) := box27031_13_gram78_run0Rows.map Grid.ofRows
private theorem box27031_13_gram78_run0_eq : (box27031_13_gram74_right.bind (run row27031Orientation.signs 13 0x213032a0a430a130a3209174423132a021a0a370a27071407320)) = box27031_13_gram78_run0 := by decide +kernel

private theorem box27031_13_gram78_run : box27031_13_gram74_right.bind (run row27031Orientation.signs 13 0x213032a0a430a130a3209174423132a021a0a370a27071407320) = box27031_13_gram78_run0 :=
  box27031_13_gram78_run0_eq

private def box27031_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram78_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram78_left : Option (Grid 12) := box27031_13_gram78_leftRows.map Grid.ofRows
private theorem box27031_13_gram78_left_eq : splitChild? row27031Orientation.signs box27031_13_gram78_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram78_left := by decide +kernel

private def box27031_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram78_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram78_right : Option (Grid 12) := box27031_13_gram78_rightRows.map Grid.ofRows
private theorem box27031_13_gram78_right_eq : splitChild? row27031Orientation.signs box27031_13_gram78_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram78_right := by decide +kernel

private def box27031_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram78_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a13021307194917432a0a370427073407140))).map Grid.toRows)
private def box27031_13_gram79_run0 : Option (Grid 12) := box27031_13_gram79_run0Rows.map Grid.ofRows
private theorem box27031_13_gram79_run0_eq : (box27031_13_gram78_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a13021307194917432a0a370427073407140)) = box27031_13_gram79_run0 := by decide +kernel

private theorem box27031_13_gram79_run : box27031_13_gram78_left.bind (run row27031Orientation.signs 14 0x7420429792a1a9717140a13021307194917432a0a370427073407140) = box27031_13_gram79_run0 :=
  box27031_13_gram79_run0_eq

def box27031_13_gram79 : Tree 12 := .close 14 0x7420429792a1a9717140a13021307194917432a0a370427073407140
private theorem box27031_13_gram79_checked : box27031_13_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram79_run (by decide +kernel)

private def box27031_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram78_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a971a041a4707140))).map Grid.toRows)
private def box27031_13_gram80_run0 : Option (Grid 12) := box27031_13_gram80_run0Rows.map Grid.ofRows
private theorem box27031_13_gram80_run0_eq : (box27031_13_gram78_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a971a041a4707140)) = box27031_13_gram80_run0 := by decide +kernel

private theorem box27031_13_gram80_run : box27031_13_gram78_right.bind (run row27031Orientation.signs 8 0x90a4a974907292a1a971a041a4707140) = box27031_13_gram80_run0 :=
  box27031_13_gram80_run0_eq

def box27031_13_gram80 : Tree 12 := .close 8 0x90a4a974907292a1a971a041a4707140
private theorem box27031_13_gram80_checked : box27031_13_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram80_run (by decide +kernel)

def box27031_13_gram78 : Tree 12 := .split 13 0x213032a0a430a130a3209174423132a021a0a370a27071407320 4 7 (-140980850685607) box27031_13_gram79 box27031_13_gram80
private theorem box27031_13_gram78_checked : box27031_13_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram78_run box27031_13_gram78_left_eq box27031_13_gram78_right_eq box27031_13_gram79_checked box27031_13_gram80_checked

def box27031_13_gram74 : Tree 12 := .split 6 0x4230213032a0a270a410a310 0 7 (140980850685605) box27031_13_gram75 box27031_13_gram78
private theorem box27031_13_gram74_checked : box27031_13_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram74_run box27031_13_gram74_left_eq box27031_13_gram74_right_eq box27031_13_gram75_checked box27031_13_gram78_checked

def box27031_13_gram70 : Tree 12 := .split 2 0x91747140 0 10 (-139105357933464) box27031_13_gram71 box27031_13_gram74
private theorem box27031_13_gram70_checked : box27031_13_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram70_run box27031_13_gram70_left_eq box27031_13_gram70_right_eq box27031_13_gram71_checked box27031_13_gram74_checked

def box27031_13_gram60 : Tree 12 := .split 0 0x0 4 7 (-163640562402262) box27031_13_gram61 box27031_13_gram70
private theorem box27031_13_gram60_checked : box27031_13_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram60_run box27031_13_gram60_left_eq box27031_13_gram60_right_eq box27031_13_gram61_checked box27031_13_gram70_checked

private def box27031_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram59_right.bind (run row27031Orientation.signs 3 0xa27073407320))).map Grid.toRows)
private def box27031_13_gram81_run0 : Option (Grid 12) := box27031_13_gram81_run0Rows.map Grid.ofRows
private theorem box27031_13_gram81_run0_eq : (box27031_13_gram59_right.bind (run row27031Orientation.signs 3 0xa27073407320)) = box27031_13_gram81_run0 := by decide +kernel

private theorem box27031_13_gram81_run : box27031_13_gram59_right.bind (run row27031Orientation.signs 3 0xa27073407320) = box27031_13_gram81_run0 :=
  box27031_13_gram81_run0_eq

private def box27031_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram81_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27031_13_gram81_left : Option (Grid 12) := box27031_13_gram81_leftRows.map Grid.ofRows
private theorem box27031_13_gram81_left_eq : splitChild? row27031Orientation.signs box27031_13_gram81_run0 0 0 4 7 (-163640562402262) false = box27031_13_gram81_left := by decide +kernel

private def box27031_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram81_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27031_13_gram81_right : Option (Grid 12) := box27031_13_gram81_rightRows.map Grid.ofRows
private theorem box27031_13_gram81_right_eq : splitChild? row27031Orientation.signs box27031_13_gram81_run0 0 0 4 7 (-163640562402262) true = box27031_13_gram81_right := by decide +kernel

private def box27031_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram81_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_13_gram82_run0 : Option (Grid 12) := box27031_13_gram82_run0Rows.map Grid.ofRows
private theorem box27031_13_gram82_run0_eq : (box27031_13_gram81_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_13_gram82_run0 := by decide +kernel

private theorem box27031_13_gram82_run : box27031_13_gram81_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_13_gram82_run0 :=
  box27031_13_gram82_run0_eq

def box27031_13_gram82 : Tree 12 := .close 1 0x7043
private theorem box27031_13_gram82_checked : box27031_13_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram82_run (by decide +kernel)

private def box27031_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram81_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_13_gram83_run0 : Option (Grid 12) := box27031_13_gram83_run0Rows.map Grid.ofRows
private theorem box27031_13_gram83_run0_eq : (box27031_13_gram81_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_13_gram83_run0 := by decide +kernel

private theorem box27031_13_gram83_run : box27031_13_gram81_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_13_gram83_run0 :=
  box27031_13_gram83_run0_eq

private def box27031_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram83_run0 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram83_left : Option (Grid 12) := box27031_13_gram83_leftRows.map Grid.ofRows
private theorem box27031_13_gram83_left_eq : splitChild? row27031Orientation.signs box27031_13_gram83_run0 0 0 0 10 (-139105357933464) false = box27031_13_gram83_left := by decide +kernel

private def box27031_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram83_run0 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram83_right : Option (Grid 12) := box27031_13_gram83_rightRows.map Grid.ofRows
private theorem box27031_13_gram83_right_eq : splitChild? row27031Orientation.signs box27031_13_gram83_run0 0 0 0 10 (-139105357933464) true = box27031_13_gram83_right := by decide +kernel

private def box27031_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram83_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310))).map Grid.toRows)
private def box27031_13_gram84_run0 : Option (Grid 12) := box27031_13_gram84_run0Rows.map Grid.ofRows
private theorem box27031_13_gram84_run0_eq : (box27031_13_gram83_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310)) = box27031_13_gram84_run0 := by decide +kernel

private theorem box27031_13_gram84_run : box27031_13_gram83_left.bind (run row27031Orientation.signs 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310) = box27031_13_gram84_run0 :=
  box27031_13_gram84_run0_eq

def box27031_13_gram84 : Tree 12 := .close 21 0x43212140429792a1a9714231213091a4a97432a021a0a430a230a130a32042a7a270a430a320a410a310
private theorem box27031_13_gram84_checked : box27031_13_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram84_run (by decide +kernel)

private def box27031_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310))).map Grid.toRows)
private def box27031_13_gram85_run0 : Option (Grid 12) := box27031_13_gram85_run0Rows.map Grid.ofRows
private theorem box27031_13_gram85_run0_eq : (box27031_13_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310)) = box27031_13_gram85_run0 := by decide +kernel

private theorem box27031_13_gram85_run : box27031_13_gram83_right.bind (run row27031Orientation.signs 4 0x213032a0a410a310) = box27031_13_gram85_run0 :=
  box27031_13_gram85_run0_eq

private def box27031_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram85_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram85_left : Option (Grid 12) := box27031_13_gram85_leftRows.map Grid.ofRows
private theorem box27031_13_gram85_left_eq : splitChild? row27031Orientation.signs box27031_13_gram85_run0 0 0 0 7 (186300274118917) false = box27031_13_gram85_left := by decide +kernel

private def box27031_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram85_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram85_right : Option (Grid 12) := box27031_13_gram85_rightRows.map Grid.ofRows
private theorem box27031_13_gram85_right_eq : splitChild? row27031Orientation.signs box27031_13_gram85_run0 0 0 0 7 (186300274118917) true = box27031_13_gram85_right := by decide +kernel

private def box27031_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram85_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140))).map Grid.toRows)
private def box27031_13_gram86_run0 : Option (Grid 12) := box27031_13_gram86_run0Rows.map Grid.ofRows
private theorem box27031_13_gram86_run0_eq : (box27031_13_gram85_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140)) = box27031_13_gram86_run0 := by decide +kernel

private theorem box27031_13_gram86_run : box27031_13_gram85_left.bind (run row27031Orientation.signs 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140) = box27031_13_gram86_run0 :=
  box27031_13_gram86_run0_eq

private def box27031_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram86_run0 0 0 4 7 (-140980850685607) false).map Grid.toRows)
private def box27031_13_gram86_left : Option (Grid 12) := box27031_13_gram86_leftRows.map Grid.ofRows
private theorem box27031_13_gram86_left_eq : splitChild? row27031Orientation.signs box27031_13_gram86_run0 0 0 4 7 (-140980850685607) false = box27031_13_gram86_left := by decide +kernel

private def box27031_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram86_run0 0 0 4 7 (-140980850685607) true).map Grid.toRows)
private def box27031_13_gram86_right : Option (Grid 12) := box27031_13_gram86_rightRows.map Grid.ofRows
private theorem box27031_13_gram86_right_eq : splitChild? row27031Orientation.signs box27031_13_gram86_run0 0 0 4 7 (-140980850685607) true = box27031_13_gram86_right := by decide +kernel

private def box27031_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_13_gram87_run0 : Option (Grid 12) := box27031_13_gram87_run0Rows.map Grid.ofRows
private theorem box27031_13_gram87_run0_eq : (box27031_13_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_13_gram87_run0 := by decide +kernel

private theorem box27031_13_gram87_run : box27031_13_gram86_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_13_gram87_run0 :=
  box27031_13_gram87_run0_eq

def box27031_13_gram87 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_13_gram87_checked : box27031_13_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram87_run (by decide +kernel)

private def box27031_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram86_right.bind (run row27031Orientation.signs 9 0x7420429792a4a97492a1a971a47142707140))).map Grid.toRows)
private def box27031_13_gram88_run0 : Option (Grid 12) := box27031_13_gram88_run0Rows.map Grid.ofRows
private theorem box27031_13_gram88_run0_eq : (box27031_13_gram86_right.bind (run row27031Orientation.signs 9 0x7420429792a4a97492a1a971a47142707140)) = box27031_13_gram88_run0 := by decide +kernel

private theorem box27031_13_gram88_run : box27031_13_gram86_right.bind (run row27031Orientation.signs 9 0x7420429792a4a97492a1a971a47142707140) = box27031_13_gram88_run0 :=
  box27031_13_gram88_run0_eq

def box27031_13_gram88 : Tree 12 := .close 9 0x7420429792a4a97492a1a971a47142707140
private theorem box27031_13_gram88_checked : box27031_13_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram88_run (by decide +kernel)

def box27031_13_gram86 : Tree 12 := .split 13 0x429792a1423121304210a97432a0a430a130a3209174a2707140 4 7 (-140980850685607) box27031_13_gram87 box27031_13_gram88
private theorem box27031_13_gram86_checked : box27031_13_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram86_run box27031_13_gram86_left_eq box27031_13_gram86_right_eq box27031_13_gram87_checked box27031_13_gram88_checked

private def box27031_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram85_right.bind (run row27031Orientation.signs 20 0x4021214021304210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320))).map Grid.toRows)
private def box27031_13_gram89_run0 : Option (Grid 12) := box27031_13_gram89_run0Rows.map Grid.ofRows
private theorem box27031_13_gram89_run0_eq : (box27031_13_gram85_right.bind (run row27031Orientation.signs 20 0x4021214021304210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320)) = box27031_13_gram89_run0 := by decide +kernel

private theorem box27031_13_gram89_run : box27031_13_gram85_right.bind (run row27031Orientation.signs 20 0x4021214021304210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320) = box27031_13_gram89_run0 :=
  box27031_13_gram89_run0_eq

def box27031_13_gram89 : Tree 12 := .close 20 0x4021214021304210429792a1a971423132a0a1302130a3204210917432a021a0a370a27071307320
private theorem box27031_13_gram89_checked : box27031_13_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram89_run (by decide +kernel)

def box27031_13_gram85 : Tree 12 := .split 4 0x213032a0a410a310 0 7 (186300274118917) box27031_13_gram86 box27031_13_gram89
private theorem box27031_13_gram85_checked : box27031_13_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram85_run box27031_13_gram85_left_eq box27031_13_gram85_right_eq box27031_13_gram86_checked box27031_13_gram89_checked

def box27031_13_gram83 : Tree 12 := .split 1 0x7140 0 10 (-139105357933464) box27031_13_gram84 box27031_13_gram85
private theorem box27031_13_gram83_checked : box27031_13_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram83_run box27031_13_gram83_left_eq box27031_13_gram83_right_eq box27031_13_gram84_checked box27031_13_gram85_checked

def box27031_13_gram81 : Tree 12 := .split 3 0xa27073407320 4 7 (-163640562402262) box27031_13_gram82 box27031_13_gram83
private theorem box27031_13_gram81_checked : box27031_13_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram81_run box27031_13_gram81_left_eq box27031_13_gram81_right_eq box27031_13_gram82_checked box27031_13_gram83_checked

def box27031_13_gram59 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box27031_13_gram60 box27031_13_gram81
private theorem box27031_13_gram59_checked : box27031_13_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram59_run box27031_13_gram59_left_eq box27031_13_gram59_right_eq box27031_13_gram60_checked box27031_13_gram81_checked

def box27031_13_gram57 : Tree 12 := .split 1 0x7194 0 10 (-162390233900834) box27031_13_gram58 box27031_13_gram59
private theorem box27031_13_gram57_checked : box27031_13_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram57_run box27031_13_gram57_left_eq box27031_13_gram57_right_eq box27031_13_gram58_checked box27031_13_gram59_checked

private theorem box27031_13_gram90_run : box27031_13_gram56_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram56_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram56_right

private def box27031_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram56_right 0 0 0 10 (-162390233900834) false).map Grid.toRows)
private def box27031_13_gram90_left : Option (Grid 12) := box27031_13_gram90_leftRows.map Grid.ofRows
private theorem box27031_13_gram90_left_eq : splitChild? row27031Orientation.signs box27031_13_gram56_right 0 0 0 10 (-162390233900834) false = box27031_13_gram90_left := by decide +kernel

private def box27031_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram56_right 0 0 0 10 (-162390233900834) true).map Grid.toRows)
private def box27031_13_gram90_right : Option (Grid 12) := box27031_13_gram90_rightRows.map Grid.ofRows
private theorem box27031_13_gram90_right_eq : splitChild? row27031Orientation.signs box27031_13_gram56_right 0 0 0 10 (-162390233900834) true = box27031_13_gram90_right := by decide +kernel

private def box27031_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram90_left.bind (run row27031Orientation.signs 15 0x4321214042302130321042a7a450a2502150a23050a1a130a320a410a310))).map Grid.toRows)
private def box27031_13_gram91_run0 : Option (Grid 12) := box27031_13_gram91_run0Rows.map Grid.ofRows
private theorem box27031_13_gram91_run0_eq : (box27031_13_gram90_left.bind (run row27031Orientation.signs 15 0x4321214042302130321042a7a450a2502150a23050a1a130a320a410a310)) = box27031_13_gram91_run0 := by decide +kernel

private theorem box27031_13_gram91_run : box27031_13_gram90_left.bind (run row27031Orientation.signs 15 0x4321214042302130321042a7a450a2502150a23050a1a130a320a410a310) = box27031_13_gram91_run0 :=
  box27031_13_gram91_run0_eq

def box27031_13_gram91 : Tree 12 := .close 15 0x4321214042302130321042a7a450a2502150a23050a1a130a320a410a310
private theorem box27031_13_gram91_checked : box27031_13_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram91_run (by decide +kernel)

private def box27031_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram90_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_13_gram92_run0 : Option (Grid 12) := box27031_13_gram92_run0Rows.map Grid.ofRows
private theorem box27031_13_gram92_run0_eq : (box27031_13_gram90_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_13_gram92_run0 := by decide +kernel

private theorem box27031_13_gram92_run : box27031_13_gram90_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_13_gram92_run0 :=
  box27031_13_gram92_run0_eq

private def box27031_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram92_run0 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram92_left : Option (Grid 12) := box27031_13_gram92_leftRows.map Grid.ofRows
private theorem box27031_13_gram92_left_eq : splitChild? row27031Orientation.signs box27031_13_gram92_run0 0 0 0 7 (163640562402261) false = box27031_13_gram92_left := by decide +kernel

private def box27031_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram92_run0 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram92_right : Option (Grid 12) := box27031_13_gram92_rightRows.map Grid.ofRows
private theorem box27031_13_gram92_right_eq : splitChild? row27031Orientation.signs box27031_13_gram92_run0 0 0 0 7 (163640562402261) true = box27031_13_gram92_right := by decide +kernel

private def box27031_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270))).map Grid.toRows)
private def box27031_13_gram93_run0 : Option (Grid 12) := box27031_13_gram93_run0Rows.map Grid.ofRows
private theorem box27031_13_gram93_run0_eq : (box27031_13_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270)) = box27031_13_gram93_run0 := by decide +kernel

private theorem box27031_13_gram93_run : box27031_13_gram92_left.bind (run row27031Orientation.signs 2 0x7120a270) = box27031_13_gram93_run0 :=
  box27031_13_gram93_run0_eq

private def box27031_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram93_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram93_left : Option (Grid 12) := box27031_13_gram93_leftRows.map Grid.ofRows
private theorem box27031_13_gram93_left_eq : splitChild? row27031Orientation.signs box27031_13_gram93_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram93_left := by decide +kernel

private def box27031_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram93_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram93_right : Option (Grid 12) := box27031_13_gram93_rightRows.map Grid.ofRows
private theorem box27031_13_gram93_right_eq : splitChild? row27031Orientation.signs box27031_13_gram93_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram93_right := by decide +kernel

private theorem box27031_13_gram94_run : box27031_13_gram93_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram93_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram93_left

private def box27031_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram93_left 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram94_left : Option (Grid 12) := box27031_13_gram94_leftRows.map Grid.ofRows
private theorem box27031_13_gram94_left_eq : splitChild? row27031Orientation.signs box27031_13_gram93_left 0 0 0 10 (-139105357933464) false = box27031_13_gram94_left := by decide +kernel

private def box27031_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram93_left 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram94_right : Option (Grid 12) := box27031_13_gram94_rightRows.map Grid.ofRows
private theorem box27031_13_gram94_right_eq : splitChild? row27031Orientation.signs box27031_13_gram93_left 0 0 0 10 (-139105357933464) true = box27031_13_gram94_right := by decide +kernel

private def box27031_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310))).map Grid.toRows)
private def box27031_13_gram95_run0 : Option (Grid 12) := box27031_13_gram95_run0Rows.map Grid.ofRows
private theorem box27031_13_gram95_run0_eq : (box27031_13_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310)) = box27031_13_gram95_run0 := by decide +kernel

private theorem box27031_13_gram95_run : box27031_13_gram94_left.bind (run row27031Orientation.signs 11 0x432132a0427042302130a32042a732a0a470a230a310) = box27031_13_gram95_run0 :=
  box27031_13_gram95_run0_eq

def box27031_13_gram95 : Tree 12 := .close 11 0x432132a0427042302130a32042a732a0a470a230a310
private theorem box27031_13_gram95_checked : box27031_13_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram95_run (by decide +kernel)

private def box27031_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram94_right.bind (run row27031Orientation.signs 13 0x7042423132a0a2304230213042a7a34132a0a470a270a130a310))).map Grid.toRows)
private def box27031_13_gram96_run0 : Option (Grid 12) := box27031_13_gram96_run0Rows.map Grid.ofRows
private theorem box27031_13_gram96_run0_eq : (box27031_13_gram94_right.bind (run row27031Orientation.signs 13 0x7042423132a0a2304230213042a7a34132a0a470a270a130a310)) = box27031_13_gram96_run0 := by decide +kernel

private theorem box27031_13_gram96_run : box27031_13_gram94_right.bind (run row27031Orientation.signs 13 0x7042423132a0a2304230213042a7a34132a0a470a270a130a310) = box27031_13_gram96_run0 :=
  box27031_13_gram96_run0_eq

def box27031_13_gram96 : Tree 12 := .close 13 0x7042423132a0a2304230213042a7a34132a0a470a270a130a310
private theorem box27031_13_gram96_checked : box27031_13_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram96_run (by decide +kernel)

def box27031_13_gram94 : Tree 12 := .split 0 0x0 0 10 (-139105357933464) box27031_13_gram95 box27031_13_gram96
private theorem box27031_13_gram94_checked : box27031_13_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram94_run box27031_13_gram94_left_eq box27031_13_gram94_right_eq box27031_13_gram95_checked box27031_13_gram96_checked

private def box27031_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140))).map Grid.toRows)
private def box27031_13_gram97_run0 : Option (Grid 12) := box27031_13_gram97_run0Rows.map Grid.ofRows
private theorem box27031_13_gram97_run0_eq : (box27031_13_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140)) = box27031_13_gram97_run0 := by decide +kernel

private theorem box27031_13_gram97_run : box27031_13_gram93_right.bind (run row27031Orientation.signs 10 0x721021a7a17371437340a23073a0a340a4707140) = box27031_13_gram97_run0 :=
  box27031_13_gram97_run0_eq

def box27031_13_gram97 : Tree 12 := .close 10 0x721021a7a17371437340a23073a0a340a4707140
private theorem box27031_13_gram97_checked : box27031_13_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram97_run (by decide +kernel)

def box27031_13_gram93 : Tree 12 := .split 2 0x7120a270 4 7 (-73001715535640) box27031_13_gram94 box27031_13_gram97
private theorem box27031_13_gram93_checked : box27031_13_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram93_run box27031_13_gram93_left_eq box27031_13_gram93_right_eq box27031_13_gram94_checked box27031_13_gram97_checked

private def box27031_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320))).map Grid.toRows)
private def box27031_13_gram98_run0 : Option (Grid 12) := box27031_13_gram98_run0Rows.map Grid.ofRows
private theorem box27031_13_gram98_run0_eq : (box27031_13_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320)) = box27031_13_gram98_run0 := by decide +kernel

private theorem box27031_13_gram98_run : box27031_13_gram92_right.bind (run row27031Orientation.signs 8 0x4230213032a0a341a130a320a2707320) = box27031_13_gram98_run0 :=
  box27031_13_gram98_run0_eq

private def box27031_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram98_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram98_left : Option (Grid 12) := box27031_13_gram98_leftRows.map Grid.ofRows
private theorem box27031_13_gram98_left_eq : splitChild? row27031Orientation.signs box27031_13_gram98_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram98_left := by decide +kernel

private def box27031_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram98_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram98_right : Option (Grid 12) := box27031_13_gram98_rightRows.map Grid.ofRows
private theorem box27031_13_gram98_right_eq : splitChild? row27031Orientation.signs box27031_13_gram98_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram98_right := by decide +kernel

private theorem box27031_13_gram99_run : box27031_13_gram98_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram98_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram98_left

private def box27031_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram98_left 0 0 0 10 (-139105357933464) false).map Grid.toRows)
private def box27031_13_gram99_left : Option (Grid 12) := box27031_13_gram99_leftRows.map Grid.ofRows
private theorem box27031_13_gram99_left_eq : splitChild? row27031Orientation.signs box27031_13_gram98_left 0 0 0 10 (-139105357933464) false = box27031_13_gram99_left := by decide +kernel

private def box27031_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram98_left 0 0 0 10 (-139105357933464) true).map Grid.toRows)
private def box27031_13_gram99_right : Option (Grid 12) := box27031_13_gram99_rightRows.map Grid.ofRows
private theorem box27031_13_gram99_right_eq : splitChild? row27031Orientation.signs box27031_13_gram98_left 0 0 0 10 (-139105357933464) true = box27031_13_gram99_right := by decide +kernel

private def box27031_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram99_left.bind (run row27031Orientation.signs 12 0x4321214042a7423132a021a0a270a430a230a320a410a310))).map Grid.toRows)
private def box27031_13_gram100_run0 : Option (Grid 12) := box27031_13_gram100_run0Rows.map Grid.ofRows
private theorem box27031_13_gram100_run0_eq : (box27031_13_gram99_left.bind (run row27031Orientation.signs 12 0x4321214042a7423132a021a0a270a430a230a320a410a310)) = box27031_13_gram100_run0 := by decide +kernel

private theorem box27031_13_gram100_run : box27031_13_gram99_left.bind (run row27031Orientation.signs 12 0x4321214042a7423132a021a0a270a430a230a320a410a310) = box27031_13_gram100_run0 :=
  box27031_13_gram100_run0_eq

def box27031_13_gram100 : Tree 12 := .close 12 0x4321214042a7423132a021a0a270a430a230a320a410a310
private theorem box27031_13_gram100_checked : box27031_13_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram100_run (by decide +kernel)

private def box27031_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram99_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310))).map Grid.toRows)
private def box27031_13_gram101_run0 : Option (Grid 12) := box27031_13_gram101_run0Rows.map Grid.ofRows
private theorem box27031_13_gram101_run0_eq : (box27031_13_gram99_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310)) = box27031_13_gram101_run0 := by decide +kernel

private theorem box27031_13_gram101_run : box27031_13_gram99_right.bind (run row27031Orientation.signs 4 0x73a0a130a410a310) = box27031_13_gram101_run0 :=
  box27031_13_gram101_run0_eq

private def box27031_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram101_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram101_left : Option (Grid 12) := box27031_13_gram101_leftRows.map Grid.ofRows
private theorem box27031_13_gram101_left_eq : splitChild? row27031Orientation.signs box27031_13_gram101_run0 0 0 0 7 (186300274118917) false = box27031_13_gram101_left := by decide +kernel

private def box27031_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram101_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram101_right : Option (Grid 12) := box27031_13_gram101_rightRows.map Grid.ofRows
private theorem box27031_13_gram101_right_eq : splitChild? row27031Orientation.signs box27031_13_gram101_run0 0 0 0 7 (186300274118917) true = box27031_13_gram101_right := by decide +kernel

private def box27031_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram101_left.bind (run row27031Orientation.signs 17 0x927492a1a97174a042a0a470a13021309174a074a47132a0a370a270734071407130))).map Grid.toRows)
private def box27031_13_gram102_run0 : Option (Grid 12) := box27031_13_gram102_run0Rows.map Grid.ofRows
private theorem box27031_13_gram102_run0_eq : (box27031_13_gram101_left.bind (run row27031Orientation.signs 17 0x927492a1a97174a042a0a470a13021309174a074a47132a0a370a270734071407130)) = box27031_13_gram102_run0 := by decide +kernel

private theorem box27031_13_gram102_run : box27031_13_gram101_left.bind (run row27031Orientation.signs 17 0x927492a1a97174a042a0a470a13021309174a074a47132a0a370a270734071407130) = box27031_13_gram102_run0 :=
  box27031_13_gram102_run0_eq

def box27031_13_gram102 : Tree 12 := .close 17 0x927492a1a97174a042a0a470a13021309174a074a47132a0a370a270734071407130
private theorem box27031_13_gram102_checked : box27031_13_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram101_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram102_run (by decide +kernel)

private def box27031_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram101_right.bind (run row27031Orientation.signs 25 0x21402130321042972143213074204210429792a132a0a97491744231a430a13071302130a32032a021a0a370a27071407320))).map Grid.toRows)
private def box27031_13_gram103_run0 : Option (Grid 12) := box27031_13_gram103_run0Rows.map Grid.ofRows
private theorem box27031_13_gram103_run0_eq : (box27031_13_gram101_right.bind (run row27031Orientation.signs 25 0x21402130321042972143213074204210429792a132a0a97491744231a430a13071302130a32032a021a0a370a27071407320)) = box27031_13_gram103_run0 := by decide +kernel

private theorem box27031_13_gram103_run : box27031_13_gram101_right.bind (run row27031Orientation.signs 25 0x21402130321042972143213074204210429792a132a0a97491744231a430a13071302130a32032a021a0a370a27071407320) = box27031_13_gram103_run0 :=
  box27031_13_gram103_run0_eq

def box27031_13_gram103 : Tree 12 := .close 25 0x21402130321042972143213074204210429792a132a0a97491744231a430a13071302130a32032a021a0a370a27071407320
private theorem box27031_13_gram103_checked : box27031_13_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram103_run (by decide +kernel)

def box27031_13_gram101 : Tree 12 := .split 4 0x73a0a130a410a310 0 7 (186300274118917) box27031_13_gram102 box27031_13_gram103
private theorem box27031_13_gram101_checked : box27031_13_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram101_run box27031_13_gram101_left_eq box27031_13_gram101_right_eq box27031_13_gram102_checked box27031_13_gram103_checked

def box27031_13_gram99 : Tree 12 := .split 0 0x0 0 10 (-139105357933464) box27031_13_gram100 box27031_13_gram101
private theorem box27031_13_gram99_checked : box27031_13_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram99_run box27031_13_gram99_left_eq box27031_13_gram99_right_eq box27031_13_gram100_checked box27031_13_gram101_checked

private def box27031_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram98_right.bind (run row27031Orientation.signs 9 0x2074704242312140423042a732a0a341a470))).map Grid.toRows)
private def box27031_13_gram104_run0 : Option (Grid 12) := box27031_13_gram104_run0Rows.map Grid.ofRows
private theorem box27031_13_gram104_run0_eq : (box27031_13_gram98_right.bind (run row27031Orientation.signs 9 0x2074704242312140423042a732a0a341a470)) = box27031_13_gram104_run0 := by decide +kernel

private theorem box27031_13_gram104_run : box27031_13_gram98_right.bind (run row27031Orientation.signs 9 0x2074704242312140423042a732a0a341a470) = box27031_13_gram104_run0 :=
  box27031_13_gram104_run0_eq

def box27031_13_gram104 : Tree 12 := .close 9 0x2074704242312140423042a732a0a341a470
private theorem box27031_13_gram104_checked : box27031_13_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram104_run (by decide +kernel)

def box27031_13_gram98 : Tree 12 := .split 8 0x4230213032a0a341a130a320a2707320 4 7 (-73001715535640) box27031_13_gram99 box27031_13_gram104
private theorem box27031_13_gram98_checked : box27031_13_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram98_run box27031_13_gram98_left_eq box27031_13_gram98_right_eq box27031_13_gram99_checked box27031_13_gram104_checked

def box27031_13_gram92 : Tree 12 := .split 1 0xa410 0 7 (163640562402261) box27031_13_gram93 box27031_13_gram98
private theorem box27031_13_gram92_checked : box27031_13_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram90_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram92_run box27031_13_gram92_left_eq box27031_13_gram92_right_eq box27031_13_gram93_checked box27031_13_gram98_checked

def box27031_13_gram90 : Tree 12 := .split 0 0x0 0 10 (-162390233900834) box27031_13_gram91 box27031_13_gram92
private theorem box27031_13_gram90_checked : box27031_13_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram90_run box27031_13_gram90_left_eq box27031_13_gram90_right_eq box27031_13_gram91_checked box27031_13_gram92_checked

def box27031_13_gram56 : Tree 12 := .split 1 0x7320 4 7 (-118321138968951) box27031_13_gram57 box27031_13_gram90
theorem box27031_13_gram56_checked : box27031_13_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram56_run box27031_13_gram56_left_eq box27031_13_gram56_right_eq box27031_13_gram57_checked box27031_13_gram90_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
