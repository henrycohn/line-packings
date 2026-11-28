module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram66_run0 : Option (Grid 12) := box27031_8_gram66_run0Rows.map Grid.ofRows
private theorem box27031_8_gram66_run0_eq : (box27031_8_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram66_run0 := by decide +kernel

private theorem box27031_8_gram66_run : box27031_8_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram66_run0 :=
  box27031_8_gram66_run0_eq

private def box27031_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram66_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box27031_8_gram66_left : Option (Grid 12) := box27031_8_gram66_leftRows.map Grid.ofRows
private theorem box27031_8_gram66_left_eq : splitChild? row27031Orientation.signs box27031_8_gram66_run0 0 0 4 7 (-114671920349500) false = box27031_8_gram66_left := by decide +kernel

private def box27031_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram66_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box27031_8_gram66_right : Option (Grid 12) := box27031_8_gram66_rightRows.map Grid.ofRows
private theorem box27031_8_gram66_right_eq : splitChild? row27031Orientation.signs box27031_8_gram66_run0 0 0 4 7 (-114671920349500) true = box27031_8_gram66_right := by decide +kernel

private def box27031_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram66_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_8_gram67_run0 : Option (Grid 12) := box27031_8_gram67_run0Rows.map Grid.ofRows
private theorem box27031_8_gram67_run0_eq : (box27031_8_gram66_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_8_gram67_run0 := by decide +kernel

private theorem box27031_8_gram67_run : box27031_8_gram66_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_8_gram67_run0 :=
  box27031_8_gram67_run0_eq

private def box27031_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram67_run0 0 0 0 10 (-160014801029819) false).map Grid.toRows)
private def box27031_8_gram67_left : Option (Grid 12) := box27031_8_gram67_leftRows.map Grid.ofRows
private theorem box27031_8_gram67_left_eq : splitChild? row27031Orientation.signs box27031_8_gram67_run0 0 0 0 10 (-160014801029819) false = box27031_8_gram67_left := by decide +kernel

private def box27031_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram67_run0 0 0 0 10 (-160014801029819) true).map Grid.toRows)
private def box27031_8_gram67_right : Option (Grid 12) := box27031_8_gram67_rightRows.map Grid.ofRows
private theorem box27031_8_gram67_right_eq : splitChild? row27031Orientation.signs box27031_8_gram67_run0 0 0 0 10 (-160014801029819) true = box27031_8_gram67_right := by decide +kernel

private def box27031_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram67_left.bind (run row27031Orientation.signs 9 0x42303250a230521050a1a341a130a320a410))).map Grid.toRows)
private def box27031_8_gram68_run0 : Option (Grid 12) := box27031_8_gram68_run0Rows.map Grid.ofRows
private theorem box27031_8_gram68_run0_eq : (box27031_8_gram67_left.bind (run row27031Orientation.signs 9 0x42303250a230521050a1a341a130a320a410)) = box27031_8_gram68_run0 := by decide +kernel

private theorem box27031_8_gram68_run : box27031_8_gram67_left.bind (run row27031Orientation.signs 9 0x42303250a230521050a1a341a130a320a410) = box27031_8_gram68_run0 :=
  box27031_8_gram68_run0_eq

private def box27031_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram68_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram68_left : Option (Grid 12) := box27031_8_gram68_leftRows.map Grid.ofRows
private theorem box27031_8_gram68_left_eq : splitChild? row27031Orientation.signs box27031_8_gram68_run0 0 0 0 7 (160892363325204) false = box27031_8_gram68_left := by decide +kernel

private def box27031_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram68_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram68_right : Option (Grid 12) := box27031_8_gram68_rightRows.map Grid.ofRows
private theorem box27031_8_gram68_right_eq : splitChild? row27031Orientation.signs box27031_8_gram68_run0 0 0 0 7 (160892363325204) true = box27031_8_gram68_right := by decide +kernel

private def box27031_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram68_left.bind (run row27031Orientation.signs 19 0x213032505210213032505210213032505210213032502150521050a1a431a130a320a2702130))).map Grid.toRows)
private def box27031_8_gram69_run0 : Option (Grid 12) := box27031_8_gram69_run0Rows.map Grid.ofRows
private theorem box27031_8_gram69_run0_eq : (box27031_8_gram68_left.bind (run row27031Orientation.signs 19 0x213032505210213032505210213032505210213032502150521050a1a431a130a320a2702130)) = box27031_8_gram69_run0 := by decide +kernel

private theorem box27031_8_gram69_run : box27031_8_gram68_left.bind (run row27031Orientation.signs 19 0x213032505210213032505210213032505210213032502150521050a1a431a130a320a2702130) = box27031_8_gram69_run0 :=
  box27031_8_gram69_run0_eq

private def box27031_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram69_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram69_left : Option (Grid 12) := box27031_8_gram69_leftRows.map Grid.ofRows
private theorem box27031_8_gram69_left_eq : splitChild? row27031Orientation.signs box27031_8_gram69_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram69_left := by decide +kernel

private def box27031_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram69_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram69_right : Option (Grid 12) := box27031_8_gram69_rightRows.map Grid.ofRows
private theorem box27031_8_gram69_right_eq : splitChild? row27031Orientation.signs box27031_8_gram69_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram69_right := by decide +kernel

private def box27031_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140))).map Grid.toRows)
private def box27031_8_gram70_run0 : Option (Grid 12) := box27031_8_gram70_run0Rows.map Grid.ofRows
private theorem box27031_8_gram70_run0_eq : (box27031_8_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140)) = box27031_8_gram70_run0 := by decide +kernel

private theorem box27031_8_gram70_run : box27031_8_gram69_left.bind (run row27031Orientation.signs 3 0x917471947140) = box27031_8_gram70_run0 :=
  box27031_8_gram70_run0_eq

private def box27031_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram70_run0 0 0 0 10 (-183563803665364) false).map Grid.toRows)
private def box27031_8_gram70_left : Option (Grid 12) := box27031_8_gram70_leftRows.map Grid.ofRows
private theorem box27031_8_gram70_left_eq : splitChild? row27031Orientation.signs box27031_8_gram70_run0 0 0 0 10 (-183563803665364) false = box27031_8_gram70_left := by decide +kernel

private def box27031_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram70_run0 0 0 0 10 (-183563803665364) true).map Grid.toRows)
private def box27031_8_gram70_right : Option (Grid 12) := box27031_8_gram70_rightRows.map Grid.ofRows
private theorem box27031_8_gram70_right_eq : splitChild? row27031Orientation.signs box27031_8_gram70_run0 0 0 0 10 (-183563803665364) true = box27031_8_gram70_right := by decide +kernel

private def box27031_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram70_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_8_gram71_run0 : Option (Grid 12) := box27031_8_gram71_run0Rows.map Grid.ofRows
private theorem box27031_8_gram71_run0_eq : (box27031_8_gram70_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_8_gram71_run0 := by decide +kernel

private theorem box27031_8_gram71_run : box27031_8_gram70_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_8_gram71_run0 :=
  box27031_8_gram71_run0_eq

def box27031_8_gram71 : Tree 12 := .close 1 0xa210
private theorem box27031_8_gram71_checked : box27031_8_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram71_run (by decide +kernel)

private def box27031_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram70_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a1a97193414231324021304210321092a7429792a1a9412150213092a791a450a1a971a941a431423173a032a0a130a320a270a230a410a310))).map Grid.toRows)
private def box27031_8_gram72_run0 : Option (Grid 12) := box27031_8_gram72_run0Rows.map Grid.ofRows
private theorem box27031_8_gram72_run0_eq : (box27031_8_gram70_right.bind (run row27031Orientation.signs 32 0x4210429792432143937292a1a97193414231324021304210321092a7429792a1a9412150213092a791a450a1a971a941a431423173a032a0a130a320a270a230a410a310)) = box27031_8_gram72_run0 := by decide +kernel

private def box27031_8_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram72_run0.bind (run row27031Orientation.signs 2 0x42104297))).map Grid.toRows)
private def box27031_8_gram72_run32 : Option (Grid 12) := box27031_8_gram72_run32Rows.map Grid.ofRows
private theorem box27031_8_gram72_run32_eq : (box27031_8_gram72_run0.bind (run row27031Orientation.signs 2 0x42104297)) = box27031_8_gram72_run32 := by decide +kernel

private theorem box27031_8_gram72_run : box27031_8_gram70_right.bind (run row27031Orientation.signs 34 0x4210429792432143937292a1a97193414231324021304210321092a7429792a1a9412150213092a791a450a1a971a941a431423173a032a0a130a320a270a230a410a310) = box27031_8_gram72_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x4210429792432143937292a1a97193414231324021304210321092a7429792a1a9412150213092a791a450a1a971a941a431423173a032a0a130a320a270a230a410a310 box27031_8_gram72_run0_eq (box27031_8_gram72_run32_eq)

def box27031_8_gram72 : Tree 12 := .close 34 0x4210429792432143937292a1a97193414231324021304210321092a7429792a1a9412150213092a791a450a1a971a941a431423173a032a0a130a320a270a230a410a310
private theorem box27031_8_gram72_checked : box27031_8_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram72_run (by decide +kernel)

def box27031_8_gram70 : Tree 12 := .split 3 0x917471947140 0 10 (-183563803665364) box27031_8_gram71 box27031_8_gram72
private theorem box27031_8_gram70_checked : box27031_8_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram70_run box27031_8_gram70_left_eq box27031_8_gram70_right_eq box27031_8_gram71_checked box27031_8_gram72_checked

private def box27031_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram69_right.bind (run row27031Orientation.signs 6 0x4321214042a7423132505210))).map Grid.toRows)
private def box27031_8_gram73_run0 : Option (Grid 12) := box27031_8_gram73_run0Rows.map Grid.ofRows
private theorem box27031_8_gram73_run0_eq : (box27031_8_gram69_right.bind (run row27031Orientation.signs 6 0x4321214042a7423132505210)) = box27031_8_gram73_run0 := by decide +kernel

private theorem box27031_8_gram73_run : box27031_8_gram69_right.bind (run row27031Orientation.signs 6 0x4321214042a7423132505210) = box27031_8_gram73_run0 :=
  box27031_8_gram73_run0_eq

def box27031_8_gram73 : Tree 12 := .close 6 0x4321214042a7423132505210
private theorem box27031_8_gram73_checked : box27031_8_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram73_run (by decide +kernel)

def box27031_8_gram69 : Tree 12 := .split 19 0x213032505210213032505210213032505210213032502150521050a1a431a130a320a2702130 4 7 (-160892363325204) box27031_8_gram70 box27031_8_gram73
private theorem box27031_8_gram69_checked : box27031_8_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram68_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram69_run box27031_8_gram69_left_eq box27031_8_gram69_right_eq box27031_8_gram70_checked box27031_8_gram73_checked

private def box27031_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram68_right.bind (run row27031Orientation.signs 7 0x312032a721a7a270734071307320))).map Grid.toRows)
private def box27031_8_gram74_run0 : Option (Grid 12) := box27031_8_gram74_run0Rows.map Grid.ofRows
private theorem box27031_8_gram74_run0_eq : (box27031_8_gram68_right.bind (run row27031Orientation.signs 7 0x312032a721a7a270734071307320)) = box27031_8_gram74_run0 := by decide +kernel

private theorem box27031_8_gram74_run : box27031_8_gram68_right.bind (run row27031Orientation.signs 7 0x312032a721a7a270734071307320) = box27031_8_gram74_run0 :=
  box27031_8_gram74_run0_eq

def box27031_8_gram74 : Tree 12 := .close 7 0x312032a721a7a270734071307320
private theorem box27031_8_gram74_checked : box27031_8_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram74_run (by decide +kernel)

def box27031_8_gram68 : Tree 12 := .split 9 0x42303250a230521050a1a341a130a320a410 0 7 (160892363325204) box27031_8_gram69 box27031_8_gram74
private theorem box27031_8_gram68_checked : box27031_8_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram68_run box27031_8_gram68_left_eq box27031_8_gram68_right_eq box27031_8_gram69_checked box27031_8_gram74_checked

private theorem box27031_8_gram75_run : box27031_8_gram67_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram67_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram67_right

private def box27031_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram67_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram75_left : Option (Grid 12) := box27031_8_gram75_leftRows.map Grid.ofRows
private theorem box27031_8_gram75_left_eq : splitChild? row27031Orientation.signs box27031_8_gram67_right 0 0 0 7 (160892363325204) false = box27031_8_gram75_left := by decide +kernel

private def box27031_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram67_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram75_right : Option (Grid 12) := box27031_8_gram75_rightRows.map Grid.ofRows
private theorem box27031_8_gram75_right_eq : splitChild? row27031Orientation.signs box27031_8_gram67_right 0 0 0 7 (160892363325204) true = box27031_8_gram75_right := by decide +kernel

private theorem box27031_8_gram76_run : box27031_8_gram75_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram75_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram75_left

private def box27031_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram75_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram76_left : Option (Grid 12) := box27031_8_gram76_leftRows.map Grid.ofRows
private theorem box27031_8_gram76_left_eq : splitChild? row27031Orientation.signs box27031_8_gram75_left 0 0 4 7 (-160892363325204) false = box27031_8_gram76_left := by decide +kernel

private def box27031_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram75_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram76_right : Option (Grid 12) := box27031_8_gram76_rightRows.map Grid.ofRows
private theorem box27031_8_gram76_right_eq : splitChild? row27031Orientation.signs box27031_8_gram75_left 0 0 4 7 (-160892363325204) true = box27031_8_gram76_right := by decide +kernel

private def box27031_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram76_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram77_run0 : Option (Grid 12) := box27031_8_gram77_run0Rows.map Grid.ofRows
private theorem box27031_8_gram77_run0_eq : (box27031_8_gram76_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram77_run0 := by decide +kernel

private theorem box27031_8_gram77_run : box27031_8_gram76_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram77_run0 :=
  box27031_8_gram77_run0_eq

private def box27031_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram77_run0 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram77_left : Option (Grid 12) := box27031_8_gram77_leftRows.map Grid.ofRows
private theorem box27031_8_gram77_left_eq : splitChild? row27031Orientation.signs box27031_8_gram77_run0 0 0 0 10 (-136465798394274) false = box27031_8_gram77_left := by decide +kernel

private def box27031_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram77_run0 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram77_right : Option (Grid 12) := box27031_8_gram77_rightRows.map Grid.ofRows
private theorem box27031_8_gram77_right_eq : splitChild? row27031Orientation.signs box27031_8_gram77_run0 0 0 0 10 (-136465798394274) true = box27031_8_gram77_right := by decide +kernel

private def box27031_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram77_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_8_gram78_run0 : Option (Grid 12) := box27031_8_gram78_run0Rows.map Grid.ofRows
private theorem box27031_8_gram78_run0_eq : (box27031_8_gram77_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_8_gram78_run0 := by decide +kernel

private theorem box27031_8_gram78_run : box27031_8_gram77_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_8_gram78_run0 :=
  box27031_8_gram78_run0_eq

private def box27031_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram78_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram78_left : Option (Grid 12) := box27031_8_gram78_leftRows.map Grid.ofRows
private theorem box27031_8_gram78_left_eq : splitChild? row27031Orientation.signs box27031_8_gram78_run0 0 0 0 7 (137782141837352) false = box27031_8_gram78_left := by decide +kernel

private def box27031_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram78_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram78_right : Option (Grid 12) := box27031_8_gram78_rightRows.map Grid.ofRows
private theorem box27031_8_gram78_right_eq : splitChild? row27031Orientation.signs box27031_8_gram78_run0 0 0 0 7 (137782141837352) true = box27031_8_gram78_right := by decide +kernel

private def box27031_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram78_left.bind (run row27031Orientation.signs 32 0x4210429792a121402130742042103210429791432143937292a1a971934173a032402130429791a492a1a971a341423132a021a0a430a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_8_gram79_run0 : Option (Grid 12) := box27031_8_gram79_run0Rows.map Grid.ofRows
private theorem box27031_8_gram79_run0_eq : (box27031_8_gram78_left.bind (run row27031Orientation.signs 32 0x4210429792a121402130742042103210429791432143937292a1a971934173a032402130429791a492a1a971a341423132a021a0a430a1302130a3204297917432a0a370a2707140)) = box27031_8_gram79_run0 := by decide +kernel

private def box27031_8_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram79_run0.bind (run row27031Orientation.signs 4 0x4210429792a12140))).map Grid.toRows)
private def box27031_8_gram79_run32 : Option (Grid 12) := box27031_8_gram79_run32Rows.map Grid.ofRows
private theorem box27031_8_gram79_run32_eq : (box27031_8_gram79_run0.bind (run row27031Orientation.signs 4 0x4210429792a12140)) = box27031_8_gram79_run32 := by decide +kernel

private theorem box27031_8_gram79_run : box27031_8_gram78_left.bind (run row27031Orientation.signs 36 0x4210429792a121402130742042103210429791432143937292a1a971934173a032402130429791a492a1a971a341423132a021a0a430a1302130a3204297917432a0a370a2707140) = box27031_8_gram79_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0x4210429792a121402130742042103210429791432143937292a1a971934173a032402130429791a492a1a971a341423132a021a0a430a1302130a3204297917432a0a370a2707140 box27031_8_gram79_run0_eq (box27031_8_gram79_run32_eq)

def box27031_8_gram79 : Tree 12 := .close 36 0x4210429792a121402130742042103210429791432143937292a1a971934173a032402130429791a492a1a971a341423132a021a0a430a1302130a3204297917432a0a370a2707140
private theorem box27031_8_gram79_checked : box27031_8_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram79_run (by decide +kernel)

private def box27031_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram78_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320))).map Grid.toRows)
private def box27031_8_gram80_run0 : Option (Grid 12) := box27031_8_gram80_run0Rows.map Grid.ofRows
private theorem box27031_8_gram80_run0_eq : (box27031_8_gram78_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320)) = box27031_8_gram80_run0 := by decide +kernel

private theorem box27031_8_gram80_run : box27031_8_gram78_right.bind (run row27031Orientation.signs 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320) = box27031_8_gram80_run0 :=
  box27031_8_gram80_run0_eq

def box27031_8_gram80 : Tree 12 := .close 19 0x904393419340931091a490a4907292a1a971a430a1302130a3209174a2703270734071407320
private theorem box27031_8_gram80_checked : box27031_8_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram80_run (by decide +kernel)

def box27031_8_gram78 : Tree 12 := .split 1 0xa340 0 7 (137782141837352) box27031_8_gram79 box27031_8_gram80
private theorem box27031_8_gram78_checked : box27031_8_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram78_run box27031_8_gram78_left_eq box27031_8_gram78_right_eq box27031_8_gram79_checked box27031_8_gram80_checked

private def box27031_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram77_right.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_8_gram81_run0 : Option (Grid 12) := box27031_8_gram81_run0Rows.map Grid.ofRows
private theorem box27031_8_gram81_run0_eq : (box27031_8_gram77_right.bind (run row27031Orientation.signs 1 0xa340)) = box27031_8_gram81_run0 := by decide +kernel

private theorem box27031_8_gram81_run : box27031_8_gram77_right.bind (run row27031Orientation.signs 1 0xa340) = box27031_8_gram81_run0 :=
  box27031_8_gram81_run0_eq

private def box27031_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram81_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram81_left : Option (Grid 12) := box27031_8_gram81_leftRows.map Grid.ofRows
private theorem box27031_8_gram81_left_eq : splitChild? row27031Orientation.signs box27031_8_gram81_run0 0 0 0 7 (137782141837352) false = box27031_8_gram81_left := by decide +kernel

private def box27031_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram81_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram81_right : Option (Grid 12) := box27031_8_gram81_rightRows.map Grid.ofRows
private theorem box27031_8_gram81_right_eq : splitChild? row27031Orientation.signs box27031_8_gram81_run0 0 0 0 7 (137782141837352) true = box27031_8_gram81_right := by decide +kernel

private def box27031_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram81_left.bind (run row27031Orientation.signs 11 0x4231429792a12130a97132a0a130a3209174a2707140))).map Grid.toRows)
private def box27031_8_gram82_run0 : Option (Grid 12) := box27031_8_gram82_run0Rows.map Grid.ofRows
private theorem box27031_8_gram82_run0_eq : (box27031_8_gram81_left.bind (run row27031Orientation.signs 11 0x4231429792a12130a97132a0a130a3209174a2707140)) = box27031_8_gram82_run0 := by decide +kernel

private theorem box27031_8_gram82_run : box27031_8_gram81_left.bind (run row27031Orientation.signs 11 0x4231429792a12130a97132a0a130a3209174a2707140) = box27031_8_gram82_run0 :=
  box27031_8_gram82_run0_eq

private def box27031_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram82_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram82_left : Option (Grid 12) := box27031_8_gram82_leftRows.map Grid.ofRows
private theorem box27031_8_gram82_left_eq : splitChild? row27031Orientation.signs box27031_8_gram82_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram82_left := by decide +kernel

private def box27031_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram82_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram82_right : Option (Grid 12) := box27031_8_gram82_rightRows.map Grid.ofRows
private theorem box27031_8_gram82_right_eq : splitChild? row27031Orientation.signs box27031_8_gram82_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram82_right := by decide +kernel

private def box27031_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140))).map Grid.toRows)
private def box27031_8_gram83_run0 : Option (Grid 12) := box27031_8_gram83_run0Rows.map Grid.ofRows
private theorem box27031_8_gram83_run0_eq : (box27031_8_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140)) = box27031_8_gram83_run0 := by decide +kernel

private theorem box27031_8_gram83_run : box27031_8_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140) = box27031_8_gram83_run0 :=
  box27031_8_gram83_run0_eq

def box27031_8_gram83 : Tree 12 := .close 13 0x2140213042104297214392a1a97132404297917492a1a9717140
private theorem box27031_8_gram83_checked : box27031_8_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram83_run (by decide +kernel)

private def box27031_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram82_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140))).map Grid.toRows)
private def box27031_8_gram84_run0 : Option (Grid 12) := box27031_8_gram84_run0Rows.map Grid.ofRows
private theorem box27031_8_gram84_run0_eq : (box27031_8_gram82_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140)) = box27031_8_gram84_run0 := by decide +kernel

private theorem box27031_8_gram84_run : box27031_8_gram82_right.bind (run row27031Orientation.signs 5 0x429792a4a47142707140) = box27031_8_gram84_run0 :=
  box27031_8_gram84_run0_eq

def box27031_8_gram84 : Tree 12 := .close 5 0x429792a4a47142707140
private theorem box27031_8_gram84_checked : box27031_8_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram82_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram84_run (by decide +kernel)

def box27031_8_gram82 : Tree 12 := .split 11 0x4231429792a12130a97132a0a130a3209174a2707140 4 7 (-184002584813056) box27031_8_gram83 box27031_8_gram84
private theorem box27031_8_gram82_checked : box27031_8_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram81_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram82_run box27031_8_gram82_left_eq box27031_8_gram82_right_eq box27031_8_gram83_checked box27031_8_gram84_checked

private def box27031_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram81_right.bind (run row27031Orientation.signs 21 0x21402130421032104297214392a12130429792a1a971423132a0a1302130a3204297917432a0a2707140))).map Grid.toRows)
private def box27031_8_gram85_run0 : Option (Grid 12) := box27031_8_gram85_run0Rows.map Grid.ofRows
private theorem box27031_8_gram85_run0_eq : (box27031_8_gram81_right.bind (run row27031Orientation.signs 21 0x21402130421032104297214392a12130429792a1a971423132a0a1302130a3204297917432a0a2707140)) = box27031_8_gram85_run0 := by decide +kernel

private theorem box27031_8_gram85_run : box27031_8_gram81_right.bind (run row27031Orientation.signs 21 0x21402130421032104297214392a12130429792a1a971423132a0a1302130a3204297917432a0a2707140) = box27031_8_gram85_run0 :=
  box27031_8_gram85_run0_eq

def box27031_8_gram85 : Tree 12 := .close 21 0x21402130421032104297214392a12130429792a1a971423132a0a1302130a3204297917432a0a2707140
private theorem box27031_8_gram85_checked : box27031_8_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram81_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram85_run (by decide +kernel)

def box27031_8_gram81 : Tree 12 := .split 1 0xa340 0 7 (137782141837352) box27031_8_gram82 box27031_8_gram85
private theorem box27031_8_gram81_checked : box27031_8_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram77_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram81_run box27031_8_gram81_left_eq box27031_8_gram81_right_eq box27031_8_gram82_checked box27031_8_gram85_checked

def box27031_8_gram77 : Tree 12 := .split 2 0xa4977194 0 10 (-136465798394274) box27031_8_gram78 box27031_8_gram81
private theorem box27031_8_gram77_checked : box27031_8_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram77_run box27031_8_gram77_left_eq box27031_8_gram77_right_eq box27031_8_gram78_checked box27031_8_gram81_checked

private theorem box27031_8_gram86_run : box27031_8_gram76_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram76_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram76_right

private def box27031_8_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram76_right 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram86_left : Option (Grid 12) := box27031_8_gram86_leftRows.map Grid.ofRows
private theorem box27031_8_gram86_left_eq : splitChild? row27031Orientation.signs box27031_8_gram76_right 0 0 0 10 (-136465798394274) false = box27031_8_gram86_left := by decide +kernel

private def box27031_8_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram76_right 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram86_right : Option (Grid 12) := box27031_8_gram86_rightRows.map Grid.ofRows
private theorem box27031_8_gram86_right_eq : splitChild? row27031Orientation.signs box27031_8_gram76_right 0 0 0 10 (-136465798394274) true = box27031_8_gram86_right := by decide +kernel

private def box27031_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram86_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310))).map Grid.toRows)
private def box27031_8_gram87_run0 : Option (Grid 12) := box27031_8_gram87_run0Rows.map Grid.ofRows
private theorem box27031_8_gram87_run0_eq : (box27031_8_gram86_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310)) = box27031_8_gram87_run0 := by decide +kernel

private theorem box27031_8_gram87_run : box27031_8_gram86_left.bind (run row27031Orientation.signs 12 0x4231213073a032a04230a130a32032a0a270a230a410a310) = box27031_8_gram87_run0 :=
  box27031_8_gram87_run0_eq

private def box27031_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram87_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram87_left : Option (Grid 12) := box27031_8_gram87_leftRows.map Grid.ofRows
private theorem box27031_8_gram87_left_eq : splitChild? row27031Orientation.signs box27031_8_gram87_run0 0 0 0 7 (137782141837352) false = box27031_8_gram87_left := by decide +kernel

private def box27031_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram87_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram87_right : Option (Grid 12) := box27031_8_gram87_rightRows.map Grid.ofRows
private theorem box27031_8_gram87_right_eq : splitChild? row27031Orientation.signs box27031_8_gram87_run0 0 0 0 7 (137782141837352) true = box27031_8_gram87_right := by decide +kernel

private def box27031_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_8_gram88_run0 : Option (Grid 12) := box27031_8_gram88_run0Rows.map Grid.ofRows
private theorem box27031_8_gram88_run0_eq : (box27031_8_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_8_gram88_run0 := by decide +kernel

private theorem box27031_8_gram88_run : box27031_8_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_8_gram88_run0 :=
  box27031_8_gram88_run0_eq

def box27031_8_gram88 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_8_gram88_checked : box27031_8_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram87_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram88_run (by decide +kernel)

private def box27031_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram87_right.bind (run row27031Orientation.signs 16 0x429792a492a1a97142a0a430a1307130a320917473a0a2704270714071307320))).map Grid.toRows)
private def box27031_8_gram89_run0 : Option (Grid 12) := box27031_8_gram89_run0Rows.map Grid.ofRows
private theorem box27031_8_gram89_run0_eq : (box27031_8_gram87_right.bind (run row27031Orientation.signs 16 0x429792a492a1a97142a0a430a1307130a320917473a0a2704270714071307320)) = box27031_8_gram89_run0 := by decide +kernel

private theorem box27031_8_gram89_run : box27031_8_gram87_right.bind (run row27031Orientation.signs 16 0x429792a492a1a97142a0a430a1307130a320917473a0a2704270714071307320) = box27031_8_gram89_run0 :=
  box27031_8_gram89_run0_eq

def box27031_8_gram89 : Tree 12 := .close 16 0x429792a492a1a97142a0a430a1307130a320917473a0a2704270714071307320
private theorem box27031_8_gram89_checked : box27031_8_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram89_run (by decide +kernel)

def box27031_8_gram87 : Tree 12 := .split 12 0x4231213073a032a04230a130a32032a0a270a230a410a310 0 7 (137782141837352) box27031_8_gram88 box27031_8_gram89
private theorem box27031_8_gram87_checked : box27031_8_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram86_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram87_run box27031_8_gram87_left_eq box27031_8_gram87_right_eq box27031_8_gram88_checked box27031_8_gram89_checked

private def box27031_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram86_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310))).map Grid.toRows)
private def box27031_8_gram90_run0 : Option (Grid 12) := box27031_8_gram90_run0Rows.map Grid.ofRows
private theorem box27031_8_gram90_run0_eq : (box27031_8_gram86_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310)) = box27031_8_gram90_run0 := by decide +kernel

private theorem box27031_8_gram90_run : box27031_8_gram86_right.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a410a310) = box27031_8_gram90_run0 :=
  box27031_8_gram90_run0_eq

private def box27031_8_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram90_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram90_left : Option (Grid 12) := box27031_8_gram90_leftRows.map Grid.ofRows
private theorem box27031_8_gram90_left_eq : splitChild? row27031Orientation.signs box27031_8_gram90_run0 0 0 0 7 (137782141837352) false = box27031_8_gram90_left := by decide +kernel

private def box27031_8_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram90_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram90_right : Option (Grid 12) := box27031_8_gram90_rightRows.map Grid.ofRows
private theorem box27031_8_gram90_right_eq : splitChild? row27031Orientation.signs box27031_8_gram90_run0 0 0 0 7 (137782141837352) true = box27031_8_gram90_right := by decide +kernel

private def box27031_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram90_left.bind (run row27031Orientation.signs 10 0x9174a13071302130a32073a032a0a370a2707140))).map Grid.toRows)
private def box27031_8_gram91_run0 : Option (Grid 12) := box27031_8_gram91_run0Rows.map Grid.ofRows
private theorem box27031_8_gram91_run0_eq : (box27031_8_gram90_left.bind (run row27031Orientation.signs 10 0x9174a13071302130a32073a032a0a370a2707140)) = box27031_8_gram91_run0 := by decide +kernel

private theorem box27031_8_gram91_run : box27031_8_gram90_left.bind (run row27031Orientation.signs 10 0x9174a13071302130a32073a032a0a370a2707140) = box27031_8_gram91_run0 :=
  box27031_8_gram91_run0_eq

private def box27031_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram91_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram91_left : Option (Grid 12) := box27031_8_gram91_leftRows.map Grid.ofRows
private theorem box27031_8_gram91_left_eq : splitChild? row27031Orientation.signs box27031_8_gram91_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram91_left := by decide +kernel

private def box27031_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram91_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram91_right : Option (Grid 12) := box27031_8_gram91_rightRows.map Grid.ofRows
private theorem box27031_8_gram91_right_eq : splitChild? row27031Orientation.signs box27031_8_gram91_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram91_right := by decide +kernel

private def box27031_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram91_left.bind (run row27031Orientation.signs 16 0x209492749074907292a1a971a13071304297917492a1a971a370427073407140))).map Grid.toRows)
private def box27031_8_gram92_run0 : Option (Grid 12) := box27031_8_gram92_run0Rows.map Grid.ofRows
private theorem box27031_8_gram92_run0_eq : (box27031_8_gram91_left.bind (run row27031Orientation.signs 16 0x209492749074907292a1a971a13071304297917492a1a971a370427073407140)) = box27031_8_gram92_run0 := by decide +kernel

private theorem box27031_8_gram92_run : box27031_8_gram91_left.bind (run row27031Orientation.signs 16 0x209492749074907292a1a971a13071304297917492a1a971a370427073407140) = box27031_8_gram92_run0 :=
  box27031_8_gram92_run0_eq

def box27031_8_gram92 : Tree 12 := .close 16 0x209492749074907292a1a971a13071304297917492a1a971a370427073407140
private theorem box27031_8_gram92_checked : box27031_8_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram92_run (by decide +kernel)

private def box27031_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_8_gram93_run0 : Option (Grid 12) := box27031_8_gram93_run0Rows.map Grid.ofRows
private theorem box27031_8_gram93_run0_eq : (box27031_8_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_8_gram93_run0 := by decide +kernel

private theorem box27031_8_gram93_run : box27031_8_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_8_gram93_run0 :=
  box27031_8_gram93_run0_eq

def box27031_8_gram93 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_8_gram93_checked : box27031_8_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram93_run (by decide +kernel)

def box27031_8_gram91 : Tree 12 := .split 10 0x9174a13071302130a32073a032a0a370a2707140 4 7 (-137782141837352) box27031_8_gram92 box27031_8_gram93
private theorem box27031_8_gram91_checked : box27031_8_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram90_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram91_run box27031_8_gram91_left_eq box27031_8_gram91_right_eq box27031_8_gram92_checked box27031_8_gram93_checked

private def box27031_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram90_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320))).map Grid.toRows)
private def box27031_8_gram94_run0 : Option (Grid 12) := box27031_8_gram94_run0Rows.map Grid.ofRows
private theorem box27031_8_gram94_run0_eq : (box27031_8_gram90_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320)) = box27031_8_gram94_run0 := by decide +kernel

private theorem box27031_8_gram94_run : box27031_8_gram90_right.bind (run row27031Orientation.signs 11 0x2130917432a0a430a1307130a320a270734071407320) = box27031_8_gram94_run0 :=
  box27031_8_gram94_run0_eq

private def box27031_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram94_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram94_left : Option (Grid 12) := box27031_8_gram94_leftRows.map Grid.ofRows
private theorem box27031_8_gram94_left_eq : splitChild? row27031Orientation.signs box27031_8_gram94_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram94_left := by decide +kernel

private def box27031_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram94_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram94_right : Option (Grid 12) := box27031_8_gram94_rightRows.map Grid.ofRows
private theorem box27031_8_gram94_right_eq : splitChild? row27031Orientation.signs box27031_8_gram94_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram94_right := by decide +kernel

private def box27031_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram94_left.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140))).map Grid.toRows)
private def box27031_8_gram95_run0 : Option (Grid 12) := box27031_8_gram95_run0Rows.map Grid.ofRows
private theorem box27031_8_gram95_run0_eq : (box27031_8_gram94_left.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140)) = box27031_8_gram95_run0 := by decide +kernel

private theorem box27031_8_gram95_run : box27031_8_gram94_left.bind (run row27031Orientation.signs 6 0x7240429792a1a97142707140) = box27031_8_gram95_run0 :=
  box27031_8_gram95_run0_eq

def box27031_8_gram95 : Tree 12 := .close 6 0x7240429792a1a97142707140
private theorem box27031_8_gram95_checked : box27031_8_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram95_run (by decide +kernel)

private def box27031_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram94_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140))).map Grid.toRows)
private def box27031_8_gram96_run0 : Option (Grid 12) := box27031_8_gram96_run0Rows.map Grid.ofRows
private theorem box27031_8_gram96_run0_eq : (box27031_8_gram94_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140)) = box27031_8_gram96_run0 := by decide +kernel

private theorem box27031_8_gram96_run : box27031_8_gram94_right.bind (run row27031Orientation.signs 7 0xa094a974907292a1a971a4707140) = box27031_8_gram96_run0 :=
  box27031_8_gram96_run0_eq

def box27031_8_gram96 : Tree 12 := .close 7 0xa094a974907292a1a971a4707140
private theorem box27031_8_gram96_checked : box27031_8_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram94_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram96_run (by decide +kernel)

def box27031_8_gram94 : Tree 12 := .split 11 0x2130917432a0a430a1307130a320a270734071407320 4 7 (-137782141837352) box27031_8_gram95 box27031_8_gram96
private theorem box27031_8_gram94_checked : box27031_8_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram90_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram94_run box27031_8_gram94_left_eq box27031_8_gram94_right_eq box27031_8_gram95_checked box27031_8_gram96_checked

def box27031_8_gram90 : Tree 12 := .split 7 0x42314230213032a0a270a410a310 0 7 (137782141837352) box27031_8_gram91 box27031_8_gram94
private theorem box27031_8_gram90_checked : box27031_8_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram90_run box27031_8_gram90_left_eq box27031_8_gram90_right_eq box27031_8_gram91_checked box27031_8_gram94_checked

def box27031_8_gram86 : Tree 12 := .split 0 0x0 0 10 (-136465798394274) box27031_8_gram87 box27031_8_gram90
private theorem box27031_8_gram86_checked : box27031_8_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram86_run box27031_8_gram86_left_eq box27031_8_gram86_right_eq box27031_8_gram87_checked box27031_8_gram90_checked

def box27031_8_gram76 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram77 box27031_8_gram86
private theorem box27031_8_gram76_checked : box27031_8_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram76_run box27031_8_gram76_left_eq box27031_8_gram76_right_eq box27031_8_gram77_checked box27031_8_gram86_checked

private def box27031_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram75_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram97_run0 : Option (Grid 12) := box27031_8_gram97_run0Rows.map Grid.ofRows
private theorem box27031_8_gram97_run0_eq : (box27031_8_gram75_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram97_run0 := by decide +kernel

private theorem box27031_8_gram97_run : box27031_8_gram75_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram97_run0 :=
  box27031_8_gram97_run0_eq

private def box27031_8_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram97_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram97_left : Option (Grid 12) := box27031_8_gram97_leftRows.map Grid.ofRows
private theorem box27031_8_gram97_left_eq : splitChild? row27031Orientation.signs box27031_8_gram97_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram97_left := by decide +kernel

private def box27031_8_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram97_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram97_right : Option (Grid 12) := box27031_8_gram97_rightRows.map Grid.ofRows
private theorem box27031_8_gram97_right_eq : splitChild? row27031Orientation.signs box27031_8_gram97_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram97_right := by decide +kernel

private def box27031_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram97_left.bind (run row27031Orientation.signs 26 0x2140213042103210429721979174427392a1a9717431a13071302130a320917470327431a2703270734071307194703232707340))).map Grid.toRows)
private def box27031_8_gram98_run0 : Option (Grid 12) := box27031_8_gram98_run0Rows.map Grid.ofRows
private theorem box27031_8_gram98_run0_eq : (box27031_8_gram97_left.bind (run row27031Orientation.signs 26 0x2140213042103210429721979174427392a1a9717431a13071302130a320917470327431a2703270734071307194703232707340)) = box27031_8_gram98_run0 := by decide +kernel

private theorem box27031_8_gram98_run : box27031_8_gram97_left.bind (run row27031Orientation.signs 26 0x2140213042103210429721979174427392a1a9717431a13071302130a320917470327431a2703270734071307194703232707340) = box27031_8_gram98_run0 :=
  box27031_8_gram98_run0_eq

def box27031_8_gram98 : Tree 12 := .close 26 0x2140213042103210429721979174427392a1a9717431a13071302130a320917470327431a2703270734071307194703232707340
private theorem box27031_8_gram98_checked : box27031_8_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram97_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram98_run (by decide +kernel)

private def box27031_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram97_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_8_gram99_run0 : Option (Grid 12) := box27031_8_gram99_run0Rows.map Grid.ofRows
private theorem box27031_8_gram99_run0_eq : (box27031_8_gram97_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_8_gram99_run0 := by decide +kernel

private theorem box27031_8_gram99_run : box27031_8_gram97_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_8_gram99_run0 :=
  box27031_8_gram99_run0_eq

private def box27031_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram99_run0 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram99_left : Option (Grid 12) := box27031_8_gram99_leftRows.map Grid.ofRows
private theorem box27031_8_gram99_left_eq : splitChild? row27031Orientation.signs box27031_8_gram99_run0 0 0 0 10 (-136465798394274) false = box27031_8_gram99_left := by decide +kernel

private def box27031_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram99_run0 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram99_right : Option (Grid 12) := box27031_8_gram99_rightRows.map Grid.ofRows
private theorem box27031_8_gram99_right_eq : splitChild? row27031Orientation.signs box27031_8_gram99_run0 0 0 0 10 (-136465798394274) true = box27031_8_gram99_right := by decide +kernel

private def box27031_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram99_left.bind (run row27031Orientation.signs 30 0x3120214042104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a230a410a310))).map Grid.toRows)
private def box27031_8_gram100_run0 : Option (Grid 12) := box27031_8_gram100_run0Rows.map Grid.ofRows
private theorem box27031_8_gram100_run0_eq : (box27031_8_gram99_left.bind (run row27031Orientation.signs 30 0x3120214042104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a230a410a310)) = box27031_8_gram100_run0 := by decide +kernel

private theorem box27031_8_gram100_run : box27031_8_gram99_left.bind (run row27031Orientation.signs 30 0x3120214042104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a230a410a310) = box27031_8_gram100_run0 :=
  box27031_8_gram100_run0_eq

def box27031_8_gram100 : Tree 12 := .close 30 0x3120214042104297214392a132402130429792a142313240213042313240429792a142312130a97432a0a4304230a130a32032a0a270a230a410a310
private theorem box27031_8_gram100_checked : box27031_8_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram100_run (by decide +kernel)

private def box27031_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram99_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310))).map Grid.toRows)
private def box27031_8_gram101_run0 : Option (Grid 12) := box27031_8_gram101_run0Rows.map Grid.ofRows
private theorem box27031_8_gram101_run0_eq : (box27031_8_gram99_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310)) = box27031_8_gram101_run0 := by decide +kernel

private theorem box27031_8_gram101_run : box27031_8_gram99_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310) = box27031_8_gram101_run0 :=
  box27031_8_gram101_run0_eq

private def box27031_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram101_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram101_left : Option (Grid 12) := box27031_8_gram101_leftRows.map Grid.ofRows
private theorem box27031_8_gram101_left_eq : splitChild? row27031Orientation.signs box27031_8_gram101_run0 0 0 0 7 (184002584813056) false = box27031_8_gram101_left := by decide +kernel

private def box27031_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram101_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram101_right : Option (Grid 12) := box27031_8_gram101_rightRows.map Grid.ofRows
private theorem box27031_8_gram101_right_eq : splitChild? row27031Orientation.signs box27031_8_gram101_run0 0 0 0 7 (184002584813056) true = box27031_8_gram101_right := by decide +kernel

private def box27031_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram101_left.bind (run row27031Orientation.signs 9 0x4231a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_8_gram102_run0 : Option (Grid 12) := box27031_8_gram102_run0Rows.map Grid.ofRows
private theorem box27031_8_gram102_run0_eq : (box27031_8_gram101_left.bind (run row27031Orientation.signs 9 0x4231a1302130a320917432a0a370a2707140)) = box27031_8_gram102_run0 := by decide +kernel

private theorem box27031_8_gram102_run : box27031_8_gram101_left.bind (run row27031Orientation.signs 9 0x4231a1302130a320917432a0a370a2707140) = box27031_8_gram102_run0 :=
  box27031_8_gram102_run0_eq

private def box27031_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram102_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram102_left : Option (Grid 12) := box27031_8_gram102_leftRows.map Grid.ofRows
private theorem box27031_8_gram102_left_eq : splitChild? row27031Orientation.signs box27031_8_gram102_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram102_left := by decide +kernel

private def box27031_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram102_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram102_right : Option (Grid 12) := box27031_8_gram102_rightRows.map Grid.ofRows
private theorem box27031_8_gram102_right_eq : splitChild? row27031Orientation.signs box27031_8_gram102_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram102_right := by decide +kernel

private def box27031_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_8_gram103_run0 : Option (Grid 12) := box27031_8_gram103_run0Rows.map Grid.ofRows
private theorem box27031_8_gram103_run0_eq : (box27031_8_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_8_gram103_run0 := by decide +kernel

private theorem box27031_8_gram103_run : box27031_8_gram102_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_8_gram103_run0 :=
  box27031_8_gram103_run0_eq

def box27031_8_gram103 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_8_gram103_checked : box27031_8_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram102_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram103_run (by decide +kernel)

private def box27031_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram102_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140))).map Grid.toRows)
private def box27031_8_gram104_run0 : Option (Grid 12) := box27031_8_gram104_run0Rows.map Grid.ofRows
private theorem box27031_8_gram104_run0_eq : (box27031_8_gram102_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140)) = box27031_8_gram104_run0 := by decide +kernel

private theorem box27031_8_gram104_run : box27031_8_gram102_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140) = box27031_8_gram104_run0 :=
  box27031_8_gram104_run0_eq

def box27031_8_gram104 : Tree 12 := .close 5 0x429792a1a97142707140
private theorem box27031_8_gram104_checked : box27031_8_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram102_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram104_run (by decide +kernel)

def box27031_8_gram102 : Tree 12 := .split 9 0x4231a1302130a320917432a0a370a2707140 4 7 (-137782141837352) box27031_8_gram103 box27031_8_gram104
private theorem box27031_8_gram102_checked : box27031_8_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram101_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram102_run box27031_8_gram102_left_eq box27031_8_gram102_right_eq box27031_8_gram103_checked box27031_8_gram104_checked

private def box27031_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram101_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a1302130a3209174a2703270734071307320))).map Grid.toRows)
private def box27031_8_gram105_run0 : Option (Grid 12) := box27031_8_gram105_run0Rows.map Grid.ofRows
private theorem box27031_8_gram105_run0_eq : (box27031_8_gram101_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a1302130a3209174a2703270734071307320)) = box27031_8_gram105_run0 := by decide +kernel

private theorem box27031_8_gram105_run : box27031_8_gram101_right.bind (run row27031Orientation.signs 17 0x432121402130429792a1a971423132a0a1302130a3209174a2703270734071307320) = box27031_8_gram105_run0 :=
  box27031_8_gram105_run0_eq

def box27031_8_gram105 : Tree 12 := .close 17 0x432121402130429792a1a971423132a0a1302130a3209174a2703270734071307320
private theorem box27031_8_gram105_checked : box27031_8_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram101_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram105_run (by decide +kernel)

def box27031_8_gram101 : Tree 12 := .split 4 0x427332a0a270a310 0 7 (184002584813056) box27031_8_gram102 box27031_8_gram105
private theorem box27031_8_gram101_checked : box27031_8_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram101_run box27031_8_gram101_left_eq box27031_8_gram101_right_eq box27031_8_gram102_checked box27031_8_gram105_checked

def box27031_8_gram99 : Tree 12 := .split 2 0x91747140 0 10 (-136465798394274) box27031_8_gram100 box27031_8_gram101
private theorem box27031_8_gram99_checked : box27031_8_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram97_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram99_run box27031_8_gram99_left_eq box27031_8_gram99_right_eq box27031_8_gram100_checked box27031_8_gram101_checked

def box27031_8_gram97 : Tree 12 := .split 1 0x7320 4 7 (-160892363325204) box27031_8_gram98 box27031_8_gram99
private theorem box27031_8_gram97_checked : box27031_8_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram97_run box27031_8_gram97_left_eq box27031_8_gram97_right_eq box27031_8_gram98_checked box27031_8_gram99_checked

def box27031_8_gram75 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box27031_8_gram76 box27031_8_gram97
private theorem box27031_8_gram75_checked : box27031_8_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram75_run box27031_8_gram75_left_eq box27031_8_gram75_right_eq box27031_8_gram76_checked box27031_8_gram97_checked

def box27031_8_gram67 : Tree 12 := .split 1 0x7194 0 10 (-160014801029819) box27031_8_gram68 box27031_8_gram75
private theorem box27031_8_gram67_checked : box27031_8_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram66_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram67_run box27031_8_gram67_left_eq box27031_8_gram67_right_eq box27031_8_gram68_checked box27031_8_gram75_checked

private theorem box27031_8_gram106_run : box27031_8_gram66_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram66_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram66_right

private def box27031_8_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram66_right 0 0 0 10 (-160014801029819) false).map Grid.toRows)
private def box27031_8_gram106_left : Option (Grid 12) := box27031_8_gram106_leftRows.map Grid.ofRows
private theorem box27031_8_gram106_left_eq : splitChild? row27031Orientation.signs box27031_8_gram66_right 0 0 0 10 (-160014801029819) false = box27031_8_gram106_left := by decide +kernel

private def box27031_8_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram66_right 0 0 0 10 (-160014801029819) true).map Grid.toRows)
private def box27031_8_gram106_right : Option (Grid 12) := box27031_8_gram106_rightRows.map Grid.ofRows
private theorem box27031_8_gram106_right_eq : splitChild? row27031Orientation.signs box27031_8_gram66_right 0 0 0 10 (-160014801029819) true = box27031_8_gram106_right := by decide +kernel

private def box27031_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram106_left.bind (run row27031Orientation.signs 23 0x423132505210213032505210213032505210213042513250521021303250a2305410521050a1a341a130a320a410))).map Grid.toRows)
private def box27031_8_gram107_run0 : Option (Grid 12) := box27031_8_gram107_run0Rows.map Grid.ofRows
private theorem box27031_8_gram107_run0_eq : (box27031_8_gram106_left.bind (run row27031Orientation.signs 23 0x423132505210213032505210213032505210213042513250521021303250a2305410521050a1a341a130a320a410)) = box27031_8_gram107_run0 := by decide +kernel

private theorem box27031_8_gram107_run : box27031_8_gram106_left.bind (run row27031Orientation.signs 23 0x423132505210213032505210213032505210213042513250521021303250a2305410521050a1a341a130a320a410) = box27031_8_gram107_run0 :=
  box27031_8_gram107_run0_eq

private def box27031_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram107_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram107_left : Option (Grid 12) := box27031_8_gram107_leftRows.map Grid.ofRows
private theorem box27031_8_gram107_left_eq : splitChild? row27031Orientation.signs box27031_8_gram107_run0 0 0 0 7 (160892363325204) false = box27031_8_gram107_left := by decide +kernel

private def box27031_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram107_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram107_right : Option (Grid 12) := box27031_8_gram107_rightRows.map Grid.ofRows
private theorem box27031_8_gram107_right_eq : splitChild? row27031Orientation.signs box27031_8_gram107_run0 0 0 0 7 (160892363325204) true = box27031_8_gram107_right := by decide +kernel

private def box27031_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram107_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270))).map Grid.toRows)
private def box27031_8_gram108_run0 : Option (Grid 12) := box27031_8_gram108_run0Rows.map Grid.ofRows
private theorem box27031_8_gram108_run0_eq : (box27031_8_gram107_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270)) = box27031_8_gram108_run0 := by decide +kernel

private theorem box27031_8_gram108_run : box27031_8_gram107_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270) = box27031_8_gram108_run0 :=
  box27031_8_gram108_run0_eq

def box27031_8_gram108 : Tree 12 := .close 7 0x742042a7a431a130a320a2704270
private theorem box27031_8_gram108_checked : box27031_8_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram108_run (by decide +kernel)

private def box27031_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram107_right.bind (run row27031Orientation.signs 6 0x532032a7a37273a0a3707320))).map Grid.toRows)
private def box27031_8_gram109_run0 : Option (Grid 12) := box27031_8_gram109_run0Rows.map Grid.ofRows
private theorem box27031_8_gram109_run0_eq : (box27031_8_gram107_right.bind (run row27031Orientation.signs 6 0x532032a7a37273a0a3707320)) = box27031_8_gram109_run0 := by decide +kernel

private theorem box27031_8_gram109_run : box27031_8_gram107_right.bind (run row27031Orientation.signs 6 0x532032a7a37273a0a3707320) = box27031_8_gram109_run0 :=
  box27031_8_gram109_run0_eq

def box27031_8_gram109 : Tree 12 := .close 6 0x532032a7a37273a0a3707320
private theorem box27031_8_gram109_checked : box27031_8_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram109_run (by decide +kernel)

def box27031_8_gram107 : Tree 12 := .split 23 0x423132505210213032505210213032505210213042513250521021303250a2305410521050a1a341a130a320a410 0 7 (160892363325204) box27031_8_gram108 box27031_8_gram109
private theorem box27031_8_gram107_checked : box27031_8_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram106_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram107_run box27031_8_gram107_left_eq box27031_8_gram107_right_eq box27031_8_gram108_checked box27031_8_gram109_checked

private def box27031_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram106_right.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_8_gram110_run0 : Option (Grid 12) := box27031_8_gram110_run0Rows.map Grid.ofRows
private theorem box27031_8_gram110_run0_eq : (box27031_8_gram106_right.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_8_gram110_run0 := by decide +kernel

private theorem box27031_8_gram110_run : box27031_8_gram106_right.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_8_gram110_run0 :=
  box27031_8_gram110_run0_eq

private def box27031_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram110_run0 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram110_left : Option (Grid 12) := box27031_8_gram110_leftRows.map Grid.ofRows
private theorem box27031_8_gram110_left_eq : splitChild? row27031Orientation.signs box27031_8_gram110_run0 0 0 0 7 (160892363325204) false = box27031_8_gram110_left := by decide +kernel

private def box27031_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram110_run0 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram110_right : Option (Grid 12) := box27031_8_gram110_rightRows.map Grid.ofRows
private theorem box27031_8_gram110_right_eq : splitChild? row27031Orientation.signs box27031_8_gram110_run0 0 0 0 7 (160892363325204) true = box27031_8_gram110_right := by decide +kernel

private def box27031_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram110_left.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_8_gram111_run0 : Option (Grid 12) := box27031_8_gram111_run0Rows.map Grid.ofRows
private theorem box27031_8_gram111_run0_eq : (box27031_8_gram110_left.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_8_gram111_run0 := by decide +kernel

private theorem box27031_8_gram111_run : box27031_8_gram110_left.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_8_gram111_run0 :=
  box27031_8_gram111_run0_eq

private def box27031_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram111_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram111_left : Option (Grid 12) := box27031_8_gram111_leftRows.map Grid.ofRows
private theorem box27031_8_gram111_left_eq : splitChild? row27031Orientation.signs box27031_8_gram111_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram111_left := by decide +kernel

private def box27031_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram111_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram111_right : Option (Grid 12) := box27031_8_gram111_rightRows.map Grid.ofRows
private theorem box27031_8_gram111_right_eq : splitChild? row27031Orientation.signs box27031_8_gram111_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram111_right := by decide +kernel

private theorem box27031_8_gram112_run : box27031_8_gram111_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram111_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram111_left

private def box27031_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram111_left 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram112_left : Option (Grid 12) := box27031_8_gram112_leftRows.map Grid.ofRows
private theorem box27031_8_gram112_left_eq : splitChild? row27031Orientation.signs box27031_8_gram111_left 0 0 0 10 (-136465798394274) false = box27031_8_gram112_left := by decide +kernel

private def box27031_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram111_left 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram112_right : Option (Grid 12) := box27031_8_gram112_rightRows.map Grid.ofRows
private theorem box27031_8_gram112_right_eq : splitChild? row27031Orientation.signs box27031_8_gram111_left 0 0 0 10 (-136465798394274) true = box27031_8_gram112_right := by decide +kernel

private def box27031_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram112_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310))).map Grid.toRows)
private def box27031_8_gram113_run0 : Option (Grid 12) := box27031_8_gram113_run0Rows.map Grid.ofRows
private theorem box27031_8_gram113_run0_eq : (box27031_8_gram112_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310)) = box27031_8_gram113_run0 := by decide +kernel

private theorem box27031_8_gram113_run : box27031_8_gram112_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310) = box27031_8_gram113_run0 :=
  box27031_8_gram113_run0_eq

def box27031_8_gram113 : Tree 12 := .close 11 0x432142704230213042a732a0a470a430a230a320a310
private theorem box27031_8_gram113_checked : box27031_8_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram112_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram113_run (by decide +kernel)

private def box27031_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram112_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470))).map Grid.toRows)
private def box27031_8_gram114_run0 : Option (Grid 12) := box27031_8_gram114_run0Rows.map Grid.ofRows
private theorem box27031_8_gram114_run0_eq : (box27031_8_gram112_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470)) = box27031_8_gram114_run0 := by decide +kernel

private theorem box27031_8_gram114_run : box27031_8_gram112_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470) = box27031_8_gram114_run0 :=
  box27031_8_gram114_run0_eq

def box27031_8_gram114 : Tree 12 := .close 9 0x7042423132a0a3404230213042a732a0a470
private theorem box27031_8_gram114_checked : box27031_8_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram112_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram114_run (by decide +kernel)

def box27031_8_gram112 : Tree 12 := .split 0 0x0 0 10 (-136465798394274) box27031_8_gram113 box27031_8_gram114
private theorem box27031_8_gram112_checked : box27031_8_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram111_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram112_run box27031_8_gram112_left_eq box27031_8_gram112_right_eq box27031_8_gram113_checked box27031_8_gram114_checked

private def box27031_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram111_right.bind (run row27031Orientation.signs 12 0x3241423132a042702140213042a7a230742042a7a341a470))).map Grid.toRows)
private def box27031_8_gram115_run0 : Option (Grid 12) := box27031_8_gram115_run0Rows.map Grid.ofRows
private theorem box27031_8_gram115_run0_eq : (box27031_8_gram111_right.bind (run row27031Orientation.signs 12 0x3241423132a042702140213042a7a230742042a7a341a470)) = box27031_8_gram115_run0 := by decide +kernel

private theorem box27031_8_gram115_run : box27031_8_gram111_right.bind (run row27031Orientation.signs 12 0x3241423132a042702140213042a7a230742042a7a341a470) = box27031_8_gram115_run0 :=
  box27031_8_gram115_run0_eq

def box27031_8_gram115 : Tree 12 := .close 12 0x3241423132a042702140213042a7a230742042a7a341a470
private theorem box27031_8_gram115_checked : box27031_8_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram111_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram115_run (by decide +kernel)

def box27031_8_gram111 : Tree 12 := .split 3 0x423032a0a270 4 7 (-68451477373796) box27031_8_gram112 box27031_8_gram115
private theorem box27031_8_gram111_checked : box27031_8_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram110_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram111_run box27031_8_gram111_left_eq box27031_8_gram111_right_eq box27031_8_gram112_checked box27031_8_gram115_checked

private def box27031_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320))).map Grid.toRows)
private def box27031_8_gram116_run0 : Option (Grid 12) := box27031_8_gram116_run0Rows.map Grid.ofRows
private theorem box27031_8_gram116_run0_eq : (box27031_8_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320)) = box27031_8_gram116_run0 := by decide +kernel

private theorem box27031_8_gram116_run : box27031_8_gram110_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320) = box27031_8_gram116_run0 :=
  box27031_8_gram116_run0_eq

private def box27031_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram116_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram116_left : Option (Grid 12) := box27031_8_gram116_leftRows.map Grid.ofRows
private theorem box27031_8_gram116_left_eq : splitChild? row27031Orientation.signs box27031_8_gram116_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram116_left := by decide +kernel

private def box27031_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram116_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram116_right : Option (Grid 12) := box27031_8_gram116_rightRows.map Grid.ofRows
private theorem box27031_8_gram116_right_eq : splitChild? row27031Orientation.signs box27031_8_gram116_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram116_right := by decide +kernel

private theorem box27031_8_gram117_run : box27031_8_gram116_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram116_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram116_left

private def box27031_8_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram116_left 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram117_left : Option (Grid 12) := box27031_8_gram117_leftRows.map Grid.ofRows
private theorem box27031_8_gram117_left_eq : splitChild? row27031Orientation.signs box27031_8_gram116_left 0 0 0 10 (-136465798394274) false = box27031_8_gram117_left := by decide +kernel

private def box27031_8_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram116_left 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram117_right : Option (Grid 12) := box27031_8_gram117_rightRows.map Grid.ofRows
private theorem box27031_8_gram117_right_eq : splitChild? row27031Orientation.signs box27031_8_gram116_left 0 0 0 10 (-136465798394274) true = box27031_8_gram117_right := by decide +kernel

private def box27031_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram117_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27492a142313240a430a13021307420a320421042a7a974a274917421434231324071402130742042a7423132a021a0a4302130a32032a0a270a230a320a410a310))).map Grid.toRows)
private def box27031_8_gram118_run0 : Option (Grid 12) := box27031_8_gram118_run0Rows.map Grid.ofRows
private theorem box27031_8_gram118_run0_eq : (box27031_8_gram117_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27492a142313240a430a13021307420a320421042a7a974a274917421434231324071402130742042a7423132a021a0a4302130a32032a0a270a230a320a410a310)) = box27031_8_gram118_run0 := by decide +kernel

private def box27031_8_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram118_run0.bind (run row27031Orientation.signs 4 0x429792a4a974a274))).map Grid.toRows)
private def box27031_8_gram118_run32 : Option (Grid 12) := box27031_8_gram118_run32Rows.map Grid.ofRows
private theorem box27031_8_gram118_run32_eq : (box27031_8_gram118_run0.bind (run row27031Orientation.signs 4 0x429792a4a974a274)) = box27031_8_gram118_run32 := by decide +kernel

private theorem box27031_8_gram118_run : box27031_8_gram117_left.bind (run row27031Orientation.signs 36 0x429792a4a974a27492a142313240a430a13021307420a320421042a7a974a274917421434231324071402130742042a7423132a021a0a4302130a32032a0a270a230a320a410a310) = box27031_8_gram118_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0x429792a4a974a27492a142313240a430a13021307420a320421042a7a974a274917421434231324071402130742042a7423132a021a0a4302130a32032a0a270a230a320a410a310 box27031_8_gram118_run0_eq (box27031_8_gram118_run32_eq)

def box27031_8_gram118 : Tree 12 := .close 36 0x429792a4a974a27492a142313240a430a13021307420a320421042a7a974a274917421434231324071402130742042a7423132a021a0a4302130a32032a0a270a230a320a410a310
private theorem box27031_8_gram118_checked : box27031_8_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram117_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram118_run (by decide +kernel)

private def box27031_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram117_right.bind (run row27031Orientation.signs 8 0x4231213032a0a32073a0a270a410a310))).map Grid.toRows)
private def box27031_8_gram119_run0 : Option (Grid 12) := box27031_8_gram119_run0Rows.map Grid.ofRows
private theorem box27031_8_gram119_run0_eq : (box27031_8_gram117_right.bind (run row27031Orientation.signs 8 0x4231213032a0a32073a0a270a410a310)) = box27031_8_gram119_run0 := by decide +kernel

private theorem box27031_8_gram119_run : box27031_8_gram117_right.bind (run row27031Orientation.signs 8 0x4231213032a0a32073a0a270a410a310) = box27031_8_gram119_run0 :=
  box27031_8_gram119_run0_eq

private def box27031_8_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram119_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram119_left : Option (Grid 12) := box27031_8_gram119_leftRows.map Grid.ofRows
private theorem box27031_8_gram119_left_eq : splitChild? row27031Orientation.signs box27031_8_gram119_run0 0 0 0 7 (184002584813056) false = box27031_8_gram119_left := by decide +kernel

private def box27031_8_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram119_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram119_right : Option (Grid 12) := box27031_8_gram119_rightRows.map Grid.ofRows
private theorem box27031_8_gram119_right_eq : splitChild? row27031Orientation.signs box27031_8_gram119_run0 0 0 0 7 (184002584813056) true = box27031_8_gram119_right := by decide +kernel

private def box27031_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram119_left.bind (run row27031Orientation.signs 19 0x947292a1a97174a042a071a0a470a270a13021309174a074a47132a0a370a270734071407130))).map Grid.toRows)
private def box27031_8_gram120_run0 : Option (Grid 12) := box27031_8_gram120_run0Rows.map Grid.ofRows
private theorem box27031_8_gram120_run0_eq : (box27031_8_gram119_left.bind (run row27031Orientation.signs 19 0x947292a1a97174a042a071a0a470a270a13021309174a074a47132a0a370a270734071407130)) = box27031_8_gram120_run0 := by decide +kernel

private theorem box27031_8_gram120_run : box27031_8_gram119_left.bind (run row27031Orientation.signs 19 0x947292a1a97174a042a071a0a470a270a13021309174a074a47132a0a370a270734071407130) = box27031_8_gram120_run0 :=
  box27031_8_gram120_run0_eq

def box27031_8_gram120 : Tree 12 := .close 19 0x947292a1a97174a042a071a0a470a270a13021309174a074a47132a0a370a270734071407130
private theorem box27031_8_gram120_checked : box27031_8_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram119_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram120_run (by decide +kernel)

private def box27031_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram119_right.bind (run row27031Orientation.signs 22 0x4210429792a4a97421433240a430a4207420429792a1a1302130917432a0a370a27042707340714071307320))).map Grid.toRows)
private def box27031_8_gram121_run0 : Option (Grid 12) := box27031_8_gram121_run0Rows.map Grid.ofRows
private theorem box27031_8_gram121_run0_eq : (box27031_8_gram119_right.bind (run row27031Orientation.signs 22 0x4210429792a4a97421433240a430a4207420429792a1a1302130917432a0a370a27042707340714071307320)) = box27031_8_gram121_run0 := by decide +kernel

private theorem box27031_8_gram121_run : box27031_8_gram119_right.bind (run row27031Orientation.signs 22 0x4210429792a4a97421433240a430a4207420429792a1a1302130917432a0a370a27042707340714071307320) = box27031_8_gram121_run0 :=
  box27031_8_gram121_run0_eq

def box27031_8_gram121 : Tree 12 := .close 22 0x4210429792a4a97421433240a430a4207420429792a1a1302130917432a0a370a27042707340714071307320
private theorem box27031_8_gram121_checked : box27031_8_gram121.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram119_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram121_run (by decide +kernel)

def box27031_8_gram119 : Tree 12 := .split 8 0x4231213032a0a32073a0a270a410a310 0 7 (184002584813056) box27031_8_gram120 box27031_8_gram121
private theorem box27031_8_gram119_checked : box27031_8_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram117_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram119_run box27031_8_gram119_left_eq box27031_8_gram119_right_eq box27031_8_gram120_checked box27031_8_gram121_checked

def box27031_8_gram117 : Tree 12 := .split 0 0x0 0 10 (-136465798394274) box27031_8_gram118 box27031_8_gram119
private theorem box27031_8_gram117_checked : box27031_8_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram116_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram117_run box27031_8_gram117_left_eq box27031_8_gram117_right_eq box27031_8_gram118_checked box27031_8_gram119_checked

private def box27031_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram116_right.bind (run row27031Orientation.signs 10 0x214042303210214332a0a3403240214042a7a470))).map Grid.toRows)
private def box27031_8_gram122_run0 : Option (Grid 12) := box27031_8_gram122_run0Rows.map Grid.ofRows
private theorem box27031_8_gram122_run0_eq : (box27031_8_gram116_right.bind (run row27031Orientation.signs 10 0x214042303210214332a0a3403240214042a7a470)) = box27031_8_gram122_run0 := by decide +kernel

private theorem box27031_8_gram122_run : box27031_8_gram116_right.bind (run row27031Orientation.signs 10 0x214042303210214332a0a3403240214042a7a470) = box27031_8_gram122_run0 :=
  box27031_8_gram122_run0_eq

def box27031_8_gram122 : Tree 12 := .close 10 0x214042303210214332a0a3403240214042a7a470
private theorem box27031_8_gram122_checked : box27031_8_gram122.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram116_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram122_run (by decide +kernel)

def box27031_8_gram116 : Tree 12 := .split 5 0x423032a0a320a2707320 4 7 (-68451477373796) box27031_8_gram117 box27031_8_gram122
private theorem box27031_8_gram116_checked : box27031_8_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram116_run box27031_8_gram116_left_eq box27031_8_gram116_right_eq box27031_8_gram117_checked box27031_8_gram122_checked

def box27031_8_gram110 : Tree 12 := .split 3 0xa130a410a310 0 7 (160892363325204) box27031_8_gram111 box27031_8_gram116
private theorem box27031_8_gram110_checked : box27031_8_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram106_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram110_run box27031_8_gram110_left_eq box27031_8_gram110_right_eq box27031_8_gram111_checked box27031_8_gram116_checked

def box27031_8_gram106 : Tree 12 := .split 0 0x0 0 10 (-160014801029819) box27031_8_gram107 box27031_8_gram110
private theorem box27031_8_gram106_checked : box27031_8_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram66_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram106_run box27031_8_gram106_left_eq box27031_8_gram106_right_eq box27031_8_gram107_checked box27031_8_gram110_checked

def box27031_8_gram66 : Tree 12 := .split 1 0x7320 4 7 (-114671920349500) box27031_8_gram67 box27031_8_gram106
theorem box27031_8_gram66_checked : box27031_8_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram66_run box27031_8_gram66_left_eq box27031_8_gram66_right_eq box27031_8_gram67_checked box27031_8_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
