module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram2_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram66_run0 : Option (Grid 12) := box27031_7_gram66_run0Rows.map Grid.ofRows
private theorem box27031_7_gram66_run0_eq : (box27031_7_gram2_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram66_run0 := by decide +kernel

private theorem box27031_7_gram66_run : box27031_7_gram2_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram66_run0 :=
  box27031_7_gram66_run0_eq

private def box27031_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram66_run0 0 0 4 7 (-113944985933378) false).map Grid.toRows)
private def box27031_7_gram66_left : Option (Grid 12) := box27031_7_gram66_leftRows.map Grid.ofRows
private theorem box27031_7_gram66_left_eq : splitChild? row27031Orientation.signs box27031_7_gram66_run0 0 0 4 7 (-113944985933378) false = box27031_7_gram66_left := by decide +kernel

private def box27031_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram66_run0 0 0 4 7 (-113944985933378) true).map Grid.toRows)
private def box27031_7_gram66_right : Option (Grid 12) := box27031_7_gram66_rightRows.map Grid.ofRows
private theorem box27031_7_gram66_right_eq : splitChild? row27031Orientation.signs box27031_7_gram66_run0 0 0 4 7 (-113944985933378) true = box27031_7_gram66_right := by decide +kernel

private def box27031_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram66_left.bind (run row27031Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27031_7_gram67_run0 : Option (Grid 12) := box27031_7_gram67_run0Rows.map Grid.ofRows
private theorem box27031_7_gram67_run0_eq : (box27031_7_gram66_left.bind (run row27031Orientation.signs 1 0x7194)) = box27031_7_gram67_run0 := by decide +kernel

private theorem box27031_7_gram67_run : box27031_7_gram66_left.bind (run row27031Orientation.signs 1 0x7194) = box27031_7_gram67_run0 :=
  box27031_7_gram67_run0_eq

private def box27031_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram67_run0 0 0 0 10 (-159543174838146) false).map Grid.toRows)
private def box27031_7_gram67_left : Option (Grid 12) := box27031_7_gram67_leftRows.map Grid.ofRows
private theorem box27031_7_gram67_left_eq : splitChild? row27031Orientation.signs box27031_7_gram67_run0 0 0 0 10 (-159543174838146) false = box27031_7_gram67_left := by decide +kernel

private def box27031_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram67_run0 0 0 0 10 (-159543174838146) true).map Grid.toRows)
private def box27031_7_gram67_right : Option (Grid 12) := box27031_7_gram67_rightRows.map Grid.ofRows
private theorem box27031_7_gram67_right_eq : splitChild? row27031Orientation.signs box27031_7_gram67_run0 0 0 0 10 (-159543174838146) true = box27031_7_gram67_right := by decide +kernel

private def box27031_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram67_left.bind (run row27031Orientation.signs 15 0x4251521021303250521021303250a2305410521050a1a341a130a320a410))).map Grid.toRows)
private def box27031_7_gram68_run0 : Option (Grid 12) := box27031_7_gram68_run0Rows.map Grid.ofRows
private theorem box27031_7_gram68_run0_eq : (box27031_7_gram67_left.bind (run row27031Orientation.signs 15 0x4251521021303250521021303250a2305410521050a1a341a130a320a410)) = box27031_7_gram68_run0 := by decide +kernel

private theorem box27031_7_gram68_run : box27031_7_gram67_left.bind (run row27031Orientation.signs 15 0x4251521021303250521021303250a2305410521050a1a341a130a320a410) = box27031_7_gram68_run0 :=
  box27031_7_gram68_run0_eq

private def box27031_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram68_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram68_left : Option (Grid 12) := box27031_7_gram68_leftRows.map Grid.ofRows
private theorem box27031_7_gram68_left_eq : splitChild? row27031Orientation.signs box27031_7_gram68_run0 0 0 0 7 (160344178163677) false = box27031_7_gram68_left := by decide +kernel

private def box27031_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram68_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram68_right : Option (Grid 12) := box27031_7_gram68_rightRows.map Grid.ofRows
private theorem box27031_7_gram68_right_eq : splitChild? row27031Orientation.signs box27031_7_gram68_run0 0 0 0 7 (160344178163677) true = box27031_7_gram68_right := by decide +kernel

private def box27031_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram68_left.bind (run row27031Orientation.signs 24 0x32502130521032502130521032502130521032502130521032502150a2302130521050a1a341a4313250a130a320a270))).map Grid.toRows)
private def box27031_7_gram69_run0 : Option (Grid 12) := box27031_7_gram69_run0Rows.map Grid.ofRows
private theorem box27031_7_gram69_run0_eq : (box27031_7_gram68_left.bind (run row27031Orientation.signs 24 0x32502130521032502130521032502130521032502130521032502150a2302130521050a1a341a4313250a130a320a270)) = box27031_7_gram69_run0 := by decide +kernel

private theorem box27031_7_gram69_run : box27031_7_gram68_left.bind (run row27031Orientation.signs 24 0x32502130521032502130521032502130521032502130521032502150a2302130521050a1a341a4313250a130a320a270) = box27031_7_gram69_run0 :=
  box27031_7_gram69_run0_eq

private def box27031_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram69_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram69_left : Option (Grid 12) := box27031_7_gram69_leftRows.map Grid.ofRows
private theorem box27031_7_gram69_left_eq : splitChild? row27031Orientation.signs box27031_7_gram69_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram69_left := by decide +kernel

private def box27031_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram69_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram69_right : Option (Grid 12) := box27031_7_gram69_rightRows.map Grid.ofRows
private theorem box27031_7_gram69_right_eq : splitChild? row27031Orientation.signs box27031_7_gram69_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram69_right := by decide +kernel

private def box27031_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram69_left.bind (run row27031Orientation.signs 3 0x719491747140))).map Grid.toRows)
private def box27031_7_gram70_run0 : Option (Grid 12) := box27031_7_gram70_run0Rows.map Grid.ofRows
private theorem box27031_7_gram70_run0_eq : (box27031_7_gram69_left.bind (run row27031Orientation.signs 3 0x719491747140)) = box27031_7_gram70_run0 := by decide +kernel

private theorem box27031_7_gram70_run : box27031_7_gram69_left.bind (run row27031Orientation.signs 3 0x719491747140) = box27031_7_gram70_run0 :=
  box27031_7_gram70_run0_eq

private def box27031_7_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram70_run0 0 0 0 10 (-183143272616061) false).map Grid.toRows)
private def box27031_7_gram70_left : Option (Grid 12) := box27031_7_gram70_leftRows.map Grid.ofRows
private theorem box27031_7_gram70_left_eq : splitChild? row27031Orientation.signs box27031_7_gram70_run0 0 0 0 10 (-183143272616061) false = box27031_7_gram70_left := by decide +kernel

private def box27031_7_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram70_run0 0 0 0 10 (-183143272616061) true).map Grid.toRows)
private def box27031_7_gram70_right : Option (Grid 12) := box27031_7_gram70_rightRows.map Grid.ofRows
private theorem box27031_7_gram70_right_eq : splitChild? row27031Orientation.signs box27031_7_gram70_run0 0 0 0 10 (-183143272616061) true = box27031_7_gram70_right := by decide +kernel

private def box27031_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram70_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_7_gram71_run0 : Option (Grid 12) := box27031_7_gram71_run0Rows.map Grid.ofRows
private theorem box27031_7_gram71_run0_eq : (box27031_7_gram70_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_7_gram71_run0 := by decide +kernel

private theorem box27031_7_gram71_run : box27031_7_gram70_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_7_gram71_run0 :=
  box27031_7_gram71_run0_eq

def box27031_7_gram71 : Tree 12 := .close 1 0xa210
private theorem box27031_7_gram71_checked : box27031_7_gram71.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram70_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram71_run (by decide +kernel)

private def box27031_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram70_right.bind (run row27031Orientation.signs 32 0x421042979243937292a14231324021402130421032104297214392a13240213042103210429792a1a97142312150213091a450a1a971a43173a032a0a130a320a270a230a410a310))).map Grid.toRows)
private def box27031_7_gram72_run0 : Option (Grid 12) := box27031_7_gram72_run0Rows.map Grid.ofRows
private theorem box27031_7_gram72_run0_eq : (box27031_7_gram70_right.bind (run row27031Orientation.signs 32 0x421042979243937292a14231324021402130421032104297214392a13240213042103210429792a1a97142312150213091a450a1a971a43173a032a0a130a320a270a230a410a310)) = box27031_7_gram72_run0 := by decide +kernel

private def box27031_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram72_run0.bind (run row27031Orientation.signs 4 0x4210429792439372))).map Grid.toRows)
private def box27031_7_gram72_run32 : Option (Grid 12) := box27031_7_gram72_run32Rows.map Grid.ofRows
private theorem box27031_7_gram72_run32_eq : (box27031_7_gram72_run0.bind (run row27031Orientation.signs 4 0x4210429792439372)) = box27031_7_gram72_run32 := by decide +kernel

private theorem box27031_7_gram72_run : box27031_7_gram70_right.bind (run row27031Orientation.signs 36 0x421042979243937292a14231324021402130421032104297214392a13240213042103210429792a1a97142312150213091a450a1a971a43173a032a0a130a320a270a230a410a310) = box27031_7_gram72_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0x421042979243937292a14231324021402130421032104297214392a13240213042103210429792a1a97142312150213091a450a1a971a43173a032a0a130a320a270a230a410a310 box27031_7_gram72_run0_eq (box27031_7_gram72_run32_eq)

def box27031_7_gram72 : Tree 12 := .close 36 0x421042979243937292a14231324021402130421032104297214392a13240213042103210429792a1a97142312150213091a450a1a971a43173a032a0a130a320a270a230a410a310
private theorem box27031_7_gram72_checked : box27031_7_gram72.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram70_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram72_run (by decide +kernel)

def box27031_7_gram70 : Tree 12 := .split 3 0x719491747140 0 10 (-183143272616061) box27031_7_gram71 box27031_7_gram72
private theorem box27031_7_gram70_checked : box27031_7_gram70.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram69_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram70_run box27031_7_gram70_left_eq box27031_7_gram70_right_eq box27031_7_gram71_checked box27031_7_gram72_checked

private def box27031_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram69_right.bind (run row27031Orientation.signs 9 0x432132402140213042a74231325021305210))).map Grid.toRows)
private def box27031_7_gram73_run0 : Option (Grid 12) := box27031_7_gram73_run0Rows.map Grid.ofRows
private theorem box27031_7_gram73_run0_eq : (box27031_7_gram69_right.bind (run row27031Orientation.signs 9 0x432132402140213042a74231325021305210)) = box27031_7_gram73_run0 := by decide +kernel

private theorem box27031_7_gram73_run : box27031_7_gram69_right.bind (run row27031Orientation.signs 9 0x432132402140213042a74231325021305210) = box27031_7_gram73_run0 :=
  box27031_7_gram73_run0_eq

def box27031_7_gram73 : Tree 12 := .close 9 0x432132402140213042a74231325021305210
private theorem box27031_7_gram73_checked : box27031_7_gram73.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram69_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram73_run (by decide +kernel)

def box27031_7_gram69 : Tree 12 := .split 24 0x32502130521032502130521032502130521032502130521032502150a2302130521050a1a341a4313250a130a320a270 4 7 (-160344178163677) box27031_7_gram70 box27031_7_gram73
private theorem box27031_7_gram69_checked : box27031_7_gram69.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram68_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram69_run box27031_7_gram69_left_eq box27031_7_gram69_right_eq box27031_7_gram70_checked box27031_7_gram73_checked

private def box27031_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram68_right.bind (run row27031Orientation.signs 8 0x312032a721a7a372a270734071307320))).map Grid.toRows)
private def box27031_7_gram74_run0 : Option (Grid 12) := box27031_7_gram74_run0Rows.map Grid.ofRows
private theorem box27031_7_gram74_run0_eq : (box27031_7_gram68_right.bind (run row27031Orientation.signs 8 0x312032a721a7a372a270734071307320)) = box27031_7_gram74_run0 := by decide +kernel

private theorem box27031_7_gram74_run : box27031_7_gram68_right.bind (run row27031Orientation.signs 8 0x312032a721a7a372a270734071307320) = box27031_7_gram74_run0 :=
  box27031_7_gram74_run0_eq

def box27031_7_gram74 : Tree 12 := .close 8 0x312032a721a7a372a270734071307320
private theorem box27031_7_gram74_checked : box27031_7_gram74.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram74_run (by decide +kernel)

def box27031_7_gram68 : Tree 12 := .split 15 0x4251521021303250521021303250a2305410521050a1a341a130a320a410 0 7 (160344178163677) box27031_7_gram69 box27031_7_gram74
private theorem box27031_7_gram68_checked : box27031_7_gram68.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram68_run box27031_7_gram68_left_eq box27031_7_gram68_right_eq box27031_7_gram69_checked box27031_7_gram74_checked

private theorem box27031_7_gram75_run : box27031_7_gram67_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram67_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram67_right

private def box27031_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram67_right 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram75_left : Option (Grid 12) := box27031_7_gram75_leftRows.map Grid.ofRows
private theorem box27031_7_gram75_left_eq : splitChild? row27031Orientation.signs box27031_7_gram67_right 0 0 0 7 (160344178163677) false = box27031_7_gram75_left := by decide +kernel

private def box27031_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram67_right 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram75_right : Option (Grid 12) := box27031_7_gram75_rightRows.map Grid.ofRows
private theorem box27031_7_gram75_right_eq : splitChild? row27031Orientation.signs box27031_7_gram67_right 0 0 0 7 (160344178163677) true = box27031_7_gram75_right := by decide +kernel

private def box27031_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram75_left.bind (run row27031Orientation.signs 1 0xa270))).map Grid.toRows)
private def box27031_7_gram76_run0 : Option (Grid 12) := box27031_7_gram76_run0Rows.map Grid.ofRows
private theorem box27031_7_gram76_run0_eq : (box27031_7_gram75_left.bind (run row27031Orientation.signs 1 0xa270)) = box27031_7_gram76_run0 := by decide +kernel

private theorem box27031_7_gram76_run : box27031_7_gram75_left.bind (run row27031Orientation.signs 1 0xa270) = box27031_7_gram76_run0 :=
  box27031_7_gram76_run0_eq

private def box27031_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram76_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram76_left : Option (Grid 12) := box27031_7_gram76_leftRows.map Grid.ofRows
private theorem box27031_7_gram76_left_eq : splitChild? row27031Orientation.signs box27031_7_gram76_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram76_left := by decide +kernel

private def box27031_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram76_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram76_right : Option (Grid 12) := box27031_7_gram76_rightRows.map Grid.ofRows
private theorem box27031_7_gram76_right_eq : splitChild? row27031Orientation.signs box27031_7_gram76_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram76_right := by decide +kernel

private def box27031_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram76_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_7_gram77_run0 : Option (Grid 12) := box27031_7_gram77_run0Rows.map Grid.ofRows
private theorem box27031_7_gram77_run0_eq : (box27031_7_gram76_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_7_gram77_run0 := by decide +kernel

private theorem box27031_7_gram77_run : box27031_7_gram76_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_7_gram77_run0 :=
  box27031_7_gram77_run0_eq

private def box27031_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram77_run0 0 0 0 10 (-135943077060231) false).map Grid.toRows)
private def box27031_7_gram77_left : Option (Grid 12) := box27031_7_gram77_leftRows.map Grid.ofRows
private theorem box27031_7_gram77_left_eq : splitChild? row27031Orientation.signs box27031_7_gram77_run0 0 0 0 10 (-135943077060231) false = box27031_7_gram77_left := by decide +kernel

private def box27031_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram77_run0 0 0 0 10 (-135943077060231) true).map Grid.toRows)
private def box27031_7_gram77_right : Option (Grid 12) := box27031_7_gram77_rightRows.map Grid.ofRows
private theorem box27031_7_gram77_right_eq : splitChild? row27031Orientation.signs box27031_7_gram77_run0 0 0 0 10 (-135943077060231) true = box27031_7_gram77_right := by decide +kernel

private def box27031_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram77_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340))).map Grid.toRows)
private def box27031_7_gram78_run0 : Option (Grid 12) := box27031_7_gram78_run0Rows.map Grid.ofRows
private theorem box27031_7_gram78_run0_eq : (box27031_7_gram77_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340)) = box27031_7_gram78_run0 := by decide +kernel

private theorem box27031_7_gram78_run : box27031_7_gram77_left.bind (run row27031Orientation.signs 8 0x4297213032a0a230a130a320a270a340) = box27031_7_gram78_run0 :=
  box27031_7_gram78_run0_eq

private def box27031_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram78_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram78_left : Option (Grid 12) := box27031_7_gram78_leftRows.map Grid.ofRows
private theorem box27031_7_gram78_left_eq : splitChild? row27031Orientation.signs box27031_7_gram78_run0 0 0 0 7 (137144582048527) false = box27031_7_gram78_left := by decide +kernel

private def box27031_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram78_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram78_right : Option (Grid 12) := box27031_7_gram78_rightRows.map Grid.ofRows
private theorem box27031_7_gram78_right_eq : splitChild? row27031Orientation.signs box27031_7_gram78_run0 0 0 0 7 (137144582048527) true = box27031_7_gram78_right := by decide +kernel

private def box27031_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram78_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a320917432a0a370a2707140))).map Grid.toRows)
private def box27031_7_gram79_run0 : Option (Grid 12) := box27031_7_gram79_run0Rows.map Grid.ofRows
private theorem box27031_7_gram79_run0_eq : (box27031_7_gram78_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a320917432a0a370a2707140)) = box27031_7_gram79_run0 := by decide +kernel

private theorem box27031_7_gram79_run : box27031_7_gram78_left.bind (run row27031Orientation.signs 25 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a320917432a0a370a2707140) = box27031_7_gram79_run0 :=
  box27031_7_gram79_run0_eq

def box27031_7_gram79 : Tree 12 := .close 25 0x21402130421032104297214392a1a97132402130429791a492a1a971423132a0a430a1302130a320917432a0a370a2707140
private theorem box27031_7_gram79_checked : box27031_7_gram79.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram78_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram79_run (by decide +kernel)

private def box27031_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram78_right.bind (run row27031Orientation.signs 21 0x2140213042104297214392a13240a1302130a3204297917492a1a971423132a021a0a370a27071407320))).map Grid.toRows)
private def box27031_7_gram80_run0 : Option (Grid 12) := box27031_7_gram80_run0Rows.map Grid.ofRows
private theorem box27031_7_gram80_run0_eq : (box27031_7_gram78_right.bind (run row27031Orientation.signs 21 0x2140213042104297214392a13240a1302130a3204297917492a1a971423132a021a0a370a27071407320)) = box27031_7_gram80_run0 := by decide +kernel

private theorem box27031_7_gram80_run : box27031_7_gram78_right.bind (run row27031Orientation.signs 21 0x2140213042104297214392a13240a1302130a3204297917492a1a971423132a021a0a370a27071407320) = box27031_7_gram80_run0 :=
  box27031_7_gram80_run0_eq

def box27031_7_gram80 : Tree 12 := .close 21 0x2140213042104297214392a13240a1302130a3204297917492a1a971423132a021a0a370a27071407320
private theorem box27031_7_gram80_checked : box27031_7_gram80.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram80_run (by decide +kernel)

def box27031_7_gram78 : Tree 12 := .split 8 0x4297213032a0a230a130a320a270a340 0 7 (137144582048527) box27031_7_gram79 box27031_7_gram80
private theorem box27031_7_gram78_checked : box27031_7_gram78.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram78_run box27031_7_gram78_left_eq box27031_7_gram78_right_eq box27031_7_gram79_checked box27031_7_gram80_checked

private def box27031_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram77_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340))).map Grid.toRows)
private def box27031_7_gram81_run0 : Option (Grid 12) := box27031_7_gram81_run0Rows.map Grid.ofRows
private theorem box27031_7_gram81_run0_eq : (box27031_7_gram77_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340)) = box27031_7_gram81_run0 := by decide +kernel

private theorem box27031_7_gram81_run : box27031_7_gram77_right.bind (run row27031Orientation.signs 6 0x213032a0a130a320a270a340) = box27031_7_gram81_run0 :=
  box27031_7_gram81_run0_eq

private def box27031_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram81_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram81_left : Option (Grid 12) := box27031_7_gram81_leftRows.map Grid.ofRows
private theorem box27031_7_gram81_left_eq : splitChild? row27031Orientation.signs box27031_7_gram81_run0 0 0 0 7 (137144582048527) false = box27031_7_gram81_left := by decide +kernel

private def box27031_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram81_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram81_right : Option (Grid 12) := box27031_7_gram81_rightRows.map Grid.ofRows
private theorem box27031_7_gram81_right_eq : splitChild? row27031Orientation.signs box27031_7_gram81_run0 0 0 0 7 (137144582048527) true = box27031_7_gram81_right := by decide +kernel

private def box27031_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram81_left.bind (run row27031Orientation.signs 10 0x4231a1302130a3204297917432a0a370a2707140))).map Grid.toRows)
private def box27031_7_gram82_run0 : Option (Grid 12) := box27031_7_gram82_run0Rows.map Grid.ofRows
private theorem box27031_7_gram82_run0_eq : (box27031_7_gram81_left.bind (run row27031Orientation.signs 10 0x4231a1302130a3204297917432a0a370a2707140)) = box27031_7_gram82_run0 := by decide +kernel

private theorem box27031_7_gram82_run : box27031_7_gram81_left.bind (run row27031Orientation.signs 10 0x4231a1302130a3204297917432a0a370a2707140) = box27031_7_gram82_run0 :=
  box27031_7_gram82_run0_eq

private def box27031_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram82_run0 0 0 4 7 (-183543774278827) false).map Grid.toRows)
private def box27031_7_gram82_left : Option (Grid 12) := box27031_7_gram82_leftRows.map Grid.ofRows
private theorem box27031_7_gram82_left_eq : splitChild? row27031Orientation.signs box27031_7_gram82_run0 0 0 4 7 (-183543774278827) false = box27031_7_gram82_left := by decide +kernel

private def box27031_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram82_run0 0 0 4 7 (-183543774278827) true).map Grid.toRows)
private def box27031_7_gram82_right : Option (Grid 12) := box27031_7_gram82_rightRows.map Grid.ofRows
private theorem box27031_7_gram82_right_eq : splitChild? row27031Orientation.signs box27031_7_gram82_run0 0 0 4 7 (-183543774278827) true = box27031_7_gram82_right := by decide +kernel

private def box27031_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140))).map Grid.toRows)
private def box27031_7_gram83_run0 : Option (Grid 12) := box27031_7_gram83_run0Rows.map Grid.ofRows
private theorem box27031_7_gram83_run0_eq : (box27031_7_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140)) = box27031_7_gram83_run0 := by decide +kernel

private theorem box27031_7_gram83_run : box27031_7_gram82_left.bind (run row27031Orientation.signs 13 0x2140213042104297214392a1a97132404297917492a1a9717140) = box27031_7_gram83_run0 :=
  box27031_7_gram83_run0_eq

def box27031_7_gram83 : Tree 12 := .close 13 0x2140213042104297214392a1a97132404297917492a1a9717140
private theorem box27031_7_gram83_checked : box27031_7_gram83.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram83_run (by decide +kernel)

private def box27031_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram82_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140))).map Grid.toRows)
private def box27031_7_gram84_run0 : Option (Grid 12) := box27031_7_gram84_run0Rows.map Grid.ofRows
private theorem box27031_7_gram84_run0_eq : (box27031_7_gram82_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140)) = box27031_7_gram84_run0 := by decide +kernel

private theorem box27031_7_gram84_run : box27031_7_gram82_right.bind (run row27031Orientation.signs 9 0x109790a491749074907292a1a971a4717140) = box27031_7_gram84_run0 :=
  box27031_7_gram84_run0_eq

def box27031_7_gram84 : Tree 12 := .close 9 0x109790a491749074907292a1a971a4717140
private theorem box27031_7_gram84_checked : box27031_7_gram84.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram84_run (by decide +kernel)

def box27031_7_gram82 : Tree 12 := .split 10 0x4231a1302130a3204297917432a0a370a2707140 4 7 (-183543774278827) box27031_7_gram83 box27031_7_gram84
private theorem box27031_7_gram82_checked : box27031_7_gram82.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram82_run box27031_7_gram82_left_eq box27031_7_gram82_right_eq box27031_7_gram83_checked box27031_7_gram84_checked

private def box27031_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram81_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320))).map Grid.toRows)
private def box27031_7_gram85_run0 : Option (Grid 12) := box27031_7_gram85_run0Rows.map Grid.ofRows
private theorem box27031_7_gram85_run0_eq : (box27031_7_gram81_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320)) = box27031_7_gram85_run0 := by decide +kernel

private theorem box27031_7_gram85_run : box27031_7_gram81_right.bind (run row27031Orientation.signs 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320) = box27031_7_gram85_run0 :=
  box27031_7_gram85_run0_eq

def box27031_7_gram85 : Tree 12 := .close 21 0x432121402130429792a4a971423132a0a430a1302130a3204297917492a1a97132a0a370a27071407320
private theorem box27031_7_gram85_checked : box27031_7_gram85.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram81_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram85_run (by decide +kernel)

def box27031_7_gram81 : Tree 12 := .split 6 0x213032a0a130a320a270a340 0 7 (137144582048527) box27031_7_gram82 box27031_7_gram85
private theorem box27031_7_gram81_checked : box27031_7_gram81.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram77_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram81_run box27031_7_gram81_left_eq box27031_7_gram81_right_eq box27031_7_gram82_checked box27031_7_gram85_checked

def box27031_7_gram77 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-135943077060231) box27031_7_gram78 box27031_7_gram81
private theorem box27031_7_gram77_checked : box27031_7_gram77.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram76_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram77_run box27031_7_gram77_left_eq box27031_7_gram77_right_eq box27031_7_gram78_checked box27031_7_gram81_checked

private theorem box27031_7_gram86_run : box27031_7_gram76_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram76_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram76_right

private def box27031_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram76_right 0 0 0 10 (-135943077060231) false).map Grid.toRows)
private def box27031_7_gram86_left : Option (Grid 12) := box27031_7_gram86_leftRows.map Grid.ofRows
private theorem box27031_7_gram86_left_eq : splitChild? row27031Orientation.signs box27031_7_gram76_right 0 0 0 10 (-135943077060231) false = box27031_7_gram86_left := by decide +kernel

private def box27031_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram76_right 0 0 0 10 (-135943077060231) true).map Grid.toRows)
private def box27031_7_gram86_right : Option (Grid 12) := box27031_7_gram86_rightRows.map Grid.ofRows
private theorem box27031_7_gram86_right_eq : splitChild? row27031Orientation.signs box27031_7_gram76_right 0 0 0 10 (-135943077060231) true = box27031_7_gram86_right := by decide +kernel

private def box27031_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram86_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310))).map Grid.toRows)
private def box27031_7_gram87_run0 : Option (Grid 12) := box27031_7_gram87_run0Rows.map Grid.ofRows
private theorem box27031_7_gram87_run0_eq : (box27031_7_gram86_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310)) = box27031_7_gram87_run0 := by decide +kernel

private theorem box27031_7_gram87_run : box27031_7_gram86_left.bind (run row27031Orientation.signs 5 0x73a0a130a320a410a310) = box27031_7_gram87_run0 :=
  box27031_7_gram87_run0_eq

private def box27031_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram87_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram87_left : Option (Grid 12) := box27031_7_gram87_leftRows.map Grid.ofRows
private theorem box27031_7_gram87_left_eq : splitChild? row27031Orientation.signs box27031_7_gram87_run0 0 0 0 7 (137144582048527) false = box27031_7_gram87_left := by decide +kernel

private def box27031_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram87_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram87_right : Option (Grid 12) := box27031_7_gram87_rightRows.map Grid.ofRows
private theorem box27031_7_gram87_right_eq : splitChild? row27031Orientation.signs box27031_7_gram87_run0 0 0 0 7 (137144582048527) true = box27031_7_gram87_right := by decide +kernel

private def box27031_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_7_gram88_run0 : Option (Grid 12) := box27031_7_gram88_run0Rows.map Grid.ofRows
private theorem box27031_7_gram88_run0_eq : (box27031_7_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_7_gram88_run0 := by decide +kernel

private theorem box27031_7_gram88_run : box27031_7_gram87_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_7_gram88_run0 :=
  box27031_7_gram88_run0_eq

def box27031_7_gram88 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_7_gram88_checked : box27031_7_gram88.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram88_run (by decide +kernel)

private def box27031_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram87_right.bind (run row27031Orientation.signs 15 0xa094907292a1a971a470a430a13071309174a370a2707340714071307320))).map Grid.toRows)
private def box27031_7_gram89_run0 : Option (Grid 12) := box27031_7_gram89_run0Rows.map Grid.ofRows
private theorem box27031_7_gram89_run0_eq : (box27031_7_gram87_right.bind (run row27031Orientation.signs 15 0xa094907292a1a971a470a430a13071309174a370a2707340714071307320)) = box27031_7_gram89_run0 := by decide +kernel

private theorem box27031_7_gram89_run : box27031_7_gram87_right.bind (run row27031Orientation.signs 15 0xa094907292a1a971a470a430a13071309174a370a2707340714071307320) = box27031_7_gram89_run0 :=
  box27031_7_gram89_run0_eq

def box27031_7_gram89 : Tree 12 := .close 15 0xa094907292a1a971a470a430a13071309174a370a2707340714071307320
private theorem box27031_7_gram89_checked : box27031_7_gram89.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram87_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram89_run (by decide +kernel)

def box27031_7_gram87 : Tree 12 := .split 5 0x73a0a130a320a410a310 0 7 (137144582048527) box27031_7_gram88 box27031_7_gram89
private theorem box27031_7_gram87_checked : box27031_7_gram87.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram87_run box27031_7_gram87_left_eq box27031_7_gram87_right_eq box27031_7_gram88_checked box27031_7_gram89_checked

private def box27031_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram86_right.bind (run row27031Orientation.signs 3 0x73a0a410a310))).map Grid.toRows)
private def box27031_7_gram90_run0 : Option (Grid 12) := box27031_7_gram90_run0Rows.map Grid.ofRows
private theorem box27031_7_gram90_run0_eq : (box27031_7_gram86_right.bind (run row27031Orientation.signs 3 0x73a0a410a310)) = box27031_7_gram90_run0 := by decide +kernel

private theorem box27031_7_gram90_run : box27031_7_gram86_right.bind (run row27031Orientation.signs 3 0x73a0a410a310) = box27031_7_gram90_run0 :=
  box27031_7_gram90_run0_eq

private def box27031_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram90_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram90_left : Option (Grid 12) := box27031_7_gram90_leftRows.map Grid.ofRows
private theorem box27031_7_gram90_left_eq : splitChild? row27031Orientation.signs box27031_7_gram90_run0 0 0 0 7 (137144582048527) false = box27031_7_gram90_left := by decide +kernel

private def box27031_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram90_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram90_right : Option (Grid 12) := box27031_7_gram90_rightRows.map Grid.ofRows
private theorem box27031_7_gram90_right_eq : splitChild? row27031Orientation.signs box27031_7_gram90_run0 0 0 0 7 (137144582048527) true = box27031_7_gram90_right := by decide +kernel

private def box27031_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram90_left.bind (run row27031Orientation.signs 5 0x7130213073a032a0a270))).map Grid.toRows)
private def box27031_7_gram91_run0 : Option (Grid 12) := box27031_7_gram91_run0Rows.map Grid.ofRows
private theorem box27031_7_gram91_run0_eq : (box27031_7_gram90_left.bind (run row27031Orientation.signs 5 0x7130213073a032a0a270)) = box27031_7_gram91_run0 := by decide +kernel

private theorem box27031_7_gram91_run : box27031_7_gram90_left.bind (run row27031Orientation.signs 5 0x7130213073a032a0a270) = box27031_7_gram91_run0 :=
  box27031_7_gram91_run0_eq

private def box27031_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram91_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram91_left : Option (Grid 12) := box27031_7_gram91_leftRows.map Grid.ofRows
private theorem box27031_7_gram91_left_eq : splitChild? row27031Orientation.signs box27031_7_gram91_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram91_left := by decide +kernel

private def box27031_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram91_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram91_right : Option (Grid 12) := box27031_7_gram91_rightRows.map Grid.ofRows
private theorem box27031_7_gram91_right_eq : splitChild? row27031Orientation.signs box27031_7_gram91_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram91_right := by decide +kernel

private def box27031_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram91_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a97142a0a4707140a430a1307130a4979174a37073407140))).map Grid.toRows)
private def box27031_7_gram92_run0 : Option (Grid 12) := box27031_7_gram92_run0Rows.map Grid.ofRows
private theorem box27031_7_gram92_run0_eq : (box27031_7_gram91_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a97142a0a4707140a430a1307130a4979174a37073407140)) = box27031_7_gram92_run0 := by decide +kernel

private theorem box27031_7_gram92_run : box27031_7_gram91_left.bind (run row27031Orientation.signs 17 0x209492749074907292a1a97142a0a4707140a430a1307130a4979174a37073407140) = box27031_7_gram92_run0 :=
  box27031_7_gram92_run0_eq

def box27031_7_gram92 : Tree 12 := .close 17 0x209492749074907292a1a97142a0a4707140a430a1307130a4979174a37073407140
private theorem box27031_7_gram92_checked : box27031_7_gram92.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram91_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram92_run (by decide +kernel)

private def box27031_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340))).map Grid.toRows)
private def box27031_7_gram93_run0 : Option (Grid 12) := box27031_7_gram93_run0Rows.map Grid.ofRows
private theorem box27031_7_gram93_run0_eq : (box27031_7_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340)) = box27031_7_gram93_run0 := by decide +kernel

private theorem box27031_7_gram93_run : box27031_7_gram91_right.bind (run row27031Orientation.signs 4 0x43a0a470a3707340) = box27031_7_gram93_run0 :=
  box27031_7_gram93_run0_eq

def box27031_7_gram93 : Tree 12 := .close 4 0x43a0a470a3707340
private theorem box27031_7_gram93_checked : box27031_7_gram93.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram91_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram93_run (by decide +kernel)

def box27031_7_gram91 : Tree 12 := .split 5 0x7130213073a032a0a270 4 7 (-137144582048528) box27031_7_gram92 box27031_7_gram93
private theorem box27031_7_gram91_checked : box27031_7_gram91.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram90_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram91_run box27031_7_gram91_left_eq box27031_7_gram91_right_eq box27031_7_gram92_checked box27031_7_gram93_checked

private def box27031_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram90_right.bind (run row27031Orientation.signs 20 0x109790a49074907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320))).map Grid.toRows)
private def box27031_7_gram94_run0 : Option (Grid 12) := box27031_7_gram94_run0Rows.map Grid.ofRows
private theorem box27031_7_gram94_run0_eq : (box27031_7_gram90_right.bind (run row27031Orientation.signs 20 0x109790a49074907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320)) = box27031_7_gram94_run0 := by decide +kernel

private theorem box27031_7_gram94_run : box27031_7_gram90_right.bind (run row27031Orientation.signs 20 0x109790a49074907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320) = box27031_7_gram94_run0 :=
  box27031_7_gram94_run0_eq

def box27031_7_gram94 : Tree 12 := .close 20 0x109790a49074907292a1a971a4707140a430a13071302130917432a0a370a2707340714071307320
private theorem box27031_7_gram94_checked : box27031_7_gram94.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram94_run (by decide +kernel)

def box27031_7_gram90 : Tree 12 := .split 3 0x73a0a410a310 0 7 (137144582048527) box27031_7_gram91 box27031_7_gram94
private theorem box27031_7_gram90_checked : box27031_7_gram90.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram90_run box27031_7_gram90_left_eq box27031_7_gram90_right_eq box27031_7_gram91_checked box27031_7_gram94_checked

def box27031_7_gram86 : Tree 12 := .split 0 0x0 0 10 (-135943077060231) box27031_7_gram87 box27031_7_gram90
private theorem box27031_7_gram86_checked : box27031_7_gram86.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram76_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram86_run box27031_7_gram86_left_eq box27031_7_gram86_right_eq box27031_7_gram87_checked box27031_7_gram90_checked

def box27031_7_gram76 : Tree 12 := .split 1 0xa270 4 7 (-160344178163677) box27031_7_gram77 box27031_7_gram86
private theorem box27031_7_gram76_checked : box27031_7_gram76.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram76_run box27031_7_gram76_left_eq box27031_7_gram76_right_eq box27031_7_gram77_checked box27031_7_gram86_checked

private def box27031_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram75_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram95_run0 : Option (Grid 12) := box27031_7_gram95_run0Rows.map Grid.ofRows
private theorem box27031_7_gram95_run0_eq : (box27031_7_gram75_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram95_run0 := by decide +kernel

private theorem box27031_7_gram95_run : box27031_7_gram75_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram95_run0 :=
  box27031_7_gram95_run0_eq

private def box27031_7_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram95_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box27031_7_gram95_left : Option (Grid 12) := box27031_7_gram95_leftRows.map Grid.ofRows
private theorem box27031_7_gram95_left_eq : splitChild? row27031Orientation.signs box27031_7_gram95_run0 0 0 4 7 (-160344178163677) false = box27031_7_gram95_left := by decide +kernel

private def box27031_7_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram95_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box27031_7_gram95_right : Option (Grid 12) := box27031_7_gram95_rightRows.map Grid.ofRows
private theorem box27031_7_gram95_right_eq : splitChild? row27031Orientation.signs box27031_7_gram95_run0 0 0 4 7 (-160344178163677) true = box27031_7_gram95_right := by decide +kernel

private def box27031_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram95_left.bind (run row27031Orientation.signs 28 0x214021304210321042972197917492a1a9717431a13071302130a32091744273a27032707340703274313270734071307194703232707340))).map Grid.toRows)
private def box27031_7_gram96_run0 : Option (Grid 12) := box27031_7_gram96_run0Rows.map Grid.ofRows
private theorem box27031_7_gram96_run0_eq : (box27031_7_gram95_left.bind (run row27031Orientation.signs 28 0x214021304210321042972197917492a1a9717431a13071302130a32091744273a27032707340703274313270734071307194703232707340)) = box27031_7_gram96_run0 := by decide +kernel

private theorem box27031_7_gram96_run : box27031_7_gram95_left.bind (run row27031Orientation.signs 28 0x214021304210321042972197917492a1a9717431a13071302130a32091744273a27032707340703274313270734071307194703232707340) = box27031_7_gram96_run0 :=
  box27031_7_gram96_run0_eq

def box27031_7_gram96 : Tree 12 := .close 28 0x214021304210321042972197917492a1a9717431a13071302130a32091744273a27032707340703274313270734071307194703232707340
private theorem box27031_7_gram96_checked : box27031_7_gram96.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram95_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram96_run (by decide +kernel)

private def box27031_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram95_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_7_gram97_run0 : Option (Grid 12) := box27031_7_gram97_run0Rows.map Grid.ofRows
private theorem box27031_7_gram97_run0_eq : (box27031_7_gram95_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_7_gram97_run0 := by decide +kernel

private theorem box27031_7_gram97_run : box27031_7_gram95_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_7_gram97_run0 :=
  box27031_7_gram97_run0_eq

private def box27031_7_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram97_run0 0 0 0 10 (-135943077060231) false).map Grid.toRows)
private def box27031_7_gram97_left : Option (Grid 12) := box27031_7_gram97_leftRows.map Grid.ofRows
private theorem box27031_7_gram97_left_eq : splitChild? row27031Orientation.signs box27031_7_gram97_run0 0 0 0 10 (-135943077060231) false = box27031_7_gram97_left := by decide +kernel

private def box27031_7_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram97_run0 0 0 0 10 (-135943077060231) true).map Grid.toRows)
private def box27031_7_gram97_right : Option (Grid 12) := box27031_7_gram97_rightRows.map Grid.ofRows
private theorem box27031_7_gram97_right_eq : splitChild? row27031Orientation.signs box27031_7_gram97_run0 0 0 0 10 (-135943077060231) true = box27031_7_gram97_right := by decide +kernel

private def box27031_7_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram97_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310))).map Grid.toRows)
private def box27031_7_gram98_run0 : Option (Grid 12) := box27031_7_gram98_run0Rows.map Grid.ofRows
private theorem box27031_7_gram98_run0_eq : (box27031_7_gram97_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310)) = box27031_7_gram98_run0 := by decide +kernel

private theorem box27031_7_gram98_run : box27031_7_gram97_left.bind (run row27031Orientation.signs 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310) = box27031_7_gram98_run0 :=
  box27031_7_gram98_run0_eq

def box27031_7_gram98 : Tree 12 := .close 25 0x31202140421021433240429792a1423121303240429792a142312130a97432a021a0a4304230a130a32032a0a270a410a310
private theorem box27031_7_gram98_checked : box27031_7_gram98.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram97_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram98_run (by decide +kernel)

private def box27031_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram97_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310))).map Grid.toRows)
private def box27031_7_gram99_run0 : Option (Grid 12) := box27031_7_gram99_run0Rows.map Grid.ofRows
private theorem box27031_7_gram99_run0_eq : (box27031_7_gram97_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310)) = box27031_7_gram99_run0 := by decide +kernel

private theorem box27031_7_gram99_run : box27031_7_gram97_right.bind (run row27031Orientation.signs 4 0x427332a0a270a310) = box27031_7_gram99_run0 :=
  box27031_7_gram99_run0_eq

private def box27031_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram99_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram99_left : Option (Grid 12) := box27031_7_gram99_leftRows.map Grid.ofRows
private theorem box27031_7_gram99_left_eq : splitChild? row27031Orientation.signs box27031_7_gram99_run0 0 0 0 7 (183543774278826) false = box27031_7_gram99_left := by decide +kernel

private def box27031_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram99_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram99_right : Option (Grid 12) := box27031_7_gram99_rightRows.map Grid.ofRows
private theorem box27031_7_gram99_right_eq : splitChild? row27031Orientation.signs box27031_7_gram99_run0 0 0 0 7 (183543774278826) true = box27031_7_gram99_right := by decide +kernel

private def box27031_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram99_left.bind (run row27031Orientation.signs 7 0x4231a1302130a32032a0a370a270))).map Grid.toRows)
private def box27031_7_gram100_run0 : Option (Grid 12) := box27031_7_gram100_run0Rows.map Grid.ofRows
private theorem box27031_7_gram100_run0_eq : (box27031_7_gram99_left.bind (run row27031Orientation.signs 7 0x4231a1302130a32032a0a370a270)) = box27031_7_gram100_run0 := by decide +kernel

private theorem box27031_7_gram100_run : box27031_7_gram99_left.bind (run row27031Orientation.signs 7 0x4231a1302130a32032a0a370a270) = box27031_7_gram100_run0 :=
  box27031_7_gram100_run0_eq

private def box27031_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram100_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box27031_7_gram100_left : Option (Grid 12) := box27031_7_gram100_leftRows.map Grid.ofRows
private theorem box27031_7_gram100_left_eq : splitChild? row27031Orientation.signs box27031_7_gram100_run0 0 0 4 7 (-137144582048528) false = box27031_7_gram100_left := by decide +kernel

private def box27031_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram100_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box27031_7_gram100_right : Option (Grid 12) := box27031_7_gram100_rightRows.map Grid.ofRows
private theorem box27031_7_gram100_right_eq : splitChild? row27031Orientation.signs box27031_7_gram100_run0 0 0 4 7 (-137144582048528) true = box27031_7_gram100_right := by decide +kernel

private def box27031_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140))).map Grid.toRows)
private def box27031_7_gram101_run0 : Option (Grid 12) := box27031_7_gram101_run0Rows.map Grid.ofRows
private theorem box27031_7_gram101_run0_eq : (box27031_7_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140)) = box27031_7_gram101_run0 := by decide +kernel

private theorem box27031_7_gram101_run : box27031_7_gram100_left.bind (run row27031Orientation.signs 9 0x421042972197917492a1a971719491747140) = box27031_7_gram101_run0 :=
  box27031_7_gram101_run0_eq

def box27031_7_gram101 : Tree 12 := .close 9 0x421042972197917492a1a971719491747140
private theorem box27031_7_gram101_checked : box27031_7_gram101.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram100_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram101_run (by decide +kernel)

private def box27031_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram100_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140))).map Grid.toRows)
private def box27031_7_gram102_run0 : Option (Grid 12) := box27031_7_gram102_run0Rows.map Grid.ofRows
private theorem box27031_7_gram102_run0_eq : (box27031_7_gram100_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140)) = box27031_7_gram102_run0 := by decide +kernel

private theorem box27031_7_gram102_run : box27031_7_gram100_right.bind (run row27031Orientation.signs 5 0x429792a1a97142707140) = box27031_7_gram102_run0 :=
  box27031_7_gram102_run0_eq

def box27031_7_gram102 : Tree 12 := .close 5 0x429792a1a97142707140
private theorem box27031_7_gram102_checked : box27031_7_gram102.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram100_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram102_run (by decide +kernel)

def box27031_7_gram100 : Tree 12 := .split 7 0x4231a1302130a32032a0a370a270 4 7 (-137144582048528) box27031_7_gram101 box27031_7_gram102
private theorem box27031_7_gram100_checked : box27031_7_gram100.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram100_run box27031_7_gram100_left_eq box27031_7_gram100_right_eq box27031_7_gram101_checked box27031_7_gram102_checked

private def box27031_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram99_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a9714231a1302130917432a0a370a27071307320))).map Grid.toRows)
private def box27031_7_gram103_run0 : Option (Grid 12) := box27031_7_gram103_run0Rows.map Grid.ofRows
private theorem box27031_7_gram103_run0_eq : (box27031_7_gram99_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a9714231a1302130917432a0a370a27071307320)) = box27031_7_gram103_run0 := by decide +kernel

private theorem box27031_7_gram103_run : box27031_7_gram99_right.bind (run row27031Orientation.signs 14 0x43212140429792a1a9714231a1302130917432a0a370a27071307320) = box27031_7_gram103_run0 :=
  box27031_7_gram103_run0_eq

def box27031_7_gram103 : Tree 12 := .close 14 0x43212140429792a1a9714231a1302130917432a0a370a27071307320
private theorem box27031_7_gram103_checked : box27031_7_gram103.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram99_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram103_run (by decide +kernel)

def box27031_7_gram99 : Tree 12 := .split 4 0x427332a0a270a310 0 7 (183543774278826) box27031_7_gram100 box27031_7_gram103
private theorem box27031_7_gram99_checked : box27031_7_gram99.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram97_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram99_run box27031_7_gram99_left_eq box27031_7_gram99_right_eq box27031_7_gram100_checked box27031_7_gram103_checked

def box27031_7_gram97 : Tree 12 := .split 2 0x91747140 0 10 (-135943077060231) box27031_7_gram98 box27031_7_gram99
private theorem box27031_7_gram97_checked : box27031_7_gram97.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram95_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram97_run box27031_7_gram97_left_eq box27031_7_gram97_right_eq box27031_7_gram98_checked box27031_7_gram99_checked

def box27031_7_gram95 : Tree 12 := .split 1 0x7320 4 7 (-160344178163677) box27031_7_gram96 box27031_7_gram97
private theorem box27031_7_gram95_checked : box27031_7_gram95.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram95_run box27031_7_gram95_left_eq box27031_7_gram95_right_eq box27031_7_gram96_checked box27031_7_gram97_checked

def box27031_7_gram75 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27031_7_gram76 box27031_7_gram95
private theorem box27031_7_gram75_checked : box27031_7_gram75.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram75_run box27031_7_gram75_left_eq box27031_7_gram75_right_eq box27031_7_gram76_checked box27031_7_gram95_checked

def box27031_7_gram67 : Tree 12 := .split 1 0x7194 0 10 (-159543174838146) box27031_7_gram68 box27031_7_gram75
private theorem box27031_7_gram67_checked : box27031_7_gram67.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram67_run box27031_7_gram67_left_eq box27031_7_gram67_right_eq box27031_7_gram68_checked box27031_7_gram75_checked

private theorem box27031_7_gram104_run : box27031_7_gram66_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram66_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram66_right

private def box27031_7_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram66_right 0 0 0 10 (-159543174838146) false).map Grid.toRows)
private def box27031_7_gram104_left : Option (Grid 12) := box27031_7_gram104_leftRows.map Grid.ofRows
private theorem box27031_7_gram104_left_eq : splitChild? row27031Orientation.signs box27031_7_gram66_right 0 0 0 10 (-159543174838146) false = box27031_7_gram104_left := by decide +kernel

private def box27031_7_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram66_right 0 0 0 10 (-159543174838146) true).map Grid.toRows)
private def box27031_7_gram104_right : Option (Grid 12) := box27031_7_gram104_rightRows.map Grid.ofRows
private theorem box27031_7_gram104_right_eq : splitChild? row27031Orientation.signs box27031_7_gram66_right 0 0 0 10 (-159543174838146) true = box27031_7_gram104_right := by decide +kernel

private def box27031_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram104_left.bind (run row27031Orientation.signs 26 0x423132505210213042513250521021303250521021303250521021303250521021303250a2305410521050a1a341a130a320a410))).map Grid.toRows)
private def box27031_7_gram105_run0 : Option (Grid 12) := box27031_7_gram105_run0Rows.map Grid.ofRows
private theorem box27031_7_gram105_run0_eq : (box27031_7_gram104_left.bind (run row27031Orientation.signs 26 0x423132505210213042513250521021303250521021303250521021303250521021303250a2305410521050a1a341a130a320a410)) = box27031_7_gram105_run0 := by decide +kernel

private theorem box27031_7_gram105_run : box27031_7_gram104_left.bind (run row27031Orientation.signs 26 0x423132505210213042513250521021303250521021303250521021303250521021303250a2305410521050a1a341a130a320a410) = box27031_7_gram105_run0 :=
  box27031_7_gram105_run0_eq

private def box27031_7_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram105_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram105_left : Option (Grid 12) := box27031_7_gram105_leftRows.map Grid.ofRows
private theorem box27031_7_gram105_left_eq : splitChild? row27031Orientation.signs box27031_7_gram105_run0 0 0 0 7 (160344178163677) false = box27031_7_gram105_left := by decide +kernel

private def box27031_7_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram105_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram105_right : Option (Grid 12) := box27031_7_gram105_rightRows.map Grid.ofRows
private theorem box27031_7_gram105_right_eq : splitChild? row27031Orientation.signs box27031_7_gram105_run0 0 0 0 7 (160344178163677) true = box27031_7_gram105_right := by decide +kernel

private def box27031_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram105_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270))).map Grid.toRows)
private def box27031_7_gram106_run0 : Option (Grid 12) := box27031_7_gram106_run0Rows.map Grid.ofRows
private theorem box27031_7_gram106_run0_eq : (box27031_7_gram105_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270)) = box27031_7_gram106_run0 := by decide +kernel

private theorem box27031_7_gram106_run : box27031_7_gram105_left.bind (run row27031Orientation.signs 7 0x742042a7a431a130a320a2704270) = box27031_7_gram106_run0 :=
  box27031_7_gram106_run0_eq

def box27031_7_gram106 : Tree 12 := .close 7 0x742042a7a431a130a320a2704270
private theorem box27031_7_gram106_checked : box27031_7_gram106.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram105_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram106_run (by decide +kernel)

private def box27031_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram105_right.bind (run row27031Orientation.signs 16 0xa043a472a372423173a032a0a230a320732042a732a7a37273a0a370a2707320))).map Grid.toRows)
private def box27031_7_gram107_run0 : Option (Grid 12) := box27031_7_gram107_run0Rows.map Grid.ofRows
private theorem box27031_7_gram107_run0_eq : (box27031_7_gram105_right.bind (run row27031Orientation.signs 16 0xa043a472a372423173a032a0a230a320732042a732a7a37273a0a370a2707320)) = box27031_7_gram107_run0 := by decide +kernel

private theorem box27031_7_gram107_run : box27031_7_gram105_right.bind (run row27031Orientation.signs 16 0xa043a472a372423173a032a0a230a320732042a732a7a37273a0a370a2707320) = box27031_7_gram107_run0 :=
  box27031_7_gram107_run0_eq

def box27031_7_gram107 : Tree 12 := .close 16 0xa043a472a372423173a032a0a230a320732042a732a7a37273a0a370a2707320
private theorem box27031_7_gram107_checked : box27031_7_gram107.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram105_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram107_run (by decide +kernel)

def box27031_7_gram105 : Tree 12 := .split 26 0x423132505210213042513250521021303250521021303250521021303250521021303250a2305410521050a1a341a130a320a410 0 7 (160344178163677) box27031_7_gram106 box27031_7_gram107
private theorem box27031_7_gram105_checked : box27031_7_gram105.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram104_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram105_run box27031_7_gram105_left_eq box27031_7_gram105_right_eq box27031_7_gram106_checked box27031_7_gram107_checked

private def box27031_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram104_right.bind (run row27031Orientation.signs 2 0xa410a310))).map Grid.toRows)
private def box27031_7_gram108_run0 : Option (Grid 12) := box27031_7_gram108_run0Rows.map Grid.ofRows
private theorem box27031_7_gram108_run0_eq : (box27031_7_gram104_right.bind (run row27031Orientation.signs 2 0xa410a310)) = box27031_7_gram108_run0 := by decide +kernel

private theorem box27031_7_gram108_run : box27031_7_gram104_right.bind (run row27031Orientation.signs 2 0xa410a310) = box27031_7_gram108_run0 :=
  box27031_7_gram108_run0_eq

private def box27031_7_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram108_run0 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram108_left : Option (Grid 12) := box27031_7_gram108_leftRows.map Grid.ofRows
private theorem box27031_7_gram108_left_eq : splitChild? row27031Orientation.signs box27031_7_gram108_run0 0 0 0 7 (160344178163677) false = box27031_7_gram108_left := by decide +kernel

private def box27031_7_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram108_run0 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram108_right : Option (Grid 12) := box27031_7_gram108_rightRows.map Grid.ofRows
private theorem box27031_7_gram108_right_eq : splitChild? row27031Orientation.signs box27031_7_gram108_run0 0 0 0 7 (160344178163677) true = box27031_7_gram108_right := by decide +kernel

private def box27031_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270))).map Grid.toRows)
private def box27031_7_gram109_run0 : Option (Grid 12) := box27031_7_gram109_run0Rows.map Grid.ofRows
private theorem box27031_7_gram109_run0_eq : (box27031_7_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270)) = box27031_7_gram109_run0 := by decide +kernel

private theorem box27031_7_gram109_run : box27031_7_gram108_left.bind (run row27031Orientation.signs 3 0x423032a0a270) = box27031_7_gram109_run0 :=
  box27031_7_gram109_run0_eq

private def box27031_7_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram109_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram109_left : Option (Grid 12) := box27031_7_gram109_leftRows.map Grid.ofRows
private theorem box27031_7_gram109_left_eq : splitChild? row27031Orientation.signs box27031_7_gram109_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram109_left := by decide +kernel

private def box27031_7_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram109_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram109_right : Option (Grid 12) := box27031_7_gram109_rightRows.map Grid.ofRows
private theorem box27031_7_gram109_right_eq : splitChild? row27031Orientation.signs box27031_7_gram109_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram109_right := by decide +kernel

private theorem box27031_7_gram110_run : box27031_7_gram109_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram109_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram109_left

private def box27031_7_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram109_left 0 0 0 10 (-135943077060231) false).map Grid.toRows)
private def box27031_7_gram110_left : Option (Grid 12) := box27031_7_gram110_leftRows.map Grid.ofRows
private theorem box27031_7_gram110_left_eq : splitChild? row27031Orientation.signs box27031_7_gram109_left 0 0 0 10 (-135943077060231) false = box27031_7_gram110_left := by decide +kernel

private def box27031_7_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram109_left 0 0 0 10 (-135943077060231) true).map Grid.toRows)
private def box27031_7_gram110_right : Option (Grid 12) := box27031_7_gram110_rightRows.map Grid.ofRows
private theorem box27031_7_gram110_right_eq : splitChild? row27031Orientation.signs box27031_7_gram109_left 0 0 0 10 (-135943077060231) true = box27031_7_gram110_right := by decide +kernel

private def box27031_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram110_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310))).map Grid.toRows)
private def box27031_7_gram111_run0 : Option (Grid 12) := box27031_7_gram111_run0Rows.map Grid.ofRows
private theorem box27031_7_gram111_run0_eq : (box27031_7_gram110_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310)) = box27031_7_gram111_run0 := by decide +kernel

private theorem box27031_7_gram111_run : box27031_7_gram110_left.bind (run row27031Orientation.signs 11 0x432142704230213042a732a0a470a430a230a320a310) = box27031_7_gram111_run0 :=
  box27031_7_gram111_run0_eq

def box27031_7_gram111 : Tree 12 := .close 11 0x432142704230213042a732a0a470a430a230a320a310
private theorem box27031_7_gram111_checked : box27031_7_gram111.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram110_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram111_run (by decide +kernel)

private def box27031_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram110_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470))).map Grid.toRows)
private def box27031_7_gram112_run0 : Option (Grid 12) := box27031_7_gram112_run0Rows.map Grid.ofRows
private theorem box27031_7_gram112_run0_eq : (box27031_7_gram110_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470)) = box27031_7_gram112_run0 := by decide +kernel

private theorem box27031_7_gram112_run : box27031_7_gram110_right.bind (run row27031Orientation.signs 9 0x7042423132a0a3404230213042a732a0a470) = box27031_7_gram112_run0 :=
  box27031_7_gram112_run0_eq

def box27031_7_gram112 : Tree 12 := .close 9 0x7042423132a0a3404230213042a732a0a470
private theorem box27031_7_gram112_checked : box27031_7_gram112.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram110_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram112_run (by decide +kernel)

def box27031_7_gram110 : Tree 12 := .split 0 0x0 0 10 (-135943077060231) box27031_7_gram111 box27031_7_gram112
private theorem box27031_7_gram110_checked : box27031_7_gram110.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram109_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram110_run box27031_7_gram110_left_eq box27031_7_gram110_right_eq box27031_7_gram111_checked box27031_7_gram112_checked

private def box27031_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram109_right.bind (run row27031Orientation.signs 9 0x40323241423132a04270a340742042a7a470))).map Grid.toRows)
private def box27031_7_gram113_run0 : Option (Grid 12) := box27031_7_gram113_run0Rows.map Grid.ofRows
private theorem box27031_7_gram113_run0_eq : (box27031_7_gram109_right.bind (run row27031Orientation.signs 9 0x40323241423132a04270a340742042a7a470)) = box27031_7_gram113_run0 := by decide +kernel

private theorem box27031_7_gram113_run : box27031_7_gram109_right.bind (run row27031Orientation.signs 9 0x40323241423132a04270a340742042a7a470) = box27031_7_gram113_run0 :=
  box27031_7_gram113_run0_eq

def box27031_7_gram113 : Tree 12 := .close 9 0x40323241423132a04270a340742042a7a470
private theorem box27031_7_gram113_checked : box27031_7_gram113.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram109_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram113_run (by decide +kernel)

def box27031_7_gram109 : Tree 12 := .split 3 0x423032a0a270 4 7 (-67545793703079) box27031_7_gram110 box27031_7_gram113
private theorem box27031_7_gram109_checked : box27031_7_gram109.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram108_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram109_run box27031_7_gram109_left_eq box27031_7_gram109_right_eq box27031_7_gram110_checked box27031_7_gram113_checked

private def box27031_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram108_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320))).map Grid.toRows)
private def box27031_7_gram114_run0 : Option (Grid 12) := box27031_7_gram114_run0Rows.map Grid.ofRows
private theorem box27031_7_gram114_run0_eq : (box27031_7_gram108_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320)) = box27031_7_gram114_run0 := by decide +kernel

private theorem box27031_7_gram114_run : box27031_7_gram108_right.bind (run row27031Orientation.signs 5 0x423032a0a320a2707320) = box27031_7_gram114_run0 :=
  box27031_7_gram114_run0_eq

private def box27031_7_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram114_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram114_left : Option (Grid 12) := box27031_7_gram114_leftRows.map Grid.ofRows
private theorem box27031_7_gram114_left_eq : splitChild? row27031Orientation.signs box27031_7_gram114_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram114_left := by decide +kernel

private def box27031_7_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram114_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram114_right : Option (Grid 12) := box27031_7_gram114_rightRows.map Grid.ofRows
private theorem box27031_7_gram114_right_eq : splitChild? row27031Orientation.signs box27031_7_gram114_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram114_right := by decide +kernel

private theorem box27031_7_gram115_run : box27031_7_gram114_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram114_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram114_left

private def box27031_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram114_left 0 0 0 10 (-135943077060231) false).map Grid.toRows)
private def box27031_7_gram115_left : Option (Grid 12) := box27031_7_gram115_leftRows.map Grid.ofRows
private theorem box27031_7_gram115_left_eq : splitChild? row27031Orientation.signs box27031_7_gram114_left 0 0 0 10 (-135943077060231) false = box27031_7_gram115_left := by decide +kernel

private def box27031_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram114_left 0 0 0 10 (-135943077060231) true).map Grid.toRows)
private def box27031_7_gram115_right : Option (Grid 12) := box27031_7_gram115_rightRows.map Grid.ofRows
private theorem box27031_7_gram115_right_eq : splitChild? row27031Orientation.signs box27031_7_gram114_left 0 0 0 10 (-135943077060231) true = box27031_7_gram115_right := by decide +kernel

private def box27031_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram115_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27442313240213074204297214392a14231324021307420a974917471324231324071402130742071204231324021304231324021304231324021304231324042a7423121a0a430a1302130a32073a032a0a270a230a320a410a310))).map Grid.toRows)
private def box27031_7_gram116_run0 : Option (Grid 12) := box27031_7_gram116_run0Rows.map Grid.ofRows
private theorem box27031_7_gram116_run0_eq : (box27031_7_gram115_left.bind (run row27031Orientation.signs 32 0x429792a4a974a27442313240213074204297214392a14231324021307420a974917471324231324071402130742071204231324021304231324021304231324021304231324042a7423121a0a430a1302130a32073a032a0a270a230a320a410a310)) = box27031_7_gram116_run0 := by decide +kernel

private def box27031_7_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram116_run0.bind (run row27031Orientation.signs 17 0x429792a4a974a27442313240213074204297214392a14231324021307420a9749174))).map Grid.toRows)
private def box27031_7_gram116_run32 : Option (Grid 12) := box27031_7_gram116_run32Rows.map Grid.ofRows
private theorem box27031_7_gram116_run32_eq : (box27031_7_gram116_run0.bind (run row27031Orientation.signs 17 0x429792a4a974a27442313240213074204297214392a14231324021307420a9749174)) = box27031_7_gram116_run32 := by decide +kernel

private theorem box27031_7_gram116_run : box27031_7_gram115_left.bind (run row27031Orientation.signs 49 0x429792a4a974a27442313240213074204297214392a14231324021307420a974917471324231324071402130742071204231324021304231324021304231324021304231324042a7423121a0a430a1302130a32073a032a0a270a230a320a410a310) = box27031_7_gram116_run32 :=
  run_from_eq row27031Orientation.signs 32 17 0x429792a4a974a27442313240213074204297214392a14231324021307420a974917471324231324071402130742071204231324021304231324021304231324021304231324042a7423121a0a430a1302130a32073a032a0a270a230a320a410a310 box27031_7_gram116_run0_eq (box27031_7_gram116_run32_eq)

def box27031_7_gram116 : Tree 12 := .close 49 0x429792a4a974a27442313240213074204297214392a14231324021307420a974917471324231324071402130742071204231324021304231324021304231324021304231324042a7423121a0a430a1302130a32073a032a0a270a230a320a410a310
private theorem box27031_7_gram116_checked : box27031_7_gram116.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram116_run (by decide +kernel)

private def box27031_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram115_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310))).map Grid.toRows)
private def box27031_7_gram117_run0 : Option (Grid 12) := box27031_7_gram117_run0Rows.map Grid.ofRows
private theorem box27031_7_gram117_run0_eq : (box27031_7_gram115_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310)) = box27031_7_gram117_run0 := by decide +kernel

private theorem box27031_7_gram117_run : box27031_7_gram115_right.bind (run row27031Orientation.signs 7 0x42314230a13073a032a0a410a310) = box27031_7_gram117_run0 :=
  box27031_7_gram117_run0_eq

private def box27031_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram117_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram117_left : Option (Grid 12) := box27031_7_gram117_leftRows.map Grid.ofRows
private theorem box27031_7_gram117_left_eq : splitChild? row27031Orientation.signs box27031_7_gram117_run0 0 0 0 7 (183543774278826) false = box27031_7_gram117_left := by decide +kernel

private def box27031_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram117_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram117_right : Option (Grid 12) := box27031_7_gram117_rightRows.map Grid.ofRows
private theorem box27031_7_gram117_right_eq : splitChild? row27031Orientation.signs box27031_7_gram117_run0 0 0 0 7 (183543774278826) true = box27031_7_gram117_right := by decide +kernel

private def box27031_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram117_left.bind (run row27031Orientation.signs 17 0x947292a1a97174a042a071a021a0a470a1309174a074a471a370a270734071407130))).map Grid.toRows)
private def box27031_7_gram118_run0 : Option (Grid 12) := box27031_7_gram118_run0Rows.map Grid.ofRows
private theorem box27031_7_gram118_run0_eq : (box27031_7_gram117_left.bind (run row27031Orientation.signs 17 0x947292a1a97174a042a071a021a0a470a1309174a074a471a370a270734071407130)) = box27031_7_gram118_run0 := by decide +kernel

private theorem box27031_7_gram118_run : box27031_7_gram117_left.bind (run row27031Orientation.signs 17 0x947292a1a97174a042a071a021a0a470a1309174a074a471a370a270734071407130) = box27031_7_gram118_run0 :=
  box27031_7_gram118_run0_eq

def box27031_7_gram118 : Tree 12 := .close 17 0x947292a1a97174a042a071a021a0a470a1309174a074a471a370a270734071407130
private theorem box27031_7_gram118_checked : box27031_7_gram118.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram117_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram118_run (by decide +kernel)

private def box27031_7_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram117_right.bind (run row27031Orientation.signs 18 0x7420429792a1a9717140a13071302130917473a032a0a370a27042707340714071307320))).map Grid.toRows)
private def box27031_7_gram119_run0 : Option (Grid 12) := box27031_7_gram119_run0Rows.map Grid.ofRows
private theorem box27031_7_gram119_run0_eq : (box27031_7_gram117_right.bind (run row27031Orientation.signs 18 0x7420429792a1a9717140a13071302130917473a032a0a370a27042707340714071307320)) = box27031_7_gram119_run0 := by decide +kernel

private theorem box27031_7_gram119_run : box27031_7_gram117_right.bind (run row27031Orientation.signs 18 0x7420429792a1a9717140a13071302130917473a032a0a370a27042707340714071307320) = box27031_7_gram119_run0 :=
  box27031_7_gram119_run0_eq

def box27031_7_gram119 : Tree 12 := .close 18 0x7420429792a1a9717140a13071302130917473a032a0a370a27042707340714071307320
private theorem box27031_7_gram119_checked : box27031_7_gram119.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram117_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram119_run (by decide +kernel)

def box27031_7_gram117 : Tree 12 := .split 7 0x42314230a13073a032a0a410a310 0 7 (183543774278826) box27031_7_gram118 box27031_7_gram119
private theorem box27031_7_gram117_checked : box27031_7_gram117.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram115_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram117_run box27031_7_gram117_left_eq box27031_7_gram117_right_eq box27031_7_gram118_checked box27031_7_gram119_checked

def box27031_7_gram115 : Tree 12 := .split 0 0x0 0 10 (-135943077060231) box27031_7_gram116 box27031_7_gram117
private theorem box27031_7_gram115_checked : box27031_7_gram115.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram114_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram115_run box27031_7_gram115_left_eq box27031_7_gram115_right_eq box27031_7_gram116_checked box27031_7_gram117_checked

private def box27031_7_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram114_right.bind (run row27031Orientation.signs 10 0x432042103210214332a0a3403240214042a7a470))).map Grid.toRows)
private def box27031_7_gram120_run0 : Option (Grid 12) := box27031_7_gram120_run0Rows.map Grid.ofRows
private theorem box27031_7_gram120_run0_eq : (box27031_7_gram114_right.bind (run row27031Orientation.signs 10 0x432042103210214332a0a3403240214042a7a470)) = box27031_7_gram120_run0 := by decide +kernel

private theorem box27031_7_gram120_run : box27031_7_gram114_right.bind (run row27031Orientation.signs 10 0x432042103210214332a0a3403240214042a7a470) = box27031_7_gram120_run0 :=
  box27031_7_gram120_run0_eq

def box27031_7_gram120 : Tree 12 := .close 10 0x432042103210214332a0a3403240214042a7a470
private theorem box27031_7_gram120_checked : box27031_7_gram120.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram114_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram120_run (by decide +kernel)

def box27031_7_gram114 : Tree 12 := .split 5 0x423032a0a320a2707320 4 7 (-67545793703079) box27031_7_gram115 box27031_7_gram120
private theorem box27031_7_gram114_checked : box27031_7_gram114.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram108_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram114_run box27031_7_gram114_left_eq box27031_7_gram114_right_eq box27031_7_gram115_checked box27031_7_gram120_checked

def box27031_7_gram108 : Tree 12 := .split 2 0xa410a310 0 7 (160344178163677) box27031_7_gram109 box27031_7_gram114
private theorem box27031_7_gram108_checked : box27031_7_gram108.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram104_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram108_run box27031_7_gram108_left_eq box27031_7_gram108_right_eq box27031_7_gram109_checked box27031_7_gram114_checked

def box27031_7_gram104 : Tree 12 := .split 0 0x0 0 10 (-159543174838146) box27031_7_gram105 box27031_7_gram108
private theorem box27031_7_gram104_checked : box27031_7_gram104.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram66_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram104_run box27031_7_gram104_left_eq box27031_7_gram104_right_eq box27031_7_gram105_checked box27031_7_gram108_checked

def box27031_7_gram66 : Tree 12 := .split 1 0x7320 4 7 (-113944985933378) box27031_7_gram67 box27031_7_gram104
theorem box27031_7_gram66_checked : box27031_7_gram66.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram66_run box27031_7_gram66_left_eq box27031_7_gram66_right_eq box27031_7_gram67_checked box27031_7_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
