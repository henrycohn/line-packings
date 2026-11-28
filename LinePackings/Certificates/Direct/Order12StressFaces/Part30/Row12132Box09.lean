module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12132Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12132 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12132_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12132Pattern row12132Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12132_9_start : Option (Grid 12) := box12132_9_startRows.map Grid.ofRows
private theorem box12132_9_start_eq : (some (angleStart row12132Pattern row12132Cuts (207112806300908, 207482242207841))) = box12132_9_start := by decide +kernel

private def box12132_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_start.bind (run row12132Orientation.signs 12 0xa19491a4a1942130321091a4a194213032102130321051a4))).map Grid.toRows)
private def box12132_9_gram0_run0 : Option (Grid 12) := box12132_9_gram0_run0Rows.map Grid.ofRows
private theorem box12132_9_gram0_run0_eq : (box12132_9_start.bind (run row12132Orientation.signs 12 0xa19491a4a1942130321091a4a194213032102130321051a4)) = box12132_9_gram0_run0 := by decide +kernel

private theorem box12132_9_gram0_run : box12132_9_start.bind (run row12132Orientation.signs 12 0xa19491a4a1942130321091a4a194213032102130321051a4) = box12132_9_gram0_run0 :=
  box12132_9_gram0_run0_eq

private def box12132_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_run0 0 0 1 5 (19497467800419) false).map Grid.toRows)
private def box12132_9_gram0_left : Option (Grid 12) := box12132_9_gram0_leftRows.map Grid.ofRows
private theorem box12132_9_gram0_left_eq : splitChild? row12132Orientation.signs box12132_9_gram0_run0 0 0 1 5 (19497467800419) false = box12132_9_gram0_left := by decide +kernel

private def box12132_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_run0 0 0 1 5 (19497467800419) true).map Grid.toRows)
private def box12132_9_gram0_right : Option (Grid 12) := box12132_9_gram0_rightRows.map Grid.ofRows
private theorem box12132_9_gram0_right_eq : splitChild? row12132Orientation.signs box12132_9_gram0_run0 0 0 1 5 (19497467800419) true = box12132_9_gram0_right := by decide +kernel

private theorem box12132_9_gram1_run : box12132_9_gram0_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram0_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram0_left

private def box12132_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_left 0 0 1 5 (-74494919403292) false).map Grid.toRows)
private def box12132_9_gram1_left : Option (Grid 12) := box12132_9_gram1_leftRows.map Grid.ofRows
private theorem box12132_9_gram1_left_eq : splitChild? row12132Orientation.signs box12132_9_gram0_left 0 0 1 5 (-74494919403292) false = box12132_9_gram1_left := by decide +kernel

private def box12132_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_left 0 0 1 5 (-74494919403292) true).map Grid.toRows)
private def box12132_9_gram1_right : Option (Grid 12) := box12132_9_gram1_rightRows.map Grid.ofRows
private theorem box12132_9_gram1_right_eq : splitChild? row12132Orientation.signs box12132_9_gram0_left 0 0 1 5 (-74494919403292) true = box12132_9_gram1_right := by decide +kernel

private def box12132_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram1_left.bind (run row12132Orientation.signs 4 0x4031431040314051))).map Grid.toRows)
private def box12132_9_gram2_run0 : Option (Grid 12) := box12132_9_gram2_run0Rows.map Grid.ofRows
private theorem box12132_9_gram2_run0_eq : (box12132_9_gram1_left.bind (run row12132Orientation.signs 4 0x4031431040314051)) = box12132_9_gram2_run0 := by decide +kernel

private theorem box12132_9_gram2_run : box12132_9_gram1_left.bind (run row12132Orientation.signs 4 0x4031431040314051) = box12132_9_gram2_run0 :=
  box12132_9_gram2_run0_eq

private def box12132_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram2_run0 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box12132_9_gram2_left : Option (Grid 12) := box12132_9_gram2_leftRows.map Grid.ofRows
private theorem box12132_9_gram2_left_eq : splitChild? row12132Orientation.signs box12132_9_gram2_run0 0 0 3 10 (-115399824534878) false = box12132_9_gram2_left := by decide +kernel

private def box12132_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram2_run0 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box12132_9_gram2_right : Option (Grid 12) := box12132_9_gram2_rightRows.map Grid.ofRows
private theorem box12132_9_gram2_right_eq : splitChild? row12132Orientation.signs box12132_9_gram2_run0 0 0 3 10 (-115399824534878) true = box12132_9_gram2_right := by decide +kernel

private def box12132_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram2_left.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310))).map Grid.toRows)
private def box12132_9_gram3_run0 : Option (Grid 12) := box12132_9_gram3_run0Rows.map Grid.ofRows
private theorem box12132_9_gram3_run0_eq : (box12132_9_gram2_left.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310)) = box12132_9_gram3_run0 := by decide +kernel

private theorem box12132_9_gram3_run : box12132_9_gram2_left.bind (run row12132Orientation.signs 7 0xa154541050414031431040314310) = box12132_9_gram3_run0 :=
  box12132_9_gram3_run0_eq

private def box12132_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram3_run0 0 0 1 10 (71784221116760) false).map Grid.toRows)
private def box12132_9_gram3_left : Option (Grid 12) := box12132_9_gram3_leftRows.map Grid.ofRows
private theorem box12132_9_gram3_left_eq : splitChild? row12132Orientation.signs box12132_9_gram3_run0 0 0 1 10 (71784221116760) false = box12132_9_gram3_left := by decide +kernel

private def box12132_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram3_run0 0 0 1 10 (71784221116760) true).map Grid.toRows)
private def box12132_9_gram3_right : Option (Grid 12) := box12132_9_gram3_rightRows.map Grid.ofRows
private theorem box12132_9_gram3_right_eq : splitChild? row12132Orientation.signs box12132_9_gram3_run0 0 0 1 10 (71784221116760) true = box12132_9_gram3_right := by decide +kernel

private def box12132_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram3_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_9_gram4_run0 : Option (Grid 12) := box12132_9_gram4_run0Rows.map Grid.ofRows
private theorem box12132_9_gram4_run0_eq : (box12132_9_gram3_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_9_gram4_run0 := by decide +kernel

private theorem box12132_9_gram4_run : box12132_9_gram3_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_9_gram4_run0 :=
  box12132_9_gram4_run0_eq

private def box12132_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram4_run0 0 0 1 5 (-121491113005147) false).map Grid.toRows)
private def box12132_9_gram4_left : Option (Grid 12) := box12132_9_gram4_leftRows.map Grid.ofRows
private theorem box12132_9_gram4_left_eq : splitChild? row12132Orientation.signs box12132_9_gram4_run0 0 0 1 5 (-121491113005147) false = box12132_9_gram4_left := by decide +kernel

private def box12132_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram4_run0 0 0 1 5 (-121491113005147) true).map Grid.toRows)
private def box12132_9_gram4_right : Option (Grid 12) := box12132_9_gram4_rightRows.map Grid.ofRows
private theorem box12132_9_gram4_right_eq : splitChild? row12132Orientation.signs box12132_9_gram4_run0 0 0 1 5 (-121491113005147) true = box12132_9_gram4_right := by decide +kernel

private def box12132_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a575a4705475a1a051405150415410))).map Grid.toRows)
private def box12132_9_gram5_run0 : Option (Grid 12) := box12132_9_gram5_run0Rows.map Grid.ofRows
private theorem box12132_9_gram5_run0_eq : (box12132_9_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a575a4705475a1a051405150415410)) = box12132_9_gram5_run0 := by decide +kernel

private theorem box12132_9_gram5_run : box12132_9_gram4_left.bind (run row12132Orientation.signs 10 0x7430431070a575a4705475a1a051405150415410) = box12132_9_gram5_run0 :=
  box12132_9_gram5_run0_eq

def box12132_9_gram5 : Tree 12 := .close 10 0x7430431070a575a4705475a1a051405150415410
private theorem box12132_9_gram5_checked : box12132_9_gram5.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram5_run (by decide +kernel)

private def box12132_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram4_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751))).map Grid.toRows)
private def box12132_9_gram6_run0 : Option (Grid 12) := box12132_9_gram6_run0Rows.map Grid.ofRows
private theorem box12132_9_gram6_run0_eq : (box12132_9_gram4_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751)) = box12132_9_gram6_run0 := by decide +kernel

private theorem box12132_9_gram6_run : box12132_9_gram4_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751) = box12132_9_gram6_run0 :=
  box12132_9_gram6_run0_eq

def box12132_9_gram6 : Tree 12 := .close 7 0x91a7a19791a4a19497a191a79751
private theorem box12132_9_gram6_checked : box12132_9_gram6.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram6_run (by decide +kernel)

def box12132_9_gram4 : Tree 12 := .split 1 0x91a4 1 5 (-121491113005147) box12132_9_gram5 box12132_9_gram6
private theorem box12132_9_gram4_checked : box12132_9_gram4.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram4_run box12132_9_gram4_left_eq box12132_9_gram4_right_eq box12132_9_gram5_checked box12132_9_gram6_checked

private def box12132_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram3_right.bind (run row12132Orientation.signs 20 0x705275919571975170517541503154a091a591a451a4a15440a3508375a154a153a140a1a051a031))).map Grid.toRows)
private def box12132_9_gram7_run0 : Option (Grid 12) := box12132_9_gram7_run0Rows.map Grid.ofRows
private theorem box12132_9_gram7_run0_eq : (box12132_9_gram3_right.bind (run row12132Orientation.signs 20 0x705275919571975170517541503154a091a591a451a4a15440a3508375a154a153a140a1a051a031)) = box12132_9_gram7_run0 := by decide +kernel

private theorem box12132_9_gram7_run : box12132_9_gram3_right.bind (run row12132Orientation.signs 20 0x705275919571975170517541503154a091a591a451a4a15440a3508375a154a153a140a1a051a031) = box12132_9_gram7_run0 :=
  box12132_9_gram7_run0_eq

def box12132_9_gram7 : Tree 12 := .close 20 0x705275919571975170517541503154a091a591a451a4a15440a3508375a154a153a140a1a051a031
private theorem box12132_9_gram7_checked : box12132_9_gram7.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram7_run (by decide +kernel)

def box12132_9_gram3 : Tree 12 := .split 7 0xa154541050414031431040314310 1 10 (71784221116760) box12132_9_gram4 box12132_9_gram7
private theorem box12132_9_gram3_checked : box12132_9_gram3.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram3_run box12132_9_gram3_left_eq box12132_9_gram3_right_eq box12132_9_gram4_checked box12132_9_gram7_checked

private def box12132_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram2_right.bind (run row12132Orientation.signs 4 0xa154504140314310))).map Grid.toRows)
private def box12132_9_gram8_run0 : Option (Grid 12) := box12132_9_gram8_run0Rows.map Grid.ofRows
private theorem box12132_9_gram8_run0_eq : (box12132_9_gram2_right.bind (run row12132Orientation.signs 4 0xa154504140314310)) = box12132_9_gram8_run0 := by decide +kernel

private theorem box12132_9_gram8_run : box12132_9_gram2_right.bind (run row12132Orientation.signs 4 0xa154504140314310) = box12132_9_gram8_run0 :=
  box12132_9_gram8_run0_eq

private def box12132_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram8_run0 0 0 1 10 (71784221116760) false).map Grid.toRows)
private def box12132_9_gram8_left : Option (Grid 12) := box12132_9_gram8_leftRows.map Grid.ofRows
private theorem box12132_9_gram8_left_eq : splitChild? row12132Orientation.signs box12132_9_gram8_run0 0 0 1 10 (71784221116760) false = box12132_9_gram8_left := by decide +kernel

private def box12132_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram8_run0 0 0 1 10 (71784221116760) true).map Grid.toRows)
private def box12132_9_gram8_right : Option (Grid 12) := box12132_9_gram8_rightRows.map Grid.ofRows
private theorem box12132_9_gram8_right_eq : splitChild? row12132Orientation.signs box12132_9_gram8_run0 0 0 1 10 (71784221116760) true = box12132_9_gram8_right := by decide +kernel

private def box12132_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram8_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_9_gram9_run0 : Option (Grid 12) := box12132_9_gram9_run0Rows.map Grid.ofRows
private theorem box12132_9_gram9_run0_eq : (box12132_9_gram8_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_9_gram9_run0 := by decide +kernel

private theorem box12132_9_gram9_run : box12132_9_gram8_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_9_gram9_run0 :=
  box12132_9_gram9_run0_eq

private def box12132_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram9_run0 0 0 1 5 (-121491113005147) false).map Grid.toRows)
private def box12132_9_gram9_left : Option (Grid 12) := box12132_9_gram9_leftRows.map Grid.ofRows
private theorem box12132_9_gram9_left_eq : splitChild? row12132Orientation.signs box12132_9_gram9_run0 0 0 1 5 (-121491113005147) false = box12132_9_gram9_left := by decide +kernel

private def box12132_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram9_run0 0 0 1 5 (-121491113005147) true).map Grid.toRows)
private def box12132_9_gram9_right : Option (Grid 12) := box12132_9_gram9_rightRows.map Grid.ofRows
private theorem box12132_9_gram9_right_eq : splitChild? row12132Orientation.signs box12132_9_gram9_run0 0 0 1 5 (-121491113005147) true = box12132_9_gram9_right := by decide +kernel

private def box12132_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram9_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410))).map Grid.toRows)
private def box12132_9_gram10_run0 : Option (Grid 12) := box12132_9_gram10_run0Rows.map Grid.ofRows
private theorem box12132_9_gram10_run0_eq : (box12132_9_gram9_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410)) = box12132_9_gram10_run0 := by decide +kernel

private theorem box12132_9_gram10_run : box12132_9_gram9_left.bind (run row12132Orientation.signs 10 0x7430431070a57054a05140515041752121505410) = box12132_9_gram10_run0 :=
  box12132_9_gram10_run0_eq

def box12132_9_gram10 : Tree 12 := .close 10 0x7430431070a57054a05140515041752121505410
private theorem box12132_9_gram10_checked : box12132_9_gram10.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram10_run (by decide +kernel)

private def box12132_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram9_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751))).map Grid.toRows)
private def box12132_9_gram11_run0 : Option (Grid 12) := box12132_9_gram11_run0Rows.map Grid.ofRows
private theorem box12132_9_gram11_run0_eq : (box12132_9_gram9_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751)) = box12132_9_gram11_run0 := by decide +kernel

private theorem box12132_9_gram11_run : box12132_9_gram9_right.bind (run row12132Orientation.signs 7 0x91a7a19791a4a19497a191a79751) = box12132_9_gram11_run0 :=
  box12132_9_gram11_run0_eq

def box12132_9_gram11 : Tree 12 := .close 7 0x91a7a19791a4a19497a191a79751
private theorem box12132_9_gram11_checked : box12132_9_gram11.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram11_run (by decide +kernel)

def box12132_9_gram9 : Tree 12 := .split 1 0x91a4 1 5 (-121491113005147) box12132_9_gram10 box12132_9_gram11
private theorem box12132_9_gram9_checked : box12132_9_gram9.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram9_run box12132_9_gram9_left_eq box12132_9_gram9_right_eq box12132_9_gram10_checked box12132_9_gram11_checked

private def box12132_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1))).map Grid.toRows)
private def box12132_9_gram12_run0 : Option (Grid 12) := box12132_9_gram12_run0Rows.map Grid.ofRows
private theorem box12132_9_gram12_run0_eq : (box12132_9_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1)) = box12132_9_gram12_run0 := by decide +kernel

private theorem box12132_9_gram12_run : box12132_9_gram8_right.bind (run row12132Orientation.signs 10 0x715275919571975191a591a451a4a15475a154a1) = box12132_9_gram12_run0 :=
  box12132_9_gram12_run0_eq

def box12132_9_gram12 : Tree 12 := .close 10 0x715275919571975191a591a451a4a15475a154a1
private theorem box12132_9_gram12_checked : box12132_9_gram12.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram12_run (by decide +kernel)

def box12132_9_gram8 : Tree 12 := .split 4 0xa154504140314310 1 10 (71784221116760) box12132_9_gram9 box12132_9_gram12
private theorem box12132_9_gram8_checked : box12132_9_gram8.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram8_run box12132_9_gram8_left_eq box12132_9_gram8_right_eq box12132_9_gram9_checked box12132_9_gram12_checked

def box12132_9_gram2 : Tree 12 := .split 4 0x4031431040314051 3 10 (-115399824534878) box12132_9_gram3 box12132_9_gram8
private theorem box12132_9_gram2_checked : box12132_9_gram2.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram2_run box12132_9_gram2_left_eq box12132_9_gram2_right_eq box12132_9_gram3_checked box12132_9_gram8_checked

private def box12132_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram1_right.bind (run row12132Orientation.signs 1 0x5471))).map Grid.toRows)
private def box12132_9_gram13_run0 : Option (Grid 12) := box12132_9_gram13_run0Rows.map Grid.ofRows
private theorem box12132_9_gram13_run0_eq : (box12132_9_gram1_right.bind (run row12132Orientation.signs 1 0x5471)) = box12132_9_gram13_run0 := by decide +kernel

private theorem box12132_9_gram13_run : box12132_9_gram1_right.bind (run row12132Orientation.signs 1 0x5471) = box12132_9_gram13_run0 :=
  box12132_9_gram13_run0_eq

private def box12132_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram13_run0 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box12132_9_gram13_left : Option (Grid 12) := box12132_9_gram13_leftRows.map Grid.ofRows
private theorem box12132_9_gram13_left_eq : splitChild? row12132Orientation.signs box12132_9_gram13_run0 0 0 3 10 (-115399824534878) false = box12132_9_gram13_left := by decide +kernel

private def box12132_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram13_run0 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box12132_9_gram13_right : Option (Grid 12) := box12132_9_gram13_rightRows.map Grid.ofRows
private theorem box12132_9_gram13_right_eq : splitChild? row12132Orientation.signs box12132_9_gram13_run0 0 0 3 10 (-115399824534878) true = box12132_9_gram13_right := by decide +kernel

private def box12132_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram13_left.bind (run row12132Orientation.signs 2 0x9751a173))).map Grid.toRows)
private def box12132_9_gram14_run0 : Option (Grid 12) := box12132_9_gram14_run0Rows.map Grid.ofRows
private theorem box12132_9_gram14_run0_eq : (box12132_9_gram13_left.bind (run row12132Orientation.signs 2 0x9751a173)) = box12132_9_gram14_run0 := by decide +kernel

private theorem box12132_9_gram14_run : box12132_9_gram13_left.bind (run row12132Orientation.signs 2 0x9751a173) = box12132_9_gram14_run0 :=
  box12132_9_gram14_run0_eq

private def box12132_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram14_run0 0 0 1 10 (81182789141418) false).map Grid.toRows)
private def box12132_9_gram14_left : Option (Grid 12) := box12132_9_gram14_leftRows.map Grid.ofRows
private theorem box12132_9_gram14_left_eq : splitChild? row12132Orientation.signs box12132_9_gram14_run0 0 0 1 10 (81182789141418) false = box12132_9_gram14_left := by decide +kernel

private def box12132_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram14_run0 0 0 1 10 (81182789141418) true).map Grid.toRows)
private def box12132_9_gram14_right : Option (Grid 12) := box12132_9_gram14_rightRows.map Grid.ofRows
private theorem box12132_9_gram14_right_eq : splitChild? row12132Orientation.signs box12132_9_gram14_run0 0 0 1 10 (81182789141418) true = box12132_9_gram14_right := by decide +kernel

private def box12132_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram14_left.bind (run row12132Orientation.signs 6 0x71a991a4a19491a7975191a4))).map Grid.toRows)
private def box12132_9_gram15_run0 : Option (Grid 12) := box12132_9_gram15_run0Rows.map Grid.ofRows
private theorem box12132_9_gram15_run0_eq : (box12132_9_gram14_left.bind (run row12132Orientation.signs 6 0x71a991a4a19491a7975191a4)) = box12132_9_gram15_run0 := by decide +kernel

private theorem box12132_9_gram15_run : box12132_9_gram14_left.bind (run row12132Orientation.signs 6 0x71a991a4a19491a7975191a4) = box12132_9_gram15_run0 :=
  box12132_9_gram15_run0_eq

def box12132_9_gram15 : Tree 12 := .close 6 0x71a991a4a19491a7975191a4
private theorem box12132_9_gram15_checked : box12132_9_gram15.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram15_run (by decide +kernel)

private def box12132_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram14_right.bind (run row12132Orientation.signs 17 0x91a771a551a4a19497a393a17591a39154719751a1b993a791a451a4b1a375a1a371))).map Grid.toRows)
private def box12132_9_gram16_run0 : Option (Grid 12) := box12132_9_gram16_run0Rows.map Grid.ofRows
private theorem box12132_9_gram16_run0_eq : (box12132_9_gram14_right.bind (run row12132Orientation.signs 17 0x91a771a551a4a19497a393a17591a39154719751a1b993a791a451a4b1a375a1a371)) = box12132_9_gram16_run0 := by decide +kernel

private theorem box12132_9_gram16_run : box12132_9_gram14_right.bind (run row12132Orientation.signs 17 0x91a771a551a4a19497a393a17591a39154719751a1b993a791a451a4b1a375a1a371) = box12132_9_gram16_run0 :=
  box12132_9_gram16_run0_eq

def box12132_9_gram16 : Tree 12 := .close 17 0x91a771a551a4a19497a393a17591a39154719751a1b993a791a451a4b1a375a1a371
private theorem box12132_9_gram16_checked : box12132_9_gram16.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram16_run (by decide +kernel)

def box12132_9_gram14 : Tree 12 := .split 2 0x9751a173 1 10 (81182789141418) box12132_9_gram15 box12132_9_gram16
private theorem box12132_9_gram14_checked : box12132_9_gram14.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram14_run box12132_9_gram14_left_eq box12132_9_gram14_right_eq box12132_9_gram15_checked box12132_9_gram16_checked

private theorem box12132_9_gram17_run : box12132_9_gram13_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram13_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram13_right

private def box12132_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram13_right 0 0 1 10 (87915620161073) false).map Grid.toRows)
private def box12132_9_gram17_left : Option (Grid 12) := box12132_9_gram17_leftRows.map Grid.ofRows
private theorem box12132_9_gram17_left_eq : splitChild? row12132Orientation.signs box12132_9_gram13_right 0 0 1 10 (87915620161073) false = box12132_9_gram17_left := by decide +kernel

private def box12132_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram13_right 0 0 1 10 (87915620161073) true).map Grid.toRows)
private def box12132_9_gram17_right : Option (Grid 12) := box12132_9_gram17_rightRows.map Grid.ofRows
private theorem box12132_9_gram17_right_eq : splitChild? row12132Orientation.signs box12132_9_gram13_right 0 0 1 10 (87915620161073) true = box12132_9_gram17_right := by decide +kernel

private def box12132_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram17_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_9_gram18_run0 : Option (Grid 12) := box12132_9_gram18_run0Rows.map Grid.ofRows
private theorem box12132_9_gram18_run0_eq : (box12132_9_gram17_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_9_gram18_run0 := by decide +kernel

private theorem box12132_9_gram18_run : box12132_9_gram17_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_9_gram18_run0 :=
  box12132_9_gram18_run0_eq

private def box12132_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram18_run0 0 0 1 5 (-27498725801437) false).map Grid.toRows)
private def box12132_9_gram18_left : Option (Grid 12) := box12132_9_gram18_leftRows.map Grid.ofRows
private theorem box12132_9_gram18_left_eq : splitChild? row12132Orientation.signs box12132_9_gram18_run0 0 0 1 5 (-27498725801437) false = box12132_9_gram18_left := by decide +kernel

private def box12132_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram18_run0 0 0 1 5 (-27498725801437) true).map Grid.toRows)
private def box12132_9_gram18_right : Option (Grid 12) := box12132_9_gram18_rightRows.map Grid.ofRows
private theorem box12132_9_gram18_right_eq : splitChild? row12132Orientation.signs box12132_9_gram18_run0 0 0 1 5 (-27498725801437) true = box12132_9_gram18_right := by decide +kernel

private def box12132_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram18_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975175a1))).map Grid.toRows)
private def box12132_9_gram19_run0 : Option (Grid 12) := box12132_9_gram19_run0Rows.map Grid.ofRows
private theorem box12132_9_gram19_run0_eq : (box12132_9_gram18_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975175a1)) = box12132_9_gram19_run0 := by decide +kernel

private theorem box12132_9_gram19_run : box12132_9_gram18_left.bind (run row12132Orientation.signs 7 0x71a991a791a4a19491a7975175a1) = box12132_9_gram19_run0 :=
  box12132_9_gram19_run0_eq

def box12132_9_gram19 : Tree 12 := .close 7 0x71a991a791a4a19491a7975175a1
private theorem box12132_9_gram19_checked : box12132_9_gram19.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram19_run (by decide +kernel)

private def box12132_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram18_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751))).map Grid.toRows)
private def box12132_9_gram20_run0 : Option (Grid 12) := box12132_9_gram20_run0Rows.map Grid.ofRows
private theorem box12132_9_gram20_run0_eq : (box12132_9_gram18_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751)) = box12132_9_gram20_run0 := by decide +kernel

private theorem box12132_9_gram20_run : box12132_9_gram18_right.bind (run row12132Orientation.signs 6 0x71a991a791a4a19491a79751) = box12132_9_gram20_run0 :=
  box12132_9_gram20_run0_eq

def box12132_9_gram20 : Tree 12 := .close 6 0x71a991a791a4a19491a79751
private theorem box12132_9_gram20_checked : box12132_9_gram20.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram20_run (by decide +kernel)

def box12132_9_gram18 : Tree 12 := .split 1 0x91a4 1 5 (-27498725801437) box12132_9_gram19 box12132_9_gram20
private theorem box12132_9_gram18_checked : box12132_9_gram18.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram18_run box12132_9_gram18_left_eq box12132_9_gram18_right_eq box12132_9_gram19_checked box12132_9_gram20_checked

private def box12132_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4))).map Grid.toRows)
private def box12132_9_gram21_run0 : Option (Grid 12) := box12132_9_gram21_run0Rows.map Grid.ofRows
private theorem box12132_9_gram21_run0_eq : (box12132_9_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4)) = box12132_9_gram21_run0 := by decide +kernel

private theorem box12132_9_gram21_run : box12132_9_gram17_right.bind (run row12132Orientation.signs 3 0x51a4547151a4) = box12132_9_gram21_run0 :=
  box12132_9_gram21_run0_eq

def box12132_9_gram21 : Tree 12 := .close 3 0x51a4547151a4
private theorem box12132_9_gram21_checked : box12132_9_gram21.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram21_run (by decide +kernel)

def box12132_9_gram17 : Tree 12 := .split 0 0x0 1 10 (87915620161073) box12132_9_gram18 box12132_9_gram21
private theorem box12132_9_gram17_checked : box12132_9_gram17.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram17_run box12132_9_gram17_left_eq box12132_9_gram17_right_eq box12132_9_gram18_checked box12132_9_gram21_checked

def box12132_9_gram13 : Tree 12 := .split 1 0x5471 3 10 (-115399824534878) box12132_9_gram14 box12132_9_gram17
private theorem box12132_9_gram13_checked : box12132_9_gram13.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram13_run box12132_9_gram13_left_eq box12132_9_gram13_right_eq box12132_9_gram14_checked box12132_9_gram17_checked

def box12132_9_gram1 : Tree 12 := .split 0 0x0 1 5 (-74494919403292) box12132_9_gram2 box12132_9_gram13
private theorem box12132_9_gram1_checked : box12132_9_gram1.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram1_run box12132_9_gram1_left_eq box12132_9_gram1_right_eq box12132_9_gram2_checked box12132_9_gram13_checked

private theorem box12132_9_gram22_run : box12132_9_gram0_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram0_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram0_right

private def box12132_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_right 0 0 1 5 (113489855004130) false).map Grid.toRows)
private def box12132_9_gram22_left : Option (Grid 12) := box12132_9_gram22_leftRows.map Grid.ofRows
private theorem box12132_9_gram22_left_eq : splitChild? row12132Orientation.signs box12132_9_gram0_right 0 0 1 5 (113489855004130) false = box12132_9_gram22_left := by decide +kernel

private def box12132_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram0_right 0 0 1 5 (113489855004130) true).map Grid.toRows)
private def box12132_9_gram22_right : Option (Grid 12) := box12132_9_gram22_rightRows.map Grid.ofRows
private theorem box12132_9_gram22_right_eq : splitChild? row12132Orientation.signs box12132_9_gram0_right 0 0 1 5 (113489855004130) true = box12132_9_gram22_right := by decide +kernel

private theorem box12132_9_gram23_run : box12132_9_gram22_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram22_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram22_left

private def box12132_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram22_left 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box12132_9_gram23_left : Option (Grid 12) := box12132_9_gram23_leftRows.map Grid.ofRows
private theorem box12132_9_gram23_left_eq : splitChild? row12132Orientation.signs box12132_9_gram22_left 0 0 3 10 (-115399824534878) false = box12132_9_gram23_left := by decide +kernel

private def box12132_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram22_left 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box12132_9_gram23_right : Option (Grid 12) := box12132_9_gram23_rightRows.map Grid.ofRows
private theorem box12132_9_gram23_right_eq : splitChild? row12132Orientation.signs box12132_9_gram22_left 0 0 3 10 (-115399824534878) true = box12132_9_gram23_right := by decide +kernel

private theorem box12132_9_gram24_run : box12132_9_gram23_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram23_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram23_left

private def box12132_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram23_left 0 0 1 10 (81182789141418) false).map Grid.toRows)
private def box12132_9_gram24_left : Option (Grid 12) := box12132_9_gram24_leftRows.map Grid.ofRows
private theorem box12132_9_gram24_left_eq : splitChild? row12132Orientation.signs box12132_9_gram23_left 0 0 1 10 (81182789141418) false = box12132_9_gram24_left := by decide +kernel

private def box12132_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram23_left 0 0 1 10 (81182789141418) true).map Grid.toRows)
private def box12132_9_gram24_right : Option (Grid 12) := box12132_9_gram24_rightRows.map Grid.ofRows
private theorem box12132_9_gram24_right_eq : splitChild? row12132Orientation.signs box12132_9_gram23_left 0 0 1 10 (81182789141418) true = box12132_9_gram24_right := by decide +kernel

private def box12132_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram24_left.bind (run row12132Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12132_9_gram25_run0 : Option (Grid 12) := box12132_9_gram25_run0Rows.map Grid.ofRows
private theorem box12132_9_gram25_run0_eq : (box12132_9_gram24_left.bind (run row12132Orientation.signs 1 0x91a4)) = box12132_9_gram25_run0 := by decide +kernel

private theorem box12132_9_gram25_run : box12132_9_gram24_left.bind (run row12132Orientation.signs 1 0x91a4) = box12132_9_gram25_run0 :=
  box12132_9_gram25_run0_eq

private def box12132_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram25_run0 0 0 1 5 (66493661402274) false).map Grid.toRows)
private def box12132_9_gram25_left : Option (Grid 12) := box12132_9_gram25_leftRows.map Grid.ofRows
private theorem box12132_9_gram25_left_eq : splitChild? row12132Orientation.signs box12132_9_gram25_run0 0 0 1 5 (66493661402274) false = box12132_9_gram25_left := by decide +kernel

private def box12132_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram25_run0 0 0 1 5 (66493661402274) true).map Grid.toRows)
private def box12132_9_gram25_right : Option (Grid 12) := box12132_9_gram25_rightRows.map Grid.ofRows
private theorem box12132_9_gram25_right_eq : splitChild? row12132Orientation.signs box12132_9_gram25_run0 0 0 1 5 (66493661402274) true = box12132_9_gram25_right := by decide +kernel

private def box12132_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram25_left.bind (run row12132Orientation.signs 1 0x9751))).map Grid.toRows)
private def box12132_9_gram26_run0 : Option (Grid 12) := box12132_9_gram26_run0Rows.map Grid.ofRows
private theorem box12132_9_gram26_run0_eq : (box12132_9_gram25_left.bind (run row12132Orientation.signs 1 0x9751)) = box12132_9_gram26_run0 := by decide +kernel

private theorem box12132_9_gram26_run : box12132_9_gram25_left.bind (run row12132Orientation.signs 1 0x9751) = box12132_9_gram26_run0 :=
  box12132_9_gram26_run0_eq

private def box12132_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram26_run0 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box12132_9_gram26_left : Option (Grid 12) := box12132_9_gram26_leftRows.map Grid.ofRows
private theorem box12132_9_gram26_left_eq : splitChild? row12132Orientation.signs box12132_9_gram26_run0 0 0 3 10 (-161441033371360) false = box12132_9_gram26_left := by decide +kernel

private def box12132_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram26_run0 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box12132_9_gram26_right : Option (Grid 12) := box12132_9_gram26_rightRows.map Grid.ofRows
private theorem box12132_9_gram26_right_eq : splitChild? row12132Orientation.signs box12132_9_gram26_run0 0 0 3 10 (-161441033371360) true = box12132_9_gram26_right := by decide +kernel

private def box12132_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram26_left.bind (run row12132Orientation.signs 11 0xa1977195917591a4a19497a175a171a991a791a4a173))).map Grid.toRows)
private def box12132_9_gram27_run0 : Option (Grid 12) := box12132_9_gram27_run0Rows.map Grid.ofRows
private theorem box12132_9_gram27_run0_eq : (box12132_9_gram26_left.bind (run row12132Orientation.signs 11 0xa1977195917591a4a19497a175a171a991a791a4a173)) = box12132_9_gram27_run0 := by decide +kernel

private theorem box12132_9_gram27_run : box12132_9_gram26_left.bind (run row12132Orientation.signs 11 0xa1977195917591a4a19497a175a171a991a791a4a173) = box12132_9_gram27_run0 :=
  box12132_9_gram27_run0_eq

def box12132_9_gram27 : Tree 12 := .close 11 0xa1977195917591a4a19497a175a171a991a791a4a173
private theorem box12132_9_gram27_checked : box12132_9_gram27.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram27_run (by decide +kernel)

private theorem box12132_9_gram28_run : box12132_9_gram26_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram26_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram26_right

private def box12132_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram26_right 0 0 1 10 (52250098001666) false).map Grid.toRows)
private def box12132_9_gram28_left : Option (Grid 12) := box12132_9_gram28_leftRows.map Grid.ofRows
private theorem box12132_9_gram28_left_eq : splitChild? row12132Orientation.signs box12132_9_gram26_right 0 0 1 10 (52250098001666) false = box12132_9_gram28_left := by decide +kernel

private def box12132_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram26_right 0 0 1 10 (52250098001666) true).map Grid.toRows)
private def box12132_9_gram28_right : Option (Grid 12) := box12132_9_gram28_rightRows.map Grid.ofRows
private theorem box12132_9_gram28_right_eq : splitChild? row12132Orientation.signs box12132_9_gram26_right 0 0 1 10 (52250098001666) true = box12132_9_gram28_right := by decide +kernel

private def box12132_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram28_left.bind (run row12132Orientation.signs 6 0xa1977195917591a497a175a1))).map Grid.toRows)
private def box12132_9_gram29_run0 : Option (Grid 12) := box12132_9_gram29_run0Rows.map Grid.ofRows
private theorem box12132_9_gram29_run0_eq : (box12132_9_gram28_left.bind (run row12132Orientation.signs 6 0xa1977195917591a497a175a1)) = box12132_9_gram29_run0 := by decide +kernel

private theorem box12132_9_gram29_run : box12132_9_gram28_left.bind (run row12132Orientation.signs 6 0xa1977195917591a497a175a1) = box12132_9_gram29_run0 :=
  box12132_9_gram29_run0_eq

def box12132_9_gram29 : Tree 12 := .close 6 0xa1977195917591a497a175a1
private theorem box12132_9_gram29_checked : box12132_9_gram29.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram29_run (by decide +kernel)

private def box12132_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram28_right.bind (run row12132Orientation.signs 3 0x517475a154a1))).map Grid.toRows)
private def box12132_9_gram30_run0 : Option (Grid 12) := box12132_9_gram30_run0Rows.map Grid.ofRows
private theorem box12132_9_gram30_run0_eq : (box12132_9_gram28_right.bind (run row12132Orientation.signs 3 0x517475a154a1)) = box12132_9_gram30_run0 := by decide +kernel

private theorem box12132_9_gram30_run : box12132_9_gram28_right.bind (run row12132Orientation.signs 3 0x517475a154a1) = box12132_9_gram30_run0 :=
  box12132_9_gram30_run0_eq

def box12132_9_gram30 : Tree 12 := .close 3 0x517475a154a1
private theorem box12132_9_gram30_checked : box12132_9_gram30.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram30_run (by decide +kernel)

def box12132_9_gram28 : Tree 12 := .split 0 0x0 1 10 (52250098001666) box12132_9_gram29 box12132_9_gram30
private theorem box12132_9_gram28_checked : box12132_9_gram28.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram26_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram28_run box12132_9_gram28_left_eq box12132_9_gram28_right_eq box12132_9_gram29_checked box12132_9_gram30_checked

def box12132_9_gram26 : Tree 12 := .split 1 0x9751 3 10 (-161441033371360) box12132_9_gram27 box12132_9_gram28
private theorem box12132_9_gram26_checked : box12132_9_gram26.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram26_run box12132_9_gram26_left_eq box12132_9_gram26_right_eq box12132_9_gram27_checked box12132_9_gram28_checked

private theorem box12132_9_gram31_run : box12132_9_gram25_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram25_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram25_right

private def box12132_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram25_right 0 0 3 10 (-161441033371360) false).map Grid.toRows)
private def box12132_9_gram31_left : Option (Grid 12) := box12132_9_gram31_leftRows.map Grid.ofRows
private theorem box12132_9_gram31_left_eq : splitChild? row12132Orientation.signs box12132_9_gram25_right 0 0 3 10 (-161441033371360) false = box12132_9_gram31_left := by decide +kernel

private def box12132_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram25_right 0 0 3 10 (-161441033371360) true).map Grid.toRows)
private def box12132_9_gram31_right : Option (Grid 12) := box12132_9_gram31_rightRows.map Grid.ofRows
private theorem box12132_9_gram31_right_eq : splitChild? row12132Orientation.signs box12132_9_gram25_right 0 0 3 10 (-161441033371360) true = box12132_9_gram31_right := by decide +kernel

private def box12132_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram31_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031))).map Grid.toRows)
private def box12132_9_gram32_run0 : Option (Grid 12) := box12132_9_gram32_run0Rows.map Grid.ofRows
private theorem box12132_9_gram32_run0_eq : (box12132_9_gram31_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031)) = box12132_9_gram32_run0 := by decide +kernel

private theorem box12132_9_gram32_run : box12132_9_gram31_left.bind (run row12132Orientation.signs 6 0x75a3531053a750a2a251a031) = box12132_9_gram32_run0 :=
  box12132_9_gram32_run0_eq

private def box12132_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram32_run0 0 0 1 10 (47052741117340) false).map Grid.toRows)
private def box12132_9_gram32_left : Option (Grid 12) := box12132_9_gram32_leftRows.map Grid.ofRows
private theorem box12132_9_gram32_left_eq : splitChild? row12132Orientation.signs box12132_9_gram32_run0 0 0 1 10 (47052741117340) false = box12132_9_gram32_left := by decide +kernel

private def box12132_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram32_run0 0 0 1 10 (47052741117340) true).map Grid.toRows)
private def box12132_9_gram32_right : Option (Grid 12) := box12132_9_gram32_rightRows.map Grid.ofRows
private theorem box12132_9_gram32_right_eq : splitChild? row12132Orientation.signs box12132_9_gram32_run0 0 0 1 10 (47052741117340) true = box12132_9_gram32_right := by decide +kernel

private def box12132_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram32_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1))).map Grid.toRows)
private def box12132_9_gram33_run0 : Option (Grid 12) := box12132_9_gram33_run0Rows.map Grid.ofRows
private theorem box12132_9_gram33_run0_eq : (box12132_9_gram32_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1)) = box12132_9_gram33_run0 := by decide +kernel

private theorem box12132_9_gram33_run : box12132_9_gram32_left.bind (run row12132Orientation.signs 5 0x91a797a5719591a475a1) = box12132_9_gram33_run0 :=
  box12132_9_gram33_run0_eq

def box12132_9_gram33 : Tree 12 := .close 5 0x91a797a5719591a475a1
private theorem box12132_9_gram33_checked : box12132_9_gram33.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram33_run (by decide +kernel)

private def box12132_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram32_right.bind (run row12132Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12132_9_gram34_run0 : Option (Grid 12) := box12132_9_gram34_run0Rows.map Grid.ofRows
private theorem box12132_9_gram34_run0_eq : (box12132_9_gram32_right.bind (run row12132Orientation.signs 1 0xa031)) = box12132_9_gram34_run0 := by decide +kernel

private theorem box12132_9_gram34_run : box12132_9_gram32_right.bind (run row12132Orientation.signs 1 0xa031) = box12132_9_gram34_run0 :=
  box12132_9_gram34_run0_eq

def box12132_9_gram34 : Tree 12 := .close 1 0xa031
private theorem box12132_9_gram34_checked : box12132_9_gram34.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram34_run (by decide +kernel)

def box12132_9_gram32 : Tree 12 := .split 6 0x75a3531053a750a2a251a031 1 10 (47052741117340) box12132_9_gram33 box12132_9_gram34
private theorem box12132_9_gram32_checked : box12132_9_gram32.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram32_run box12132_9_gram32_left_eq box12132_9_gram32_right_eq box12132_9_gram33_checked box12132_9_gram34_checked

private theorem box12132_9_gram35_run : box12132_9_gram31_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram31_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram31_right

private def box12132_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram31_right 0 0 1 10 (52250098001666) false).map Grid.toRows)
private def box12132_9_gram35_left : Option (Grid 12) := box12132_9_gram35_leftRows.map Grid.ofRows
private theorem box12132_9_gram35_left_eq : splitChild? row12132Orientation.signs box12132_9_gram31_right 0 0 1 10 (52250098001666) false = box12132_9_gram35_left := by decide +kernel

private def box12132_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram31_right 0 0 1 10 (52250098001666) true).map Grid.toRows)
private def box12132_9_gram35_right : Option (Grid 12) := box12132_9_gram35_rightRows.map Grid.ofRows
private theorem box12132_9_gram35_right_eq : splitChild? row12132Orientation.signs box12132_9_gram31_right 0 0 1 10 (52250098001666) true = box12132_9_gram35_right := by decide +kernel

private def box12132_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram35_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251))).map Grid.toRows)
private def box12132_9_gram36_run0 : Option (Grid 12) := box12132_9_gram36_run0Rows.map Grid.ofRows
private theorem box12132_9_gram36_run0_eq : (box12132_9_gram35_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251)) = box12132_9_gram36_run0 := by decide +kernel

private theorem box12132_9_gram36_run : box12132_9_gram35_left.bind (run row12132Orientation.signs 11 0x71a991a797a575a175a353212130321021a591a4a251) = box12132_9_gram36_run0 :=
  box12132_9_gram36_run0_eq

def box12132_9_gram36 : Tree 12 := .close 11 0x71a991a797a575a175a353212130321021a591a4a251
private theorem box12132_9_gram36_checked : box12132_9_gram36.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram36_run (by decide +kernel)

private def box12132_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram35_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_9_gram37_run0 : Option (Grid 12) := box12132_9_gram37_run0Rows.map Grid.ofRows
private theorem box12132_9_gram37_run0_eq : (box12132_9_gram35_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_9_gram37_run0 := by decide +kernel

private theorem box12132_9_gram37_run : box12132_9_gram35_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_9_gram37_run0 :=
  box12132_9_gram37_run0_eq

def box12132_9_gram37 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_9_gram37_checked : box12132_9_gram37.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram37_run (by decide +kernel)

def box12132_9_gram35 : Tree 12 := .split 0 0x0 1 10 (52250098001666) box12132_9_gram36 box12132_9_gram37
private theorem box12132_9_gram35_checked : box12132_9_gram35.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram35_run box12132_9_gram35_left_eq box12132_9_gram35_right_eq box12132_9_gram36_checked box12132_9_gram37_checked

def box12132_9_gram31 : Tree 12 := .split 0 0x0 3 10 (-161441033371360) box12132_9_gram32 box12132_9_gram35
private theorem box12132_9_gram31_checked : box12132_9_gram31.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram31_run box12132_9_gram31_left_eq box12132_9_gram31_right_eq box12132_9_gram32_checked box12132_9_gram35_checked

def box12132_9_gram25 : Tree 12 := .split 1 0x91a4 1 5 (66493661402274) box12132_9_gram26 box12132_9_gram31
private theorem box12132_9_gram25_checked : box12132_9_gram25.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram25_run box12132_9_gram25_left_eq box12132_9_gram25_right_eq box12132_9_gram26_checked box12132_9_gram31_checked

private def box12132_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram24_right.bind (run row12132Orientation.signs 12 0x705275a17591a1b991a4ba94a194b1a3b49393a191a4a371))).map Grid.toRows)
private def box12132_9_gram38_run0 : Option (Grid 12) := box12132_9_gram38_run0Rows.map Grid.ofRows
private theorem box12132_9_gram38_run0_eq : (box12132_9_gram24_right.bind (run row12132Orientation.signs 12 0x705275a17591a1b991a4ba94a194b1a3b49393a191a4a371)) = box12132_9_gram38_run0 := by decide +kernel

private theorem box12132_9_gram38_run : box12132_9_gram24_right.bind (run row12132Orientation.signs 12 0x705275a17591a1b991a4ba94a194b1a3b49393a191a4a371) = box12132_9_gram38_run0 :=
  box12132_9_gram38_run0_eq

def box12132_9_gram38 : Tree 12 := .close 12 0x705275a17591a1b991a4ba94a194b1a3b49393a191a4a371
private theorem box12132_9_gram38_checked : box12132_9_gram38.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram38_run (by decide +kernel)

def box12132_9_gram24 : Tree 12 := .split 0 0x0 1 10 (81182789141418) box12132_9_gram25 box12132_9_gram38
private theorem box12132_9_gram24_checked : box12132_9_gram24.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram24_run box12132_9_gram24_left_eq box12132_9_gram24_right_eq box12132_9_gram25_checked box12132_9_gram38_checked

private theorem box12132_9_gram39_run : box12132_9_gram23_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram23_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram23_right

private def box12132_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram23_right 0 0 1 10 (88332934911542) false).map Grid.toRows)
private def box12132_9_gram39_left : Option (Grid 12) := box12132_9_gram39_leftRows.map Grid.ofRows
private theorem box12132_9_gram39_left_eq : splitChild? row12132Orientation.signs box12132_9_gram23_right 0 0 1 10 (88332934911542) false = box12132_9_gram39_left := by decide +kernel

private def box12132_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram23_right 0 0 1 10 (88332934911542) true).map Grid.toRows)
private def box12132_9_gram39_right : Option (Grid 12) := box12132_9_gram39_rightRows.map Grid.ofRows
private theorem box12132_9_gram39_right_eq : splitChild? row12132Orientation.signs box12132_9_gram23_right 0 0 1 10 (88332934911542) true = box12132_9_gram39_right := by decide +kernel

private theorem box12132_9_gram40_run : box12132_9_gram39_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram39_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram39_left

private def box12132_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram39_left 0 0 1 5 (66493661402274) false).map Grid.toRows)
private def box12132_9_gram40_left : Option (Grid 12) := box12132_9_gram40_leftRows.map Grid.ofRows
private theorem box12132_9_gram40_left_eq : splitChild? row12132Orientation.signs box12132_9_gram39_left 0 0 1 5 (66493661402274) false = box12132_9_gram40_left := by decide +kernel

private def box12132_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram39_left 0 0 1 5 (66493661402274) true).map Grid.toRows)
private def box12132_9_gram40_right : Option (Grid 12) := box12132_9_gram40_rightRows.map Grid.ofRows
private theorem box12132_9_gram40_right_eq : splitChild? row12132Orientation.signs box12132_9_gram39_left 0 0 1 5 (66493661402274) true = box12132_9_gram40_right := by decide +kernel

private theorem box12132_9_gram41_run : box12132_9_gram40_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram40_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram40_left

private def box12132_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram40_left 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12132_9_gram41_left : Option (Grid 12) := box12132_9_gram41_leftRows.map Grid.ofRows
private theorem box12132_9_gram41_left_eq : splitChild? row12132Orientation.signs box12132_9_gram40_left 0 0 3 10 (-69358615698396) false = box12132_9_gram41_left := by decide +kernel

private def box12132_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram40_left 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12132_9_gram41_right : Option (Grid 12) := box12132_9_gram41_rightRows.map Grid.ofRows
private theorem box12132_9_gram41_right_eq : splitChild? row12132Orientation.signs box12132_9_gram40_left 0 0 3 10 (-69358615698396) true = box12132_9_gram41_right := by decide +kernel

private theorem box12132_9_gram42_run : box12132_9_gram41_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram41_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram41_left

private def box12132_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram41_left 0 0 1 10 (55825170886728) false).map Grid.toRows)
private def box12132_9_gram42_left : Option (Grid 12) := box12132_9_gram42_leftRows.map Grid.ofRows
private theorem box12132_9_gram42_left_eq : splitChild? row12132Orientation.signs box12132_9_gram41_left 0 0 1 10 (55825170886728) false = box12132_9_gram42_left := by decide +kernel

private def box12132_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram41_left 0 0 1 10 (55825170886728) true).map Grid.toRows)
private def box12132_9_gram42_right : Option (Grid 12) := box12132_9_gram42_rightRows.map Grid.ofRows
private theorem box12132_9_gram42_right_eq : splitChild? row12132Orientation.signs box12132_9_gram41_left 0 0 1 10 (55825170886728) true = box12132_9_gram42_right := by decide +kernel

private def box12132_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram42_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1))).map Grid.toRows)
private def box12132_9_gram43_run0 : Option (Grid 12) := box12132_9_gram43_run0Rows.map Grid.ofRows
private theorem box12132_9_gram43_run0_eq : (box12132_9_gram42_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1)) = box12132_9_gram43_run0 := by decide +kernel

private theorem box12132_9_gram43_run : box12132_9_gram42_left.bind (run row12132Orientation.signs 5 0x71a991a797a591a475a1) = box12132_9_gram43_run0 :=
  box12132_9_gram43_run0_eq

def box12132_9_gram43 : Tree 12 := .close 5 0x71a991a797a591a475a1
private theorem box12132_9_gram43_checked : box12132_9_gram43.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram43_run (by decide +kernel)

private def box12132_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram42_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_9_gram44_run0 : Option (Grid 12) := box12132_9_gram44_run0Rows.map Grid.ofRows
private theorem box12132_9_gram44_run0_eq : (box12132_9_gram42_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_9_gram44_run0 := by decide +kernel

private theorem box12132_9_gram44_run : box12132_9_gram42_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_9_gram44_run0 :=
  box12132_9_gram44_run0_eq

def box12132_9_gram44 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_9_gram44_checked : box12132_9_gram44.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram44_run (by decide +kernel)

def box12132_9_gram42 : Tree 12 := .split 0 0x0 1 10 (55825170886728) box12132_9_gram43 box12132_9_gram44
private theorem box12132_9_gram42_checked : box12132_9_gram42.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram42_run box12132_9_gram42_left_eq box12132_9_gram42_right_eq box12132_9_gram43_checked box12132_9_gram44_checked

private theorem box12132_9_gram45_run : box12132_9_gram41_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram41_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram41_right

private def box12132_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram41_right 0 0 1 10 (55825170886728) false).map Grid.toRows)
private def box12132_9_gram45_left : Option (Grid 12) := box12132_9_gram45_leftRows.map Grid.ofRows
private theorem box12132_9_gram45_left_eq : splitChild? row12132Orientation.signs box12132_9_gram41_right 0 0 1 10 (55825170886728) false = box12132_9_gram45_left := by decide +kernel

private def box12132_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram41_right 0 0 1 10 (55825170886728) true).map Grid.toRows)
private def box12132_9_gram45_right : Option (Grid 12) := box12132_9_gram45_rightRows.map Grid.ofRows
private theorem box12132_9_gram45_right_eq : splitChild? row12132Orientation.signs box12132_9_gram41_right 0 0 1 10 (55825170886728) true = box12132_9_gram45_right := by decide +kernel

private def box12132_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram45_left.bind (run row12132Orientation.signs 6 0xa57353a275a153a132a1a251))).map Grid.toRows)
private def box12132_9_gram46_run0 : Option (Grid 12) := box12132_9_gram46_run0Rows.map Grid.ofRows
private theorem box12132_9_gram46_run0_eq : (box12132_9_gram45_left.bind (run row12132Orientation.signs 6 0xa57353a275a153a132a1a251)) = box12132_9_gram46_run0 := by decide +kernel

private theorem box12132_9_gram46_run : box12132_9_gram45_left.bind (run row12132Orientation.signs 6 0xa57353a275a153a132a1a251) = box12132_9_gram46_run0 :=
  box12132_9_gram46_run0_eq

def box12132_9_gram46 : Tree 12 := .close 6 0xa57353a275a153a132a1a251
private theorem box12132_9_gram46_checked : box12132_9_gram46.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram46_run (by decide +kernel)

private def box12132_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram45_right.bind (run row12132Orientation.signs 3 0x97a1975191a4))).map Grid.toRows)
private def box12132_9_gram47_run0 : Option (Grid 12) := box12132_9_gram47_run0Rows.map Grid.ofRows
private theorem box12132_9_gram47_run0_eq : (box12132_9_gram45_right.bind (run row12132Orientation.signs 3 0x97a1975191a4)) = box12132_9_gram47_run0 := by decide +kernel

private theorem box12132_9_gram47_run : box12132_9_gram45_right.bind (run row12132Orientation.signs 3 0x97a1975191a4) = box12132_9_gram47_run0 :=
  box12132_9_gram47_run0_eq

def box12132_9_gram47 : Tree 12 := .close 3 0x97a1975191a4
private theorem box12132_9_gram47_checked : box12132_9_gram47.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram47_run (by decide +kernel)

def box12132_9_gram45 : Tree 12 := .split 0 0x0 1 10 (55825170886728) box12132_9_gram46 box12132_9_gram47
private theorem box12132_9_gram45_checked : box12132_9_gram45.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram45_run box12132_9_gram45_left_eq box12132_9_gram45_right_eq box12132_9_gram46_checked box12132_9_gram47_checked

def box12132_9_gram41 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box12132_9_gram42 box12132_9_gram45
private theorem box12132_9_gram41_checked : box12132_9_gram41.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram41_run box12132_9_gram41_left_eq box12132_9_gram41_right_eq box12132_9_gram42_checked box12132_9_gram45_checked

private theorem box12132_9_gram48_run : box12132_9_gram40_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram40_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram40_right

private def box12132_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram40_right 0 0 3 10 (-69358615698396) false).map Grid.toRows)
private def box12132_9_gram48_left : Option (Grid 12) := box12132_9_gram48_leftRows.map Grid.ofRows
private theorem box12132_9_gram48_left_eq : splitChild? row12132Orientation.signs box12132_9_gram40_right 0 0 3 10 (-69358615698396) false = box12132_9_gram48_left := by decide +kernel

private def box12132_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram40_right 0 0 3 10 (-69358615698396) true).map Grid.toRows)
private def box12132_9_gram48_right : Option (Grid 12) := box12132_9_gram48_rightRows.map Grid.ofRows
private theorem box12132_9_gram48_right_eq : splitChild? row12132Orientation.signs box12132_9_gram40_right 0 0 3 10 (-69358615698396) true = box12132_9_gram48_right := by decide +kernel

private theorem box12132_9_gram49_run : box12132_9_gram48_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram48_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram48_left

private def box12132_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram48_left 0 0 1 10 (55825170886728) false).map Grid.toRows)
private def box12132_9_gram49_left : Option (Grid 12) := box12132_9_gram49_leftRows.map Grid.ofRows
private theorem box12132_9_gram49_left_eq : splitChild? row12132Orientation.signs box12132_9_gram48_left 0 0 1 10 (55825170886728) false = box12132_9_gram49_left := by decide +kernel

private def box12132_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram48_left 0 0 1 10 (55825170886728) true).map Grid.toRows)
private def box12132_9_gram49_right : Option (Grid 12) := box12132_9_gram49_rightRows.map Grid.ofRows
private theorem box12132_9_gram49_right_eq : splitChild? row12132Orientation.signs box12132_9_gram48_left 0 0 1 10 (55825170886728) true = box12132_9_gram49_right := by decide +kernel

private def box12132_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram49_left.bind (run row12132Orientation.signs 6 0x21a5a2312130321021a5a251))).map Grid.toRows)
private def box12132_9_gram50_run0 : Option (Grid 12) := box12132_9_gram50_run0Rows.map Grid.ofRows
private theorem box12132_9_gram50_run0_eq : (box12132_9_gram49_left.bind (run row12132Orientation.signs 6 0x21a5a2312130321021a5a251)) = box12132_9_gram50_run0 := by decide +kernel

private theorem box12132_9_gram50_run : box12132_9_gram49_left.bind (run row12132Orientation.signs 6 0x21a5a2312130321021a5a251) = box12132_9_gram50_run0 :=
  box12132_9_gram50_run0_eq

def box12132_9_gram50 : Tree 12 := .close 6 0x21a5a2312130321021a5a251
private theorem box12132_9_gram50_checked : box12132_9_gram50.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram50_run (by decide +kernel)

private def box12132_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram49_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_9_gram51_run0 : Option (Grid 12) := box12132_9_gram51_run0Rows.map Grid.ofRows
private theorem box12132_9_gram51_run0_eq : (box12132_9_gram49_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_9_gram51_run0 := by decide +kernel

private theorem box12132_9_gram51_run : box12132_9_gram49_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_9_gram51_run0 :=
  box12132_9_gram51_run0_eq

def box12132_9_gram51 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_9_gram51_checked : box12132_9_gram51.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram51_run (by decide +kernel)

def box12132_9_gram49 : Tree 12 := .split 0 0x0 1 10 (55825170886728) box12132_9_gram50 box12132_9_gram51
private theorem box12132_9_gram49_checked : box12132_9_gram49.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram48_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram49_run box12132_9_gram49_left_eq box12132_9_gram49_right_eq box12132_9_gram50_checked box12132_9_gram51_checked

private theorem box12132_9_gram52_run : box12132_9_gram48_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram48_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram48_right

private def box12132_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram48_right 0 0 1 10 (55825170886728) false).map Grid.toRows)
private def box12132_9_gram52_left : Option (Grid 12) := box12132_9_gram52_leftRows.map Grid.ofRows
private theorem box12132_9_gram52_left_eq : splitChild? row12132Orientation.signs box12132_9_gram48_right 0 0 1 10 (55825170886728) false = box12132_9_gram52_left := by decide +kernel

private def box12132_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram48_right 0 0 1 10 (55825170886728) true).map Grid.toRows)
private def box12132_9_gram52_right : Option (Grid 12) := box12132_9_gram52_rightRows.map Grid.ofRows
private theorem box12132_9_gram52_right_eq : splitChild? row12132Orientation.signs box12132_9_gram48_right 0 0 1 10 (55825170886728) true = box12132_9_gram52_right := by decide +kernel

private def box12132_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram52_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251))).map Grid.toRows)
private def box12132_9_gram53_run0 : Option (Grid 12) := box12132_9_gram53_run0Rows.map Grid.ofRows
private theorem box12132_9_gram53_run0_eq : (box12132_9_gram52_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251)) = box12132_9_gram53_run0 := by decide +kernel

private theorem box12132_9_gram53_run : box12132_9_gram52_left.bind (run row12132Orientation.signs 5 0x321021a521a332a1a251) = box12132_9_gram53_run0 :=
  box12132_9_gram53_run0_eq

def box12132_9_gram53 : Tree 12 := .close 5 0x321021a521a332a1a251
private theorem box12132_9_gram53_checked : box12132_9_gram53.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram53_run (by decide +kernel)

private def box12132_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram52_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4))).map Grid.toRows)
private def box12132_9_gram54_run0 : Option (Grid 12) := box12132_9_gram54_run0Rows.map Grid.ofRows
private theorem box12132_9_gram54_run0_eq : (box12132_9_gram52_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4)) = box12132_9_gram54_run0 := by decide +kernel

private theorem box12132_9_gram54_run : box12132_9_gram52_right.bind (run row12132Orientation.signs 4 0x705275a1759191a4) = box12132_9_gram54_run0 :=
  box12132_9_gram54_run0_eq

def box12132_9_gram54 : Tree 12 := .close 4 0x705275a1759191a4
private theorem box12132_9_gram54_checked : box12132_9_gram54.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram54_run (by decide +kernel)

def box12132_9_gram52 : Tree 12 := .split 0 0x0 1 10 (55825170886728) box12132_9_gram53 box12132_9_gram54
private theorem box12132_9_gram52_checked : box12132_9_gram52.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram48_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram52_run box12132_9_gram52_left_eq box12132_9_gram52_right_eq box12132_9_gram53_checked box12132_9_gram54_checked

def box12132_9_gram48 : Tree 12 := .split 0 0x0 3 10 (-69358615698396) box12132_9_gram49 box12132_9_gram52
private theorem box12132_9_gram48_checked : box12132_9_gram48.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram48_run box12132_9_gram48_left_eq box12132_9_gram48_right_eq box12132_9_gram49_checked box12132_9_gram52_checked

def box12132_9_gram40 : Tree 12 := .split 0 0x0 1 5 (66493661402274) box12132_9_gram41 box12132_9_gram48
private theorem box12132_9_gram40_checked : box12132_9_gram40.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram40_run box12132_9_gram40_left_eq box12132_9_gram40_right_eq box12132_9_gram41_checked box12132_9_gram48_checked

private def box12132_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram39_right.bind (run row12132Orientation.signs 7 0x7052759197a191a4a194975191a4))).map Grid.toRows)
private def box12132_9_gram55_run0 : Option (Grid 12) := box12132_9_gram55_run0Rows.map Grid.ofRows
private theorem box12132_9_gram55_run0_eq : (box12132_9_gram39_right.bind (run row12132Orientation.signs 7 0x7052759197a191a4a194975191a4)) = box12132_9_gram55_run0 := by decide +kernel

private theorem box12132_9_gram55_run : box12132_9_gram39_right.bind (run row12132Orientation.signs 7 0x7052759197a191a4a194975191a4) = box12132_9_gram55_run0 :=
  box12132_9_gram55_run0_eq

def box12132_9_gram55 : Tree 12 := .close 7 0x7052759197a191a4a194975191a4
private theorem box12132_9_gram55_checked : box12132_9_gram55.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram55_run (by decide +kernel)

def box12132_9_gram39 : Tree 12 := .split 0 0x0 1 10 (88332934911542) box12132_9_gram40 box12132_9_gram55
private theorem box12132_9_gram39_checked : box12132_9_gram39.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram39_run box12132_9_gram39_left_eq box12132_9_gram39_right_eq box12132_9_gram40_checked box12132_9_gram55_checked

def box12132_9_gram23 : Tree 12 := .split 0 0x0 3 10 (-115399824534878) box12132_9_gram24 box12132_9_gram39
private theorem box12132_9_gram23_checked : box12132_9_gram23.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram23_run box12132_9_gram23_left_eq box12132_9_gram23_right_eq box12132_9_gram24_checked box12132_9_gram39_checked

private theorem box12132_9_gram56_run : box12132_9_gram22_right.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram22_right :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram22_right

private def box12132_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram22_right 0 0 3 10 (-115399824534878) false).map Grid.toRows)
private def box12132_9_gram56_left : Option (Grid 12) := box12132_9_gram56_leftRows.map Grid.ofRows
private theorem box12132_9_gram56_left_eq : splitChild? row12132Orientation.signs box12132_9_gram22_right 0 0 3 10 (-115399824534878) false = box12132_9_gram56_left := by decide +kernel

private def box12132_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram22_right 0 0 3 10 (-115399824534878) true).map Grid.toRows)
private def box12132_9_gram56_right : Option (Grid 12) := box12132_9_gram56_rightRows.map Grid.ofRows
private theorem box12132_9_gram56_right_eq : splitChild? row12132Orientation.signs box12132_9_gram22_right 0 0 3 10 (-115399824534878) true = box12132_9_gram56_right := by decide +kernel

private def box12132_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram56_left.bind (run row12132Orientation.signs 1 0xa173))).map Grid.toRows)
private def box12132_9_gram57_run0 : Option (Grid 12) := box12132_9_gram57_run0Rows.map Grid.ofRows
private theorem box12132_9_gram57_run0_eq : (box12132_9_gram56_left.bind (run row12132Orientation.signs 1 0xa173)) = box12132_9_gram57_run0 := by decide +kernel

private theorem box12132_9_gram57_run : box12132_9_gram56_left.bind (run row12132Orientation.signs 1 0xa173) = box12132_9_gram57_run0 :=
  box12132_9_gram57_run0_eq

private def box12132_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram57_run0 0 0 1 10 (81182789141418) false).map Grid.toRows)
private def box12132_9_gram57_left : Option (Grid 12) := box12132_9_gram57_leftRows.map Grid.ofRows
private theorem box12132_9_gram57_left_eq : splitChild? row12132Orientation.signs box12132_9_gram57_run0 0 0 1 10 (81182789141418) false = box12132_9_gram57_left := by decide +kernel

private def box12132_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram57_run0 0 0 1 10 (81182789141418) true).map Grid.toRows)
private def box12132_9_gram57_right : Option (Grid 12) := box12132_9_gram57_rightRows.map Grid.ofRows
private theorem box12132_9_gram57_right_eq : splitChild? row12132Orientation.signs box12132_9_gram57_run0 0 0 1 10 (81182789141418) true = box12132_9_gram57_right := by decide +kernel

private theorem box12132_9_gram58_run : box12132_9_gram57_left.bind (run row12132Orientation.signs 0 0x0) = box12132_9_gram57_left :=
  run_from_zero row12132Orientation.signs 0 box12132_9_gram57_left

private def box12132_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram57_left 0 0 1 5 (160486048605985) false).map Grid.toRows)
private def box12132_9_gram58_left : Option (Grid 12) := box12132_9_gram58_leftRows.map Grid.ofRows
private theorem box12132_9_gram58_left_eq : splitChild? row12132Orientation.signs box12132_9_gram57_left 0 0 1 5 (160486048605985) false = box12132_9_gram58_left := by decide +kernel

private def box12132_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram57_left 0 0 1 5 (160486048605985) true).map Grid.toRows)
private def box12132_9_gram58_right : Option (Grid 12) := box12132_9_gram58_rightRows.map Grid.ofRows
private theorem box12132_9_gram58_right_eq : splitChild? row12132Orientation.signs box12132_9_gram57_left 0 0 1 5 (160486048605985) true = box12132_9_gram58_right := by decide +kernel

private def box12132_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram58_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251))).map Grid.toRows)
private def box12132_9_gram59_run0 : Option (Grid 12) := box12132_9_gram59_run0Rows.map Grid.ofRows
private theorem box12132_9_gram59_run0_eq : (box12132_9_gram58_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251)) = box12132_9_gram59_run0 := by decide +kernel

private theorem box12132_9_gram59_run : box12132_9_gram58_left.bind (run row12132Orientation.signs 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251) = box12132_9_gram59_run0 :=
  box12132_9_gram59_run0_eq

def box12132_9_gram59 : Tree 12 := .close 18 0x97a1972191a4a15292a1a25172312130321092a521a591a4a152a2512130321021a5a251
private theorem box12132_9_gram59_checked : box12132_9_gram59.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram59_run (by decide +kernel)

private def box12132_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram58_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_9_gram60_run0 : Option (Grid 12) := box12132_9_gram60_run0Rows.map Grid.ofRows
private theorem box12132_9_gram60_run0_eq : (box12132_9_gram58_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_9_gram60_run0 := by decide +kernel

private theorem box12132_9_gram60_run : box12132_9_gram58_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_9_gram60_run0 :=
  box12132_9_gram60_run0_eq

def box12132_9_gram60 : Tree 12 := .close 2 0x31202153
private theorem box12132_9_gram60_checked : box12132_9_gram60.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram60_run (by decide +kernel)

def box12132_9_gram58 : Tree 12 := .split 0 0x0 1 5 (160486048605985) box12132_9_gram59 box12132_9_gram60
private theorem box12132_9_gram58_checked : box12132_9_gram58.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram57_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram58_run box12132_9_gram58_left_eq box12132_9_gram58_right_eq box12132_9_gram59_checked box12132_9_gram60_checked

private def box12132_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram57_right.bind (run row12132Orientation.signs 27 0x10949073407397a174a193a143a197819381908170819831a1b981a591a4ba94a19487a3b1a3b49393a1a891a371903193a7819591a4))).map Grid.toRows)
private def box12132_9_gram61_run0 : Option (Grid 12) := box12132_9_gram61_run0Rows.map Grid.ofRows
private theorem box12132_9_gram61_run0_eq : (box12132_9_gram57_right.bind (run row12132Orientation.signs 27 0x10949073407397a174a193a143a197819381908170819831a1b981a591a4ba94a19487a3b1a3b49393a1a891a371903193a7819591a4)) = box12132_9_gram61_run0 := by decide +kernel

private theorem box12132_9_gram61_run : box12132_9_gram57_right.bind (run row12132Orientation.signs 27 0x10949073407397a174a193a143a197819381908170819831a1b981a591a4ba94a19487a3b1a3b49393a1a891a371903193a7819591a4) = box12132_9_gram61_run0 :=
  box12132_9_gram61_run0_eq

def box12132_9_gram61 : Tree 12 := .close 27 0x10949073407397a174a193a143a197819381908170819831a1b981a591a4ba94a19487a3b1a3b49393a1a891a371903193a7819591a4
private theorem box12132_9_gram61_checked : box12132_9_gram61.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram61_run (by decide +kernel)

def box12132_9_gram57 : Tree 12 := .split 1 0xa173 1 10 (81182789141418) box12132_9_gram58 box12132_9_gram61
private theorem box12132_9_gram57_checked : box12132_9_gram57.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram57_run box12132_9_gram57_left_eq box12132_9_gram57_right_eq box12132_9_gram58_checked box12132_9_gram61_checked

private def box12132_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram56_right.bind (run row12132Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box12132_9_gram62_run0 : Option (Grid 12) := box12132_9_gram62_run0Rows.map Grid.ofRows
private theorem box12132_9_gram62_run0_eq : (box12132_9_gram56_right.bind (run row12132Orientation.signs 1 0x93a7)) = box12132_9_gram62_run0 := by decide +kernel

private theorem box12132_9_gram62_run : box12132_9_gram56_right.bind (run row12132Orientation.signs 1 0x93a7) = box12132_9_gram62_run0 :=
  box12132_9_gram62_run0_eq

private def box12132_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram62_run0 0 0 1 10 (88332934911542) false).map Grid.toRows)
private def box12132_9_gram62_left : Option (Grid 12) := box12132_9_gram62_leftRows.map Grid.ofRows
private theorem box12132_9_gram62_left_eq : splitChild? row12132Orientation.signs box12132_9_gram62_run0 0 0 1 10 (88332934911542) false = box12132_9_gram62_left := by decide +kernel

private def box12132_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram62_run0 0 0 1 10 (88332934911542) true).map Grid.toRows)
private def box12132_9_gram62_right : Option (Grid 12) := box12132_9_gram62_rightRows.map Grid.ofRows
private theorem box12132_9_gram62_right_eq : splitChild? row12132Orientation.signs box12132_9_gram62_run0 0 0 1 10 (88332934911542) true = box12132_9_gram62_right := by decide +kernel

private def box12132_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram62_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5))).map Grid.toRows)
private def box12132_9_gram63_run0 : Option (Grid 12) := box12132_9_gram63_run0Rows.map Grid.ofRows
private theorem box12132_9_gram63_run0_eq : (box12132_9_gram62_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5)) = box12132_9_gram63_run0 := by decide +kernel

private theorem box12132_9_gram63_run : box12132_9_gram62_left.bind (run row12132Orientation.signs 5 0x213032102130321021a5) = box12132_9_gram63_run0 :=
  box12132_9_gram63_run0_eq

private def box12132_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram63_run0 0 0 1 5 (160486048605985) false).map Grid.toRows)
private def box12132_9_gram63_left : Option (Grid 12) := box12132_9_gram63_leftRows.map Grid.ofRows
private theorem box12132_9_gram63_left_eq : splitChild? row12132Orientation.signs box12132_9_gram63_run0 0 0 1 5 (160486048605985) false = box12132_9_gram63_left := by decide +kernel

private def box12132_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12132Orientation.signs box12132_9_gram63_run0 0 0 1 5 (160486048605985) true).map Grid.toRows)
private def box12132_9_gram63_right : Option (Grid 12) := box12132_9_gram63_rightRows.map Grid.ofRows
private theorem box12132_9_gram63_right_eq : splitChild? row12132Orientation.signs box12132_9_gram63_run0 0 0 1 5 (160486048605985) true = box12132_9_gram63_right := by decide +kernel

private def box12132_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram63_left.bind (run row12132Orientation.signs 32 0xa9719731932171a993a791a792a3a1329751a3212130321093a791a475a3a25397a2a13293a192a1a251a32153212130321092a521a591a4a253a152a251a32153212130321021a5a251))).map Grid.toRows)
private def box12132_9_gram64_run0 : Option (Grid 12) := box12132_9_gram64_run0Rows.map Grid.ofRows
private theorem box12132_9_gram64_run0_eq : (box12132_9_gram63_left.bind (run row12132Orientation.signs 32 0xa9719731932171a993a791a792a3a1329751a3212130321093a791a475a3a25397a2a13293a192a1a251a32153212130321092a521a591a4a253a152a251a32153212130321021a5a251)) = box12132_9_gram64_run0 := by decide +kernel

private def box12132_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram64_run0.bind (run row12132Orientation.signs 5 0xa9719731932171a993a7))).map Grid.toRows)
private def box12132_9_gram64_run32 : Option (Grid 12) := box12132_9_gram64_run32Rows.map Grid.ofRows
private theorem box12132_9_gram64_run32_eq : (box12132_9_gram64_run0.bind (run row12132Orientation.signs 5 0xa9719731932171a993a7)) = box12132_9_gram64_run32 := by decide +kernel

private theorem box12132_9_gram64_run : box12132_9_gram63_left.bind (run row12132Orientation.signs 37 0xa9719731932171a993a791a792a3a1329751a3212130321093a791a475a3a25397a2a13293a192a1a251a32153212130321092a521a591a4a253a152a251a32153212130321021a5a251) = box12132_9_gram64_run32 :=
  run_from_eq row12132Orientation.signs 32 5 0xa9719731932171a993a791a792a3a1329751a3212130321093a791a475a3a25397a2a13293a192a1a251a32153212130321092a521a591a4a253a152a251a32153212130321021a5a251 box12132_9_gram64_run0_eq (box12132_9_gram64_run32_eq)

def box12132_9_gram64 : Tree 12 := .close 37 0xa9719731932171a993a791a792a3a1329751a3212130321093a791a475a3a25397a2a13293a192a1a251a32153212130321092a521a591a4a253a152a251a32153212130321021a5a251
private theorem box12132_9_gram64_checked : box12132_9_gram64.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box12132_9_gram64_run (by decide +kernel)

private def box12132_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram63_right.bind (run row12132Orientation.signs 2 0x31202153))).map Grid.toRows)
private def box12132_9_gram65_run0 : Option (Grid 12) := box12132_9_gram65_run0Rows.map Grid.ofRows
private theorem box12132_9_gram65_run0_eq : (box12132_9_gram63_right.bind (run row12132Orientation.signs 2 0x31202153)) = box12132_9_gram65_run0 := by decide +kernel

private theorem box12132_9_gram65_run : box12132_9_gram63_right.bind (run row12132Orientation.signs 2 0x31202153) = box12132_9_gram65_run0 :=
  box12132_9_gram65_run0_eq

def box12132_9_gram65 : Tree 12 := .close 2 0x31202153
private theorem box12132_9_gram65_checked : box12132_9_gram65.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram65_run (by decide +kernel)

def box12132_9_gram63 : Tree 12 := .split 5 0x213032102130321021a5 1 5 (160486048605985) box12132_9_gram64 box12132_9_gram65
private theorem box12132_9_gram63_checked : box12132_9_gram63.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box12132_9_gram63_run box12132_9_gram63_left_eq box12132_9_gram63_right_eq box12132_9_gram64_checked box12132_9_gram65_checked

private def box12132_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12132_9_gram62_right.bind (run row12132Orientation.signs 24 0x927697a296a297a172a1a291923121309210321093a721a591a4a194513297a190312130321021a591a4a19493a191a4))).map Grid.toRows)
private def box12132_9_gram66_run0 : Option (Grid 12) := box12132_9_gram66_run0Rows.map Grid.ofRows
private theorem box12132_9_gram66_run0_eq : (box12132_9_gram62_right.bind (run row12132Orientation.signs 24 0x927697a296a297a172a1a291923121309210321093a721a591a4a194513297a190312130321021a591a4a19493a191a4)) = box12132_9_gram66_run0 := by decide +kernel

private theorem box12132_9_gram66_run : box12132_9_gram62_right.bind (run row12132Orientation.signs 24 0x927697a296a297a172a1a291923121309210321093a721a591a4a194513297a190312130321021a591a4a19493a191a4) = box12132_9_gram66_run0 :=
  box12132_9_gram66_run0_eq

def box12132_9_gram66 : Tree 12 := .close 24 0x927697a296a297a172a1a291923121309210321093a721a591a4a194513297a190312130321021a591a4a19493a191a4
private theorem box12132_9_gram66_checked : box12132_9_gram66.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram62_right = true :=
  Tree.checkToFrom_close_eq box12132_9_gram66_run (by decide +kernel)

def box12132_9_gram62 : Tree 12 := .split 1 0x93a7 1 10 (88332934911542) box12132_9_gram63 box12132_9_gram66
private theorem box12132_9_gram62_checked : box12132_9_gram62.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram62_run box12132_9_gram62_left_eq box12132_9_gram62_right_eq box12132_9_gram63_checked box12132_9_gram66_checked

def box12132_9_gram56 : Tree 12 := .split 0 0x0 3 10 (-115399824534878) box12132_9_gram57 box12132_9_gram62
private theorem box12132_9_gram56_checked : box12132_9_gram56.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram56_run box12132_9_gram56_left_eq box12132_9_gram56_right_eq box12132_9_gram57_checked box12132_9_gram62_checked

def box12132_9_gram22 : Tree 12 := .split 0 0x0 1 5 (113489855004130) box12132_9_gram23 box12132_9_gram56
private theorem box12132_9_gram22_checked : box12132_9_gram22.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box12132_9_gram22_run box12132_9_gram22_left_eq box12132_9_gram22_right_eq box12132_9_gram23_checked box12132_9_gram56_checked

def box12132_9_gram0 : Tree 12 := .split 12 0xa19491a4a1942130321091a4a194213032102130321051a4 1 5 (19497467800419) box12132_9_gram1 box12132_9_gram22
private theorem box12132_9_gram0_checked : box12132_9_gram0.checkToFrom row12132Orientation.signs (fun _ => false) box12132_9_start = true :=
  Tree.checkToFrom_split_eq box12132_9_gram0_run box12132_9_gram0_left_eq box12132_9_gram0_right_eq box12132_9_gram1_checked box12132_9_gram22_checked

def box12132_9 : CoherenceTree 12 := .box box12132_9_gram0

theorem box12132_9_checked : box12132_9.withAngles row12132Pattern row12132Orientation.signs row12132Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12132Pattern) (s := row12132Orientation.signs) (cuts := row12132Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12132_9_gram0)
    box12132_9_start_eq box12132_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
