module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27704_3_start : Option (Grid 12) := box27704_3_startRows.map Grid.ofRows
private theorem box27704_3_start_eq : (some (angleStart row27704Pattern row27704Cuts (204896190859312, 205265626766245))) = box27704_3_start := by decide +kernel

private def box27704_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_start.bind (run row27704Orientation.signs 6 0x3210213032102130321065b3))).map Grid.toRows)
private def box27704_3_gram0_run0 : Option (Grid 12) := box27704_3_gram0_run0Rows.map Grid.ofRows
private theorem box27704_3_gram0_run0_eq : (box27704_3_start.bind (run row27704Orientation.signs 6 0x3210213032102130321065b3)) = box27704_3_gram0_run0 := by decide +kernel

private theorem box27704_3_gram0_run : box27704_3_start.bind (run row27704Orientation.signs 6 0x3210213032102130321065b3) = box27704_3_gram0_run0 :=
  box27704_3_gram0_run0_eq

private def box27704_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_run0 0 0 0 8 (113378073571005) false).map Grid.toRows)
private def box27704_3_gram0_left : Option (Grid 12) := box27704_3_gram0_leftRows.map Grid.ofRows
private theorem box27704_3_gram0_left_eq : splitChild? row27704Orientation.signs box27704_3_gram0_run0 0 0 0 8 (113378073571005) false = box27704_3_gram0_left := by decide +kernel

private def box27704_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_run0 0 0 0 8 (113378073571005) true).map Grid.toRows)
private def box27704_3_gram0_right : Option (Grid 12) := box27704_3_gram0_rightRows.map Grid.ofRows
private theorem box27704_3_gram0_right_eq : splitChild? row27704Orientation.signs box27704_3_gram0_run0 0 0 0 8 (113378073571005) true = box27704_3_gram0_right := by decide +kernel

private theorem box27704_3_gram1_run : box27704_3_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_3_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_3_gram0_left

private def box27704_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_left 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box27704_3_gram1_left : Option (Grid 12) := box27704_3_gram1_leftRows.map Grid.ofRows
private theorem box27704_3_gram1_left_eq : splitChild? row27704Orientation.signs box27704_3_gram0_left 0 0 2 3 (83458714825123) false = box27704_3_gram1_left := by decide +kernel

private def box27704_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_left 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box27704_3_gram1_right : Option (Grid 12) := box27704_3_gram1_rightRows.map Grid.ofRows
private theorem box27704_3_gram1_right_eq : splitChild? row27704Orientation.signs box27704_3_gram0_left 0 0 2 3 (83458714825123) true = box27704_3_gram1_right := by decide +kernel

private def box27704_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263))).map Grid.toRows)
private def box27704_3_gram2_run0 : Option (Grid 12) := box27704_3_gram2_run0Rows.map Grid.ofRows
private theorem box27704_3_gram2_run0_eq : (box27704_3_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263)) = box27704_3_gram2_run0 := by decide +kernel

private theorem box27704_3_gram2_run : box27704_3_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263) = box27704_3_gram2_run0 :=
  box27704_3_gram2_run0_eq

private def box27704_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram2_run0 0 0 0 8 (67434296973385) false).map Grid.toRows)
private def box27704_3_gram2_left : Option (Grid 12) := box27704_3_gram2_leftRows.map Grid.ofRows
private theorem box27704_3_gram2_left_eq : splitChild? row27704Orientation.signs box27704_3_gram2_run0 0 0 0 8 (67434296973385) false = box27704_3_gram2_left := by decide +kernel

private def box27704_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram2_run0 0 0 0 8 (67434296973385) true).map Grid.toRows)
private def box27704_3_gram2_right : Option (Grid 12) := box27704_3_gram2_rightRows.map Grid.ofRows
private theorem box27704_3_gram2_right_eq : splitChild? row27704Orientation.signs box27704_3_gram2_run0 0 0 0 8 (67434296973385) true = box27704_3_gram2_right := by decide +kernel

private def box27704_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram2_left.bind (run row27704Orientation.signs 13 0x954184905410ba8140818490b132408150218490918021808230))).map Grid.toRows)
private def box27704_3_gram3_run0 : Option (Grid 12) := box27704_3_gram3_run0Rows.map Grid.ofRows
private theorem box27704_3_gram3_run0_eq : (box27704_3_gram2_left.bind (run row27704Orientation.signs 13 0x954184905410ba8140818490b132408150218490918021808230)) = box27704_3_gram3_run0 := by decide +kernel

private theorem box27704_3_gram3_run : box27704_3_gram2_left.bind (run row27704Orientation.signs 13 0x954184905410ba8140818490b132408150218490918021808230) = box27704_3_gram3_run0 :=
  box27704_3_gram3_run0_eq

private def box27704_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram3_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box27704_3_gram3_left : Option (Grid 12) := box27704_3_gram3_leftRows.map Grid.ofRows
private theorem box27704_3_gram3_left_eq : splitChild? row27704Orientation.signs box27704_3_gram3_run0 0 0 2 3 (50143489990882) false = box27704_3_gram3_left := by decide +kernel

private def box27704_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram3_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box27704_3_gram3_right : Option (Grid 12) := box27704_3_gram3_rightRows.map Grid.ofRows
private theorem box27704_3_gram3_right_eq : splitChild? row27704Orientation.signs box27704_3_gram3_run0 0 0 2 3 (50143489990882) true = box27704_3_gram3_right := by decide +kernel

private def box27704_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram3_left.bind (run row27704Orientation.signs 16 0x42a7a481a25142b8a1b52153ba32b132b451a28782b652b3b263b13282302130))).map Grid.toRows)
private def box27704_3_gram4_run0 : Option (Grid 12) := box27704_3_gram4_run0Rows.map Grid.ofRows
private theorem box27704_3_gram4_run0_eq : (box27704_3_gram3_left.bind (run row27704Orientation.signs 16 0x42a7a481a25142b8a1b52153ba32b132b451a28782b652b3b263b13282302130)) = box27704_3_gram4_run0 := by decide +kernel

private theorem box27704_3_gram4_run : box27704_3_gram3_left.bind (run row27704Orientation.signs 16 0x42a7a481a25142b8a1b52153ba32b132b451a28782b652b3b263b13282302130) = box27704_3_gram4_run0 :=
  box27704_3_gram4_run0_eq

def box27704_3_gram4 : Tree 12 := .close 16 0x42a7a481a25142b8a1b52153ba32b132b451a28782b652b3b263b13282302130
private theorem box27704_3_gram4_checked : box27704_3_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram4_run (by decide +kernel)

private def box27704_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram3_right.bind (run row27704Orientation.signs 32 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274ba2142a7a274a251a490a48042a7a1b5ba81b4814281a081b451a251a490a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b132923150212130))).map Grid.toRows)
private def box27704_3_gram5_run0 : Option (Grid 12) := box27704_3_gram5_run0Rows.map Grid.ofRows
private theorem box27704_3_gram5_run0_eq : (box27704_3_gram3_right.bind (run row27704Orientation.signs 32 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274ba2142a7a274a251a490a48042a7a1b5ba81b4814281a081b451a251a490a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b132923150212130)) = box27704_3_gram5_run0 := by decide +kernel

private def box27704_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram5_run0.bind (run row27704Orientation.signs 19 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274))).map Grid.toRows)
private def box27704_3_gram5_run32 : Option (Grid 12) := box27704_3_gram5_run32Rows.map Grid.ofRows
private theorem box27704_3_gram5_run32_eq : (box27704_3_gram5_run0.bind (run row27704Orientation.signs 19 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274)) = box27704_3_gram5_run32 := by decide +kernel

private theorem box27704_3_gram5_run : box27704_3_gram3_right.bind (run row27704Orientation.signs 51 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274ba2142a7a274a251a490a48042a7a1b5ba81b4814281a081b451a251a490a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b132923150212130) = box27704_3_gram5_run32 :=
  run_from_eq row27704Orientation.signs 32 19 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274ba2142a7a274a251a490a48042a7a1b5ba81b4814281a081b451a251a490a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b132923150212130 box27704_3_gram5_run0_eq (box27704_3_gram5_run32_eq)

def box27704_3_gram5 : Tree 12 := .close 51 0x842042a782b4b48282a1a481a25142a7a1b5a274a481a251ba21a1b5a274a481ba21a1b5a274ba2142a7a274a251a490a48042a7a1b5ba81b4814281a081b451a251a490a1b5a0958253b132ba81a081a0518541952195405410a1b5b263b132923150212130
private theorem box27704_3_gram5_checked : box27704_3_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram5_run (by decide +kernel)

def box27704_3_gram3 : Tree 12 := .split 13 0x954184905410ba8140818490b132408150218490918021808230 2 3 (50143489990882) box27704_3_gram4 box27704_3_gram5
private theorem box27704_3_gram3_checked : box27704_3_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram3_run box27704_3_gram3_left_eq box27704_3_gram3_right_eq box27704_3_gram4_checked box27704_3_gram5_checked

private def box27704_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram2_right.bind (run row27704Orientation.signs 1 0x9083))).map Grid.toRows)
private def box27704_3_gram6_run0 : Option (Grid 12) := box27704_3_gram6_run0Rows.map Grid.ofRows
private theorem box27704_3_gram6_run0_eq : (box27704_3_gram2_right.bind (run row27704Orientation.signs 1 0x9083)) = box27704_3_gram6_run0 := by decide +kernel

private theorem box27704_3_gram6_run : box27704_3_gram2_right.bind (run row27704Orientation.signs 1 0x9083) = box27704_3_gram6_run0 :=
  box27704_3_gram6_run0_eq

private def box27704_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram6_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box27704_3_gram6_left : Option (Grid 12) := box27704_3_gram6_leftRows.map Grid.ofRows
private theorem box27704_3_gram6_left_eq : splitChild? row27704Orientation.signs box27704_3_gram6_run0 0 0 2 3 (50143489990882) false = box27704_3_gram6_left := by decide +kernel

private def box27704_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram6_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box27704_3_gram6_right : Option (Grid 12) := box27704_3_gram6_rightRows.map Grid.ofRows
private theorem box27704_3_gram6_right_eq : splitChild? row27704Orientation.signs box27704_3_gram6_run0 0 0 2 3 (50143489990882) true = box27704_3_gram6_right := by decide +kernel

private def box27704_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram6_left.bind (run row27704Orientation.signs 16 0xa251a1b5ba81b132b451b0512153b132b0325032541052b3b263502152302130))).map Grid.toRows)
private def box27704_3_gram7_run0 : Option (Grid 12) := box27704_3_gram7_run0Rows.map Grid.ofRows
private theorem box27704_3_gram7_run0_eq : (box27704_3_gram6_left.bind (run row27704Orientation.signs 16 0xa251a1b5ba81b132b451b0512153b132b0325032541052b3b263502152302130)) = box27704_3_gram7_run0 := by decide +kernel

private theorem box27704_3_gram7_run : box27704_3_gram6_left.bind (run row27704Orientation.signs 16 0xa251a1b5ba81b132b451b0512153b132b0325032541052b3b263502152302130) = box27704_3_gram7_run0 :=
  box27704_3_gram7_run0_eq

private def box27704_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram7_run0 0 0 0 8 (90406185272195) false).map Grid.toRows)
private def box27704_3_gram7_left : Option (Grid 12) := box27704_3_gram7_leftRows.map Grid.ofRows
private theorem box27704_3_gram7_left_eq : splitChild? row27704Orientation.signs box27704_3_gram7_run0 0 0 0 8 (90406185272195) false = box27704_3_gram7_left := by decide +kernel

private def box27704_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram7_run0 0 0 0 8 (90406185272195) true).map Grid.toRows)
private def box27704_3_gram7_right : Option (Grid 12) := box27704_3_gram7_rightRows.map Grid.ofRows
private theorem box27704_3_gram7_right_eq : splitChild? row27704Orientation.signs box27704_3_gram7_run0 0 0 0 8 (90406185272195) true = box27704_3_gram7_right := by decide +kernel

private def box27704_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram7_left.bind (run row27704Orientation.signs 20 0x40b5b053b4825082543282518541849082405410431042a7b481a481428140818490438082308130))).map Grid.toRows)
private def box27704_3_gram8_run0 : Option (Grid 12) := box27704_3_gram8_run0Rows.map Grid.ofRows
private theorem box27704_3_gram8_run0_eq : (box27704_3_gram7_left.bind (run row27704Orientation.signs 20 0x40b5b053b4825082543282518541849082405410431042a7b481a481428140818490438082308130)) = box27704_3_gram8_run0 := by decide +kernel

private theorem box27704_3_gram8_run : box27704_3_gram7_left.bind (run row27704Orientation.signs 20 0x40b5b053b4825082543282518541849082405410431042a7b481a481428140818490438082308130) = box27704_3_gram8_run0 :=
  box27704_3_gram8_run0_eq

def box27704_3_gram8 : Tree 12 := .close 20 0x40b5b053b4825082543282518541849082405410431042a7b481a481428140818490438082308130
private theorem box27704_3_gram8_checked : box27704_3_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram8_run (by decide +kernel)

private def box27704_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram7_right.bind (run row27704Orientation.signs 32 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4a4814081b45154b08490b45042a7b053b482a4814081b45184905490b09842a7b481a481408195218490b9509540923054109083408195419521918082308130))).map Grid.toRows)
private def box27704_3_gram9_run0 : Option (Grid 12) := box27704_3_gram9_run0Rows.map Grid.ofRows
private theorem box27704_3_gram9_run0_eq : (box27704_3_gram7_right.bind (run row27704Orientation.signs 32 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4a4814081b45154b08490b45042a7b053b482a4814081b45184905490b09842a7b481a481408195218490b9509540923054109083408195419521918082308130)) = box27704_3_gram9_run0 := by decide +kernel

private def box27704_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram9_run0.bind (run row27704Orientation.signs 32 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4))).map Grid.toRows)
private def box27704_3_gram9_run32 : Option (Grid 12) := box27704_3_gram9_run32Rows.map Grid.ofRows
private theorem box27704_3_gram9_run32_eq : (box27704_3_gram9_run0.bind (run row27704Orientation.signs 32 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4)) = box27704_3_gram9_run32 := by decide +kernel

private def box27704_3_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram9_run32.bind (run row27704Orientation.signs 16 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184))).map Grid.toRows)
private def box27704_3_gram9_run64 : Option (Grid 12) := box27704_3_gram9_run64Rows.map Grid.ofRows
private theorem box27704_3_gram9_run64_eq : (box27704_3_gram9_run32.bind (run row27704Orientation.signs 16 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184)) = box27704_3_gram9_run64 := by decide +kernel

private theorem box27704_3_gram9_run : box27704_3_gram7_right.bind (run row27704Orientation.signs 80 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4a4814081b45154b08490b45042a7b053b482a4814081b45184905490b09842a7b481a481408195218490b9509540923054109083408195419521918082308130) = box27704_3_gram9_run64 :=
  run_from_eq row27704Orientation.signs 32 48 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4a4814081b45154b08490b45042a7b053b482a4814081b45184905490b09842a7b481a481408195218490b9509540923054109083408195419521918082308130 box27704_3_gram9_run0_eq (run_from_eq row27704Orientation.signs 32 16 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4 box27704_3_gram9_run32_eq (box27704_3_gram9_run64_eq))

def box27704_3_gram9 : Tree 12 := .close 80 0x85b25281854185212180824042a782b42184a481a281218042a7a1b582b42184b132ba81a481a281b451218042a7a1b582b42184b132a481a281218042a7a1b582b4b132ba81a481b451a2518490218042a7a1b582b4b132a251218042a782b4a4814081b45154b08490b45042a7b053b482a4814081b45184905490b09842a7b481a481408195218490b9509540923054109083408195419521918082308130
private theorem box27704_3_gram9_checked : box27704_3_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram9_run (by decide +kernel)

def box27704_3_gram7 : Tree 12 := .split 16 0xa251a1b5ba81b132b451b0512153b132b0325032541052b3b263502152302130 0 8 (90406185272195) box27704_3_gram8 box27704_3_gram9
private theorem box27704_3_gram7_checked : box27704_3_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram7_run box27704_3_gram7_left_eq box27704_3_gram7_right_eq box27704_3_gram8_checked box27704_3_gram9_checked

private def box27704_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram6_right.bind (run row27704Orientation.signs 4 0xa1b5ba81b1322130))).map Grid.toRows)
private def box27704_3_gram10_run0 : Option (Grid 12) := box27704_3_gram10_run0Rows.map Grid.ofRows
private theorem box27704_3_gram10_run0_eq : (box27704_3_gram6_right.bind (run row27704Orientation.signs 4 0xa1b5ba81b1322130)) = box27704_3_gram10_run0 := by decide +kernel

private theorem box27704_3_gram10_run : box27704_3_gram6_right.bind (run row27704Orientation.signs 4 0xa1b5ba81b1322130) = box27704_3_gram10_run0 :=
  box27704_3_gram10_run0_eq

private def box27704_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram10_run0 0 0 0 8 (90406185272195) false).map Grid.toRows)
private def box27704_3_gram10_left : Option (Grid 12) := box27704_3_gram10_leftRows.map Grid.ofRows
private theorem box27704_3_gram10_left_eq : splitChild? row27704Orientation.signs box27704_3_gram10_run0 0 0 0 8 (90406185272195) false = box27704_3_gram10_left := by decide +kernel

private def box27704_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram10_run0 0 0 0 8 (90406185272195) true).map Grid.toRows)
private def box27704_3_gram10_right : Option (Grid 12) := box27704_3_gram10_rightRows.map Grid.ofRows
private theorem box27704_3_gram10_right_eq : splitChild? row27704Orientation.signs box27704_3_gram10_run0 0 0 0 8 (90406185272195) true = box27704_3_gram10_right := by decide +kernel

private def box27704_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram10_left.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130))).map Grid.toRows)
private def box27704_3_gram11_run0 : Option (Grid 12) := box27704_3_gram11_run0Rows.map Grid.ofRows
private theorem box27704_3_gram11_run0_eq : (box27704_3_gram10_left.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130)) = box27704_3_gram11_run0 := by decide +kernel

private theorem box27704_3_gram11_run : box27704_3_gram10_left.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130) = box27704_3_gram11_run0 :=
  box27704_3_gram11_run0_eq

def box27704_3_gram11 : Tree 12 := .close 6 0x42a7a481a281428182308130
private theorem box27704_3_gram11_checked : box27704_3_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram11_run (by decide +kernel)

private def box27704_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram10_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130))).map Grid.toRows)
private def box27704_3_gram12_run0 : Option (Grid 12) := box27704_3_gram12_run0Rows.map Grid.ofRows
private theorem box27704_3_gram12_run0_eq : (box27704_3_gram10_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130)) = box27704_3_gram12_run0 := by decide +kernel

private theorem box27704_3_gram12_run : box27704_3_gram10_right.bind (run row27704Orientation.signs 6 0x42a7a481a281428182308130) = box27704_3_gram12_run0 :=
  box27704_3_gram12_run0_eq

def box27704_3_gram12 : Tree 12 := .close 6 0x42a7a481a281428182308130
private theorem box27704_3_gram12_checked : box27704_3_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram12_run (by decide +kernel)

def box27704_3_gram10 : Tree 12 := .split 4 0xa1b5ba81b1322130 0 8 (90406185272195) box27704_3_gram11 box27704_3_gram12
private theorem box27704_3_gram10_checked : box27704_3_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram10_run box27704_3_gram10_left_eq box27704_3_gram10_right_eq box27704_3_gram11_checked box27704_3_gram12_checked

def box27704_3_gram6 : Tree 12 := .split 1 0x9083 2 3 (50143489990882) box27704_3_gram7 box27704_3_gram10
private theorem box27704_3_gram6_checked : box27704_3_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram6_run box27704_3_gram6_left_eq box27704_3_gram6_right_eq box27704_3_gram7_checked box27704_3_gram10_checked

def box27704_3_gram2 : Tree 12 := .split 4 0x526382b652b6b263 0 8 (67434296973385) box27704_3_gram3 box27704_3_gram6
private theorem box27704_3_gram2_checked : box27704_3_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram2_run box27704_3_gram2_left_eq box27704_3_gram2_right_eq box27704_3_gram3_checked box27704_3_gram6_checked

private def box27704_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram1_right.bind (run row27704Orientation.signs 23 0x42815261a1b56132ba813210b132213061203210b2636053502121303210b2655263523121303210213032102130))).map Grid.toRows)
private def box27704_3_gram13_run0 : Option (Grid 12) := box27704_3_gram13_run0Rows.map Grid.ofRows
private theorem box27704_3_gram13_run0_eq : (box27704_3_gram1_right.bind (run row27704Orientation.signs 23 0x42815261a1b56132ba813210b132213061203210b2636053502121303210b2655263523121303210213032102130)) = box27704_3_gram13_run0 := by decide +kernel

private theorem box27704_3_gram13_run : box27704_3_gram1_right.bind (run row27704Orientation.signs 23 0x42815261a1b56132ba813210b132213061203210b2636053502121303210b2655263523121303210213032102130) = box27704_3_gram13_run0 :=
  box27704_3_gram13_run0_eq

private def box27704_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram13_run0 0 0 0 8 (67434296973385) false).map Grid.toRows)
private def box27704_3_gram13_left : Option (Grid 12) := box27704_3_gram13_leftRows.map Grid.ofRows
private theorem box27704_3_gram13_left_eq : splitChild? row27704Orientation.signs box27704_3_gram13_run0 0 0 0 8 (67434296973385) false = box27704_3_gram13_left := by decide +kernel

private def box27704_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram13_run0 0 0 0 8 (67434296973385) true).map Grid.toRows)
private def box27704_3_gram13_right : Option (Grid 12) := box27704_3_gram13_rightRows.map Grid.ofRows
private theorem box27704_3_gram13_right_eq : splitChild? row27704Orientation.signs box27704_3_gram13_run0 0 0 0 8 (67434296973385) true = box27704_3_gram13_right := by decide +kernel

private def box27704_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram13_left.bind (run row27704Orientation.signs 28 0x42a7a281a490a1b54081ba21a1b5ba21a021a2744281a4908490a480a095952195405410a0814081a0519541923154215021849091808230))).map Grid.toRows)
private def box27704_3_gram14_run0 : Option (Grid 12) := box27704_3_gram14_run0Rows.map Grid.ofRows
private theorem box27704_3_gram14_run0_eq : (box27704_3_gram13_left.bind (run row27704Orientation.signs 28 0x42a7a281a490a1b54081ba21a1b5ba21a021a2744281a4908490a480a095952195405410a0814081a0519541923154215021849091808230)) = box27704_3_gram14_run0 := by decide +kernel

private theorem box27704_3_gram14_run : box27704_3_gram13_left.bind (run row27704Orientation.signs 28 0x42a7a281a490a1b54081ba21a1b5ba21a021a2744281a4908490a480a095952195405410a0814081a0519541923154215021849091808230) = box27704_3_gram14_run0 :=
  box27704_3_gram14_run0_eq

def box27704_3_gram14 : Tree 12 := .close 28 0x42a7a281a490a1b54081ba21a1b5ba21a021a2744281a4908490a480a095952195405410a0814081a0519541923154215021849091808230
private theorem box27704_3_gram14_checked : box27704_3_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram14_run (by decide +kernel)

private def box27704_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram13_right.bind (run row27704Orientation.signs 7 0xa490a021a2839083a05150218230))).map Grid.toRows)
private def box27704_3_gram15_run0 : Option (Grid 12) := box27704_3_gram15_run0Rows.map Grid.ofRows
private theorem box27704_3_gram15_run0_eq : (box27704_3_gram13_right.bind (run row27704Orientation.signs 7 0xa490a021a2839083a05150218230)) = box27704_3_gram15_run0 := by decide +kernel

private theorem box27704_3_gram15_run : box27704_3_gram13_right.bind (run row27704Orientation.signs 7 0xa490a021a2839083a05150218230) = box27704_3_gram15_run0 :=
  box27704_3_gram15_run0_eq

private def box27704_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram15_run0 0 0 0 8 (90406185272195) false).map Grid.toRows)
private def box27704_3_gram15_left : Option (Grid 12) := box27704_3_gram15_leftRows.map Grid.ofRows
private theorem box27704_3_gram15_left_eq : splitChild? row27704Orientation.signs box27704_3_gram15_run0 0 0 0 8 (90406185272195) false = box27704_3_gram15_left := by decide +kernel

private def box27704_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram15_run0 0 0 0 8 (90406185272195) true).map Grid.toRows)
private def box27704_3_gram15_right : Option (Grid 12) := box27704_3_gram15_rightRows.map Grid.ofRows
private theorem box27704_3_gram15_right_eq : splitChild? row27704Orientation.signs box27704_3_gram15_run0 0 0 0 8 (90406185272195) true = box27704_3_gram15_right := by decide +kernel

private def box27704_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram15_left.bind (run row27704Orientation.signs 12 0x924042a7a27492839083a472a28142814081849082308130))).map Grid.toRows)
private def box27704_3_gram16_run0 : Option (Grid 12) := box27704_3_gram16_run0Rows.map Grid.ofRows
private theorem box27704_3_gram16_run0_eq : (box27704_3_gram15_left.bind (run row27704Orientation.signs 12 0x924042a7a27492839083a472a28142814081849082308130)) = box27704_3_gram16_run0 := by decide +kernel

private theorem box27704_3_gram16_run : box27704_3_gram15_left.bind (run row27704Orientation.signs 12 0x924042a7a27492839083a472a28142814081849082308130) = box27704_3_gram16_run0 :=
  box27704_3_gram16_run0_eq

def box27704_3_gram16 : Tree 12 := .close 12 0x924042a7a27492839083a472a28142814081849082308130
private theorem box27704_3_gram16_checked : box27704_3_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram16_run (by decide +kernel)

private def box27704_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram15_right.bind (run row27704Orientation.signs 9 0xa274a472a2814281a490a283a08282308130))).map Grid.toRows)
private def box27704_3_gram17_run0 : Option (Grid 12) := box27704_3_gram17_run0Rows.map Grid.ofRows
private theorem box27704_3_gram17_run0_eq : (box27704_3_gram15_right.bind (run row27704Orientation.signs 9 0xa274a472a2814281a490a283a08282308130)) = box27704_3_gram17_run0 := by decide +kernel

private theorem box27704_3_gram17_run : box27704_3_gram15_right.bind (run row27704Orientation.signs 9 0xa274a472a2814281a490a283a08282308130) = box27704_3_gram17_run0 :=
  box27704_3_gram17_run0_eq

def box27704_3_gram17 : Tree 12 := .close 9 0xa274a472a2814281a490a283a08282308130
private theorem box27704_3_gram17_checked : box27704_3_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram17_run (by decide +kernel)

def box27704_3_gram15 : Tree 12 := .split 7 0xa490a021a2839083a05150218230 0 8 (90406185272195) box27704_3_gram16 box27704_3_gram17
private theorem box27704_3_gram15_checked : box27704_3_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram15_run box27704_3_gram15_left_eq box27704_3_gram15_right_eq box27704_3_gram16_checked box27704_3_gram17_checked

def box27704_3_gram13 : Tree 12 := .split 23 0x42815261a1b56132ba813210b132213061203210b2636053502121303210b2655263523121303210213032102130 0 8 (67434296973385) box27704_3_gram14 box27704_3_gram15
private theorem box27704_3_gram13_checked : box27704_3_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram13_run box27704_3_gram13_left_eq box27704_3_gram13_right_eq box27704_3_gram14_checked box27704_3_gram15_checked

def box27704_3_gram1 : Tree 12 := .split 0 0x0 2 3 (83458714825123) box27704_3_gram2 box27704_3_gram13
private theorem box27704_3_gram1_checked : box27704_3_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram1_run box27704_3_gram1_left_eq box27704_3_gram1_right_eq box27704_3_gram2_checked box27704_3_gram13_checked

private theorem box27704_3_gram18_run : box27704_3_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_3_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_3_gram0_right

private def box27704_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_right 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box27704_3_gram18_left : Option (Grid 12) := box27704_3_gram18_leftRows.map Grid.ofRows
private theorem box27704_3_gram18_left_eq : splitChild? row27704Orientation.signs box27704_3_gram0_right 0 0 2 3 (83458714825123) false = box27704_3_gram18_left := by decide +kernel

private def box27704_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram0_right 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box27704_3_gram18_right : Option (Grid 12) := box27704_3_gram18_rightRows.map Grid.ofRows
private theorem box27704_3_gram18_right_eq : splitChild? row27704Orientation.signs box27704_3_gram0_right 0 0 2 3 (83458714825123) true = box27704_3_gram18_right := by decide +kernel

private def box27704_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram18_left.bind (run row27704Orientation.signs 4 0xb13252b6b2632130))).map Grid.toRows)
private def box27704_3_gram19_run0 : Option (Grid 12) := box27704_3_gram19_run0Rows.map Grid.ofRows
private theorem box27704_3_gram19_run0_eq : (box27704_3_gram18_left.bind (run row27704Orientation.signs 4 0xb13252b6b2632130)) = box27704_3_gram19_run0 := by decide +kernel

private theorem box27704_3_gram19_run : box27704_3_gram18_left.bind (run row27704Orientation.signs 4 0xb13252b6b2632130) = box27704_3_gram19_run0 :=
  box27704_3_gram19_run0_eq

private def box27704_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram19_run0 0 0 0 8 (159321850168625) false).map Grid.toRows)
private def box27704_3_gram19_left : Option (Grid 12) := box27704_3_gram19_leftRows.map Grid.ofRows
private theorem box27704_3_gram19_left_eq : splitChild? row27704Orientation.signs box27704_3_gram19_run0 0 0 0 8 (159321850168625) false = box27704_3_gram19_left := by decide +kernel

private def box27704_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram19_run0 0 0 0 8 (159321850168625) true).map Grid.toRows)
private def box27704_3_gram19_right : Option (Grid 12) := box27704_3_gram19_rightRows.map Grid.ofRows
private theorem box27704_3_gram19_right_eq : splitChild? row27704Orientation.signs box27704_3_gram19_run0 0 0 0 8 (159321850168625) true = box27704_3_gram19_right := by decide +kernel

private def box27704_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram19_left.bind (run row27704Orientation.signs 2 0xa0839083))).map Grid.toRows)
private def box27704_3_gram20_run0 : Option (Grid 12) := box27704_3_gram20_run0Rows.map Grid.ofRows
private theorem box27704_3_gram20_run0_eq : (box27704_3_gram19_left.bind (run row27704Orientation.signs 2 0xa0839083)) = box27704_3_gram20_run0 := by decide +kernel

private theorem box27704_3_gram20_run : box27704_3_gram19_left.bind (run row27704Orientation.signs 2 0xa0839083) = box27704_3_gram20_run0 :=
  box27704_3_gram20_run0_eq

private def box27704_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram20_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box27704_3_gram20_left : Option (Grid 12) := box27704_3_gram20_leftRows.map Grid.ofRows
private theorem box27704_3_gram20_left_eq : splitChild? row27704Orientation.signs box27704_3_gram20_run0 0 0 2 3 (50143489990882) false = box27704_3_gram20_left := by decide +kernel

private def box27704_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram20_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box27704_3_gram20_right : Option (Grid 12) := box27704_3_gram20_rightRows.map Grid.ofRows
private theorem box27704_3_gram20_right_eq : splitChild? row27704Orientation.signs box27704_3_gram20_run0 0 0 2 3 (50143489990882) true = box27704_3_gram20_right := by decide +kernel

private def box27704_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram20_left.bind (run row27704Orientation.signs 9 0xa251a1b5ba81b051b13221535032b2635263))).map Grid.toRows)
private def box27704_3_gram21_run0 : Option (Grid 12) := box27704_3_gram21_run0Rows.map Grid.ofRows
private theorem box27704_3_gram21_run0_eq : (box27704_3_gram20_left.bind (run row27704Orientation.signs 9 0xa251a1b5ba81b051b13221535032b2635263)) = box27704_3_gram21_run0 := by decide +kernel

private theorem box27704_3_gram21_run : box27704_3_gram20_left.bind (run row27704Orientation.signs 9 0xa251a1b5ba81b051b13221535032b2635263) = box27704_3_gram21_run0 :=
  box27704_3_gram21_run0_eq

private def box27704_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram21_run0 0 0 0 8 (136349961869815) false).map Grid.toRows)
private def box27704_3_gram21_left : Option (Grid 12) := box27704_3_gram21_leftRows.map Grid.ofRows
private theorem box27704_3_gram21_left_eq : splitChild? row27704Orientation.signs box27704_3_gram21_run0 0 0 0 8 (136349961869815) false = box27704_3_gram21_left := by decide +kernel

private def box27704_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram21_run0 0 0 0 8 (136349961869815) true).map Grid.toRows)
private def box27704_3_gram21_right : Option (Grid 12) := box27704_3_gram21_rightRows.map Grid.ofRows
private theorem box27704_3_gram21_right_eq : splitChild? row27704Orientation.signs box27704_3_gram21_run0 0 0 0 8 (136349961869815) true = box27704_3_gram21_right := by decide +kernel

private def box27704_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram21_left.bind (run row27704Orientation.signs 5 0x42a7b481a48143808130))).map Grid.toRows)
private def box27704_3_gram22_run0 : Option (Grid 12) := box27704_3_gram22_run0Rows.map Grid.ofRows
private theorem box27704_3_gram22_run0_eq : (box27704_3_gram21_left.bind (run row27704Orientation.signs 5 0x42a7b481a48143808130)) = box27704_3_gram22_run0 := by decide +kernel

private theorem box27704_3_gram22_run : box27704_3_gram21_left.bind (run row27704Orientation.signs 5 0x42a7b481a48143808130) = box27704_3_gram22_run0 :=
  box27704_3_gram22_run0_eq

private def box27704_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram22_run0 0 0 2 3 (33485877573762) false).map Grid.toRows)
private def box27704_3_gram22_left : Option (Grid 12) := box27704_3_gram22_leftRows.map Grid.ofRows
private theorem box27704_3_gram22_left_eq : splitChild? row27704Orientation.signs box27704_3_gram22_run0 0 0 2 3 (33485877573762) false = box27704_3_gram22_left := by decide +kernel

private def box27704_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram22_run0 0 0 2 3 (33485877573762) true).map Grid.toRows)
private def box27704_3_gram22_right : Option (Grid 12) := box27704_3_gram22_rightRows.map Grid.ofRows
private theorem box27704_3_gram22_right_eq : splitChild? row27704Orientation.signs box27704_3_gram22_run0 0 0 2 3 (33485877573762) true = box27704_3_gram22_right := by decide +kernel

private def box27704_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram22_left.bind (run row27704Orientation.signs 16 0xb450b420541042a7a2b552b3b263b053b482b0325032b4515421823052302130))).map Grid.toRows)
private def box27704_3_gram23_run0 : Option (Grid 12) := box27704_3_gram23_run0Rows.map Grid.ofRows
private theorem box27704_3_gram23_run0_eq : (box27704_3_gram22_left.bind (run row27704Orientation.signs 16 0xb450b420541042a7a2b552b3b263b053b482b0325032b4515421823052302130)) = box27704_3_gram23_run0 := by decide +kernel

private theorem box27704_3_gram23_run : box27704_3_gram22_left.bind (run row27704Orientation.signs 16 0xb450b420541042a7a2b552b3b263b053b482b0325032b4515421823052302130) = box27704_3_gram23_run0 :=
  box27704_3_gram23_run0_eq

def box27704_3_gram23 : Tree 12 := .close 16 0xb450b420541042a7a2b552b3b263b053b482b0325032b4515421823052302130
private theorem box27704_3_gram23_checked : box27704_3_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram23_run (by decide +kernel)

private def box27704_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram22_right.bind (run row27704Orientation.signs 6 0xa274a472a281423182302130))).map Grid.toRows)
private def box27704_3_gram24_run0 : Option (Grid 12) := box27704_3_gram24_run0Rows.map Grid.ofRows
private theorem box27704_3_gram24_run0_eq : (box27704_3_gram22_right.bind (run row27704Orientation.signs 6 0xa274a472a281423182302130)) = box27704_3_gram24_run0 := by decide +kernel

private theorem box27704_3_gram24_run : box27704_3_gram22_right.bind (run row27704Orientation.signs 6 0xa274a472a281423182302130) = box27704_3_gram24_run0 :=
  box27704_3_gram24_run0_eq

def box27704_3_gram24 : Tree 12 := .close 6 0xa274a472a281423182302130
private theorem box27704_3_gram24_checked : box27704_3_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram24_run (by decide +kernel)

def box27704_3_gram22 : Tree 12 := .split 5 0x42a7b481a48143808130 2 3 (33485877573762) box27704_3_gram23 box27704_3_gram24
private theorem box27704_3_gram22_checked : box27704_3_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram22_run box27704_3_gram22_left_eq box27704_3_gram22_right_eq box27704_3_gram23_checked box27704_3_gram24_checked

private def box27704_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram21_right.bind (run row27704Orientation.signs 32 0xb053b3825082b0424281b451854154b08240b420b09842a7b432a481a281b451541042a7a1b5a2b38193b483ba324391a480a3809140a0914091914091309083a2814081918082308130))).map Grid.toRows)
private def box27704_3_gram25_run0 : Option (Grid 12) := box27704_3_gram25_run0Rows.map Grid.ofRows
private theorem box27704_3_gram25_run0_eq : (box27704_3_gram21_right.bind (run row27704Orientation.signs 32 0xb053b3825082b0424281b451854154b08240b420b09842a7b432a481a281b451541042a7a1b5a2b38193b483ba324391a480a3809140a0914091914091309083a2814081918082308130)) = box27704_3_gram25_run0 := by decide +kernel

private def box27704_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram25_run0.bind (run row27704Orientation.signs 5 0xb053b3825082b0424281))).map Grid.toRows)
private def box27704_3_gram25_run32 : Option (Grid 12) := box27704_3_gram25_run32Rows.map Grid.ofRows
private theorem box27704_3_gram25_run32_eq : (box27704_3_gram25_run0.bind (run row27704Orientation.signs 5 0xb053b3825082b0424281)) = box27704_3_gram25_run32 := by decide +kernel

private theorem box27704_3_gram25_run : box27704_3_gram21_right.bind (run row27704Orientation.signs 37 0xb053b3825082b0424281b451854154b08240b420b09842a7b432a481a281b451541042a7a1b5a2b38193b483ba324391a480a3809140a0914091914091309083a2814081918082308130) = box27704_3_gram25_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0xb053b3825082b0424281b451854154b08240b420b09842a7b432a481a281b451541042a7a1b5a2b38193b483ba324391a480a3809140a0914091914091309083a2814081918082308130 box27704_3_gram25_run0_eq (box27704_3_gram25_run32_eq)

def box27704_3_gram25 : Tree 12 := .close 37 0xb053b3825082b0424281b451854154b08240b420b09842a7b432a481a281b451541042a7a1b5a2b38193b483ba324391a480a3809140a0914091914091309083a2814081918082308130
private theorem box27704_3_gram25_checked : box27704_3_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram25_run (by decide +kernel)

def box27704_3_gram21 : Tree 12 := .split 9 0xa251a1b5ba81b051b13221535032b2635263 0 8 (136349961869815) box27704_3_gram22 box27704_3_gram25
private theorem box27704_3_gram21_checked : box27704_3_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram21_run box27704_3_gram21_left_eq box27704_3_gram21_right_eq box27704_3_gram22_checked box27704_3_gram25_checked

private def box27704_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram20_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b13282b3b2632130))).map Grid.toRows)
private def box27704_3_gram26_run0 : Option (Grid 12) := box27704_3_gram26_run0Rows.map Grid.ofRows
private theorem box27704_3_gram26_run0_eq : (box27704_3_gram20_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b13282b3b2632130)) = box27704_3_gram26_run0 := by decide +kernel

private theorem box27704_3_gram26_run : box27704_3_gram20_right.bind (run row27704Orientation.signs 6 0xa1b5ba81b13282b3b2632130) = box27704_3_gram26_run0 :=
  box27704_3_gram26_run0_eq

private def box27704_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram26_run0 0 0 0 8 (136349961869815) false).map Grid.toRows)
private def box27704_3_gram26_left : Option (Grid 12) := box27704_3_gram26_leftRows.map Grid.ofRows
private theorem box27704_3_gram26_left_eq : splitChild? row27704Orientation.signs box27704_3_gram26_run0 0 0 0 8 (136349961869815) false = box27704_3_gram26_left := by decide +kernel

private def box27704_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram26_run0 0 0 0 8 (136349961869815) true).map Grid.toRows)
private def box27704_3_gram26_right : Option (Grid 12) := box27704_3_gram26_rightRows.map Grid.ofRows
private theorem box27704_3_gram26_right_eq : splitChild? row27704Orientation.signs box27704_3_gram26_run0 0 0 0 8 (136349961869815) true = box27704_3_gram26_right := by decide +kernel

private def box27704_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram26_left.bind (run row27704Orientation.signs 8 0x42a7a472a481a2814281a28082308130))).map Grid.toRows)
private def box27704_3_gram27_run0 : Option (Grid 12) := box27704_3_gram27_run0Rows.map Grid.ofRows
private theorem box27704_3_gram27_run0_eq : (box27704_3_gram26_left.bind (run row27704Orientation.signs 8 0x42a7a472a481a2814281a28082308130)) = box27704_3_gram27_run0 := by decide +kernel

private theorem box27704_3_gram27_run : box27704_3_gram26_left.bind (run row27704Orientation.signs 8 0x42a7a472a481a2814281a28082308130) = box27704_3_gram27_run0 :=
  box27704_3_gram27_run0_eq

def box27704_3_gram27 : Tree 12 := .close 8 0x42a7a472a481a2814281a28082308130
private theorem box27704_3_gram27_checked : box27704_3_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram27_run (by decide +kernel)

private def box27704_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram26_right.bind (run row27704Orientation.signs 11 0xa274a472a481a2814281423184904380a28082308130))).map Grid.toRows)
private def box27704_3_gram28_run0 : Option (Grid 12) := box27704_3_gram28_run0Rows.map Grid.ofRows
private theorem box27704_3_gram28_run0_eq : (box27704_3_gram26_right.bind (run row27704Orientation.signs 11 0xa274a472a481a2814281423184904380a28082308130)) = box27704_3_gram28_run0 := by decide +kernel

private theorem box27704_3_gram28_run : box27704_3_gram26_right.bind (run row27704Orientation.signs 11 0xa274a472a481a2814281423184904380a28082308130) = box27704_3_gram28_run0 :=
  box27704_3_gram28_run0_eq

def box27704_3_gram28 : Tree 12 := .close 11 0xa274a472a481a2814281423184904380a28082308130
private theorem box27704_3_gram28_checked : box27704_3_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram28_run (by decide +kernel)

def box27704_3_gram26 : Tree 12 := .split 6 0xa1b5ba81b13282b3b2632130 0 8 (136349961869815) box27704_3_gram27 box27704_3_gram28
private theorem box27704_3_gram26_checked : box27704_3_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram26_run box27704_3_gram26_left_eq box27704_3_gram26_right_eq box27704_3_gram27_checked box27704_3_gram28_checked

def box27704_3_gram20 : Tree 12 := .split 2 0xa0839083 2 3 (50143489990882) box27704_3_gram21 box27704_3_gram26
private theorem box27704_3_gram20_checked : box27704_3_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram19_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram20_run box27704_3_gram20_left_eq box27704_3_gram20_right_eq box27704_3_gram21_checked box27704_3_gram26_checked

private def box27704_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram19_right.bind (run row27704Orientation.signs 3 0x914090839180))).map Grid.toRows)
private def box27704_3_gram29_run0 : Option (Grid 12) := box27704_3_gram29_run0Rows.map Grid.ofRows
private theorem box27704_3_gram29_run0_eq : (box27704_3_gram19_right.bind (run row27704Orientation.signs 3 0x914090839180)) = box27704_3_gram29_run0 := by decide +kernel

private theorem box27704_3_gram29_run : box27704_3_gram19_right.bind (run row27704Orientation.signs 3 0x914090839180) = box27704_3_gram29_run0 :=
  box27704_3_gram29_run0_eq

private def box27704_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram29_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box27704_3_gram29_left : Option (Grid 12) := box27704_3_gram29_leftRows.map Grid.ofRows
private theorem box27704_3_gram29_left_eq : splitChild? row27704Orientation.signs box27704_3_gram29_run0 0 0 2 3 (50143489990882) false = box27704_3_gram29_left := by decide +kernel

private def box27704_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram29_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box27704_3_gram29_right : Option (Grid 12) := box27704_3_gram29_rightRows.map Grid.ofRows
private theorem box27704_3_gram29_right_eq : splitChild? row27704Orientation.signs box27704_3_gram29_run0 0 0 2 3 (50143489990882) true = box27704_3_gram29_right := by decide +kernel

private theorem box27704_3_gram30_run : box27704_3_gram29_left.bind (run row27704Orientation.signs 0 0x0) = box27704_3_gram29_left :=
  run_from_zero row27704Orientation.signs 0 box27704_3_gram29_left

private def box27704_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram29_left 0 0 0 8 (182293738467435) false).map Grid.toRows)
private def box27704_3_gram30_left : Option (Grid 12) := box27704_3_gram30_leftRows.map Grid.ofRows
private theorem box27704_3_gram30_left_eq : splitChild? row27704Orientation.signs box27704_3_gram29_left 0 0 0 8 (182293738467435) false = box27704_3_gram30_left := by decide +kernel

private def box27704_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_3_gram29_left 0 0 0 8 (182293738467435) true).map Grid.toRows)
private def box27704_3_gram30_right : Option (Grid 12) := box27704_3_gram30_rightRows.map Grid.ofRows
private theorem box27704_3_gram30_right_eq : splitChild? row27704Orientation.signs box27704_3_gram29_left 0 0 0 8 (182293738467435) true = box27704_3_gram30_right := by decide +kernel

private def box27704_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram30_left.bind (run row27704Orientation.signs 3 0x109391808130))).map Grid.toRows)
private def box27704_3_gram31_run0 : Option (Grid 12) := box27704_3_gram31_run0Rows.map Grid.ofRows
private theorem box27704_3_gram31_run0_eq : (box27704_3_gram30_left.bind (run row27704Orientation.signs 3 0x109391808130)) = box27704_3_gram31_run0 := by decide +kernel

private theorem box27704_3_gram31_run : box27704_3_gram30_left.bind (run row27704Orientation.signs 3 0x109391808130) = box27704_3_gram31_run0 :=
  box27704_3_gram31_run0_eq

def box27704_3_gram31 : Tree 12 := .close 3 0x109391808130
private theorem box27704_3_gram31_checked : box27704_3_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box27704_3_gram31_run (by decide +kernel)

private def box27704_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram30_right.bind (run row27704Orientation.signs 3 0x983181909180))).map Grid.toRows)
private def box27704_3_gram32_run0 : Option (Grid 12) := box27704_3_gram32_run0Rows.map Grid.ofRows
private theorem box27704_3_gram32_run0_eq : (box27704_3_gram30_right.bind (run row27704Orientation.signs 3 0x983181909180)) = box27704_3_gram32_run0 := by decide +kernel

private theorem box27704_3_gram32_run : box27704_3_gram30_right.bind (run row27704Orientation.signs 3 0x983181909180) = box27704_3_gram32_run0 :=
  box27704_3_gram32_run0_eq

def box27704_3_gram32 : Tree 12 := .close 3 0x983181909180
private theorem box27704_3_gram32_checked : box27704_3_gram32.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram32_run (by decide +kernel)

def box27704_3_gram30 : Tree 12 := .split 0 0x0 0 8 (182293738467435) box27704_3_gram31 box27704_3_gram32
private theorem box27704_3_gram30_checked : box27704_3_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram29_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram30_run box27704_3_gram30_left_eq box27704_3_gram30_right_eq box27704_3_gram31_checked box27704_3_gram32_checked

private def box27704_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram29_right.bind (run row27704Orientation.signs 21 0xb083b092b38292819041b2308230913081302130b32032b882b38193b283b08391329281b02182302130))).map Grid.toRows)
private def box27704_3_gram33_run0 : Option (Grid 12) := box27704_3_gram33_run0Rows.map Grid.ofRows
private theorem box27704_3_gram33_run0_eq : (box27704_3_gram29_right.bind (run row27704Orientation.signs 21 0xb083b092b38292819041b2308230913081302130b32032b882b38193b283b08391329281b02182302130)) = box27704_3_gram33_run0 := by decide +kernel

private theorem box27704_3_gram33_run : box27704_3_gram29_right.bind (run row27704Orientation.signs 21 0xb083b092b38292819041b2308230913081302130b32032b882b38193b283b08391329281b02182302130) = box27704_3_gram33_run0 :=
  box27704_3_gram33_run0_eq

def box27704_3_gram33 : Tree 12 := .close 21 0xb083b092b38292819041b2308230913081302130b32032b882b38193b283b08391329281b02182302130
private theorem box27704_3_gram33_checked : box27704_3_gram33.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram33_run (by decide +kernel)

def box27704_3_gram29 : Tree 12 := .split 3 0x914090839180 2 3 (50143489990882) box27704_3_gram30 box27704_3_gram33
private theorem box27704_3_gram29_checked : box27704_3_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram29_run box27704_3_gram29_left_eq box27704_3_gram29_right_eq box27704_3_gram30_checked box27704_3_gram33_checked

def box27704_3_gram19 : Tree 12 := .split 4 0xb13252b6b2632130 0 8 (159321850168625) box27704_3_gram20 box27704_3_gram29
private theorem box27704_3_gram19_checked : box27704_3_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box27704_3_gram19_run box27704_3_gram19_left_eq box27704_3_gram19_right_eq box27704_3_gram20_checked box27704_3_gram29_checked

private def box27704_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_3_gram18_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283928321303210a298b98282302130))).map Grid.toRows)
private def box27704_3_gram34_run0 : Option (Grid 12) := box27704_3_gram34_run0Rows.map Grid.ofRows
private theorem box27704_3_gram34_run0_eq : (box27704_3_gram18_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283928321303210a298b98282302130)) = box27704_3_gram34_run0 := by decide +kernel

private theorem box27704_3_gram34_run : box27704_3_gram18_right.bind (run row27704Orientation.signs 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283928321303210a298b98282302130) = box27704_3_gram34_run0 :=
  box27704_3_gram34_run0_eq

def box27704_3_gram34 : Tree 12 := .close 29 0x42a7a274a472a29142814231a49043803210a1b59283a0839083ba92a082b132913280322130321082b3b283928321303210a298b98282302130
private theorem box27704_3_gram34_checked : box27704_3_gram34.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_3_gram34_run (by decide +kernel)

def box27704_3_gram18 : Tree 12 := .split 0 0x0 2 3 (83458714825123) box27704_3_gram19 box27704_3_gram34
private theorem box27704_3_gram18_checked : box27704_3_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_3_gram18_run box27704_3_gram18_left_eq box27704_3_gram18_right_eq box27704_3_gram19_checked box27704_3_gram34_checked

def box27704_3_gram0 : Tree 12 := .split 6 0x3210213032102130321065b3 0 8 (113378073571005) box27704_3_gram1 box27704_3_gram18
private theorem box27704_3_gram0_checked : box27704_3_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_3_start = true :=
  Tree.checkToFrom_split_eq box27704_3_gram0_run box27704_3_gram0_left_eq box27704_3_gram0_right_eq box27704_3_gram1_checked box27704_3_gram18_checked

def box27704_3 : CoherenceTree 12 := .box box27704_3_gram0

theorem box27704_3_checked : box27704_3.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27704_3_gram0)
    box27704_3_start_eq box27704_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
