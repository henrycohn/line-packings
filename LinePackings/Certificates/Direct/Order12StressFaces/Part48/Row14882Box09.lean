module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14882_9_start : Option (Grid 12) := box14882_9_startRows.map Grid.ofRows
private theorem box14882_9_start_eq : (some (angleStart row14882Pattern row14882Cuts (207112806300908, 207482242207841))) = box14882_9_start := by decide +kernel

private def box14882_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_start.bind (run row14882Orientation.signs 4 0x928675b35183b973))).map Grid.toRows)
private def box14882_9_gram0_run0 : Option (Grid 12) := box14882_9_gram0_run0Rows.map Grid.ofRows
private theorem box14882_9_gram0_run0_eq : (box14882_9_start.bind (run row14882Orientation.signs 4 0x928675b35183b973)) = box14882_9_gram0_run0 := by decide +kernel

private theorem box14882_9_gram0_run : box14882_9_start.bind (run row14882Orientation.signs 4 0x928675b35183b973) = box14882_9_gram0_run0 :=
  box14882_9_gram0_run0_eq

private def box14882_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram0_run0 0 0 2 7 (114872357371953) false).map Grid.toRows)
private def box14882_9_gram0_left : Option (Grid 12) := box14882_9_gram0_leftRows.map Grid.ofRows
private theorem box14882_9_gram0_left_eq : splitChild? row14882Orientation.signs box14882_9_gram0_run0 0 0 2 7 (114872357371953) false = box14882_9_gram0_left := by decide +kernel

private def box14882_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram0_run0 0 0 2 7 (114872357371953) true).map Grid.toRows)
private def box14882_9_gram0_right : Option (Grid 12) := box14882_9_gram0_rightRows.map Grid.ofRows
private theorem box14882_9_gram0_right_eq : splitChild? row14882Orientation.signs box14882_9_gram0_run0 0 0 2 7 (114872357371953) true = box14882_9_gram0_right := by decide +kernel

private theorem box14882_9_gram1_run : box14882_9_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_9_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_9_gram0_left

private def box14882_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram0_left 0 0 2 3 (88332934911542) false).map Grid.toRows)
private def box14882_9_gram1_left : Option (Grid 12) := box14882_9_gram1_leftRows.map Grid.ofRows
private theorem box14882_9_gram1_left_eq : splitChild? row14882Orientation.signs box14882_9_gram0_left 0 0 2 3 (88332934911542) false = box14882_9_gram1_left := by decide +kernel

private def box14882_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram0_left 0 0 2 3 (88332934911542) true).map Grid.toRows)
private def box14882_9_gram1_right : Option (Grid 12) := box14882_9_gram1_rightRows.map Grid.ofRows
private theorem box14882_9_gram1_right_eq : splitChild? row14882Orientation.signs box14882_9_gram0_left 0 0 2 3 (88332934911542) true = box14882_9_gram1_right := by decide +kernel

private def box14882_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130))).map Grid.toRows)
private def box14882_9_gram2_run0 : Option (Grid 12) := box14882_9_gram2_run0Rows.map Grid.ofRows
private theorem box14882_9_gram2_run0_eq : (box14882_9_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130)) = box14882_9_gram2_run0 := by decide +kernel

private theorem box14882_9_gram2_run : box14882_9_gram1_left.bind (run row14882Orientation.signs 3 0x612092712130) = box14882_9_gram2_run0 :=
  box14882_9_gram2_run0_eq

private def box14882_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_run0 0 0 2 7 (69094882116933) false).map Grid.toRows)
private def box14882_9_gram2_left : Option (Grid 12) := box14882_9_gram2_leftRows.map Grid.ofRows
private theorem box14882_9_gram2_left_eq : splitChild? row14882Orientation.signs box14882_9_gram2_run0 0 0 2 7 (69094882116933) false = box14882_9_gram2_left := by decide +kernel

private def box14882_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_run0 0 0 2 7 (69094882116933) true).map Grid.toRows)
private def box14882_9_gram2_right : Option (Grid 12) := box14882_9_gram2_rightRows.map Grid.ofRows
private theorem box14882_9_gram2_right_eq : splitChild? row14882Orientation.signs box14882_9_gram2_run0 0 0 2 7 (69094882116933) true = box14882_9_gram2_right := by decide +kernel

private theorem box14882_9_gram3_run : box14882_9_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_9_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_9_gram2_left

private def box14882_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_left 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box14882_9_gram3_left : Option (Grid 12) := box14882_9_gram3_leftRows.map Grid.ofRows
private theorem box14882_9_gram3_left_eq : splitChild? row14882Orientation.signs box14882_9_gram2_left 0 0 2 3 (55825170886728) false = box14882_9_gram3_left := by decide +kernel

private def box14882_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_left 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box14882_9_gram3_right : Option (Grid 12) := box14882_9_gram3_rightRows.map Grid.ofRows
private theorem box14882_9_gram3_right_eq : splitChild? row14882Orientation.signs box14882_9_gram2_left 0 0 2 3 (55825170886728) true = box14882_9_gram3_right := by decide +kernel

private def box14882_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram3_left.bind (run row14882Orientation.signs 3 0x82656582b253))).map Grid.toRows)
private def box14882_9_gram4_run0 : Option (Grid 12) := box14882_9_gram4_run0Rows.map Grid.ofRows
private theorem box14882_9_gram4_run0_eq : (box14882_9_gram3_left.bind (run row14882Orientation.signs 3 0x82656582b253)) = box14882_9_gram4_run0 := by decide +kernel

private theorem box14882_9_gram4_run : box14882_9_gram3_left.bind (run row14882Orientation.signs 3 0x82656582b253) = box14882_9_gram4_run0 :=
  box14882_9_gram4_run0_eq

private def box14882_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram4_run0 0 0 2 7 (46206144489423) false).map Grid.toRows)
private def box14882_9_gram4_left : Option (Grid 12) := box14882_9_gram4_leftRows.map Grid.ofRows
private theorem box14882_9_gram4_left_eq : splitChild? row14882Orientation.signs box14882_9_gram4_run0 0 0 2 7 (46206144489423) false = box14882_9_gram4_left := by decide +kernel

private def box14882_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram4_run0 0 0 2 7 (46206144489423) true).map Grid.toRows)
private def box14882_9_gram4_right : Option (Grid 12) := box14882_9_gram4_rightRows.map Grid.ofRows
private theorem box14882_9_gram4_right_eq : splitChild? row14882Orientation.signs box14882_9_gram4_run0 0 0 2 7 (46206144489423) true = box14882_9_gram4_right := by decide +kernel

private def box14882_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram4_left.bind (run row14882Orientation.signs 9 0x312032989287218782656582865292738273))).map Grid.toRows)
private def box14882_9_gram5_run0 : Option (Grid 12) := box14882_9_gram5_run0Rows.map Grid.ofRows
private theorem box14882_9_gram5_run0_eq : (box14882_9_gram4_left.bind (run row14882Orientation.signs 9 0x312032989287218782656582865292738273)) = box14882_9_gram5_run0 := by decide +kernel

private theorem box14882_9_gram5_run : box14882_9_gram4_left.bind (run row14882Orientation.signs 9 0x312032989287218782656582865292738273) = box14882_9_gram5_run0 :=
  box14882_9_gram5_run0_eq

def box14882_9_gram5 : Tree 12 := .close 9 0x312032989287218782656582865292738273
private theorem box14882_9_gram5_checked : box14882_9_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_9_gram5_run (by decide +kernel)

private def box14882_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram4_right.bind (run row14882Orientation.signs 7 0x8265865265328273637260727032))).map Grid.toRows)
private def box14882_9_gram6_run0 : Option (Grid 12) := box14882_9_gram6_run0Rows.map Grid.ofRows
private theorem box14882_9_gram6_run0_eq : (box14882_9_gram4_right.bind (run row14882Orientation.signs 7 0x8265865265328273637260727032)) = box14882_9_gram6_run0 := by decide +kernel

private theorem box14882_9_gram6_run : box14882_9_gram4_right.bind (run row14882Orientation.signs 7 0x8265865265328273637260727032) = box14882_9_gram6_run0 :=
  box14882_9_gram6_run0_eq

private def box14882_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram6_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box14882_9_gram6_left : Option (Grid 12) := box14882_9_gram6_leftRows.map Grid.ofRows
private theorem box14882_9_gram6_left_eq : splitChild? row14882Orientation.signs box14882_9_gram6_run0 0 0 2 3 (39571288874321) false = box14882_9_gram6_left := by decide +kernel

private def box14882_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram6_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box14882_9_gram6_right : Option (Grid 12) := box14882_9_gram6_rightRows.map Grid.ofRows
private theorem box14882_9_gram6_right_eq : splitChild? row14882Orientation.signs box14882_9_gram6_run0 0 0 2 3 (39571288874321) true = box14882_9_gram6_right := by decide +kernel

private def box14882_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram6_left.bind (run row14882Orientation.signs 32 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285a1b4ba92a8925082b9726052b832b132b8978265b253658253825082b9729672b372a0628652a2865086b285826596839273827380736172b832653270322130))).map Grid.toRows)
private def box14882_9_gram7_run0 : Option (Grid 12) := box14882_9_gram7_run0Rows.map Grid.ofRows
private theorem box14882_9_gram7_run0_eq : (box14882_9_gram6_left.bind (run row14882Orientation.signs 32 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285a1b4ba92a8925082b9726052b832b132b8978265b253658253825082b9729672b372a0628652a2865086b285826596839273827380736172b832653270322130)) = box14882_9_gram7_run0 := by decide +kernel

private def box14882_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram7_run0.bind (run row14882Orientation.signs 19 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285))).map Grid.toRows)
private def box14882_9_gram7_run32 : Option (Grid 12) := box14882_9_gram7_run32Rows.map Grid.ofRows
private theorem box14882_9_gram7_run32_eq : (box14882_9_gram7_run0.bind (run row14882Orientation.signs 19 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285)) = box14882_9_gram7_run32 := by decide +kernel

private theorem box14882_9_gram7_run : box14882_9_gram6_left.bind (run row14882Orientation.signs 51 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285a1b4ba92a8925082b9726052b832b132b8978265b253658253825082b9729672b372a0628652a2865086b285826596839273827380736172b832653270322130) = box14882_9_gram7_run32 :=
  run_from_eq row14882Orientation.signs 32 19 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285a1b4ba92a8925082b9726052b832b132b8978265b253658253825082b9729672b372a0628652a2865086b285826596839273827380736172b832653270322130 box14882_9_gram7_run0_eq (box14882_9_gram7_run32_eq)

def box14882_9_gram7 : Tree 12 := .close 51 0xa186a1b4ba92b972b132a861a890618086a9b285b872b372a0626052a281a081a8616180b285a1b4ba92a8925082b9726052b832b132b8978265b253658253825082b9729672b372a0628652a2865086b285826596839273827380736172b832653270322130
private theorem box14882_9_gram7_checked : box14882_9_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_9_gram7_run (by decide +kernel)

private def box14882_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram6_right.bind (run row14882Orientation.signs 32 0x61a5a1b4ba92a592659295825182b9729672b1726172a162713292718271618072309130a296a5869586a286b285819396839673927382739173217390738073b8726372713251327032603272302130))).map Grid.toRows)
private def box14882_9_gram8_run0 : Option (Grid 12) := box14882_9_gram8_run0Rows.map Grid.ofRows
private theorem box14882_9_gram8_run0_eq : (box14882_9_gram6_right.bind (run row14882Orientation.signs 32 0x61a5a1b4ba92a592659295825182b9729672b1726172a162713292718271618072309130a296a5869586a286b285819396839673927382739173217390738073b8726372713251327032603272302130)) = box14882_9_gram8_run0 := by decide +kernel

private def box14882_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram8_run0.bind (run row14882Orientation.signs 8 0x61a5a1b4ba92a592659295825182b972))).map Grid.toRows)
private def box14882_9_gram8_run32 : Option (Grid 12) := box14882_9_gram8_run32Rows.map Grid.ofRows
private theorem box14882_9_gram8_run32_eq : (box14882_9_gram8_run0.bind (run row14882Orientation.signs 8 0x61a5a1b4ba92a592659295825182b972)) = box14882_9_gram8_run32 := by decide +kernel

private theorem box14882_9_gram8_run : box14882_9_gram6_right.bind (run row14882Orientation.signs 40 0x61a5a1b4ba92a592659295825182b9729672b1726172a162713292718271618072309130a296a5869586a286b285819396839673927382739173217390738073b8726372713251327032603272302130) = box14882_9_gram8_run32 :=
  run_from_eq row14882Orientation.signs 32 8 0x61a5a1b4ba92a592659295825182b9729672b1726172a162713292718271618072309130a296a5869586a286b285819396839673927382739173217390738073b8726372713251327032603272302130 box14882_9_gram8_run0_eq (box14882_9_gram8_run32_eq)

def box14882_9_gram8 : Tree 12 := .close 40 0x61a5a1b4ba92a592659295825182b9729672b1726172a162713292718271618072309130a296a5869586a286b285819396839673927382739173217390738073b8726372713251327032603272302130
private theorem box14882_9_gram8_checked : box14882_9_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram8_run (by decide +kernel)

def box14882_9_gram6 : Tree 12 := .split 7 0x8265865265328273637260727032 2 3 (39571288874321) box14882_9_gram7 box14882_9_gram8
private theorem box14882_9_gram6_checked : box14882_9_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_9_gram6_run box14882_9_gram6_left_eq box14882_9_gram6_right_eq box14882_9_gram7_checked box14882_9_gram8_checked

def box14882_9_gram4 : Tree 12 := .split 3 0x82656582b253 2 7 (46206144489423) box14882_9_gram5 box14882_9_gram6
private theorem box14882_9_gram4_checked : box14882_9_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram4_run box14882_9_gram4_left_eq box14882_9_gram4_right_eq box14882_9_gram5_checked box14882_9_gram6_checked

private def box14882_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_9_gram9_run0 : Option (Grid 12) := box14882_9_gram9_run0Rows.map Grid.ofRows
private theorem box14882_9_gram9_run0_eq : (box14882_9_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_9_gram9_run0 := by decide +kernel

private theorem box14882_9_gram9_run : box14882_9_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_9_gram9_run0 :=
  box14882_9_gram9_run0_eq

def box14882_9_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_9_gram9_checked : box14882_9_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram9_run (by decide +kernel)

def box14882_9_gram3 : Tree 12 := .split 0 0x0 2 3 (55825170886728) box14882_9_gram4 box14882_9_gram9
private theorem box14882_9_gram3_checked : box14882_9_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram3_run box14882_9_gram3_left_eq box14882_9_gram3_right_eq box14882_9_gram4_checked box14882_9_gram9_checked

private theorem box14882_9_gram10_run : box14882_9_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_9_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_9_gram2_right

private def box14882_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_right 0 0 2 3 (55825170886728) false).map Grid.toRows)
private def box14882_9_gram10_left : Option (Grid 12) := box14882_9_gram10_leftRows.map Grid.ofRows
private theorem box14882_9_gram10_left_eq : splitChild? row14882Orientation.signs box14882_9_gram2_right 0 0 2 3 (55825170886728) false = box14882_9_gram10_left := by decide +kernel

private def box14882_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram2_right 0 0 2 3 (55825170886728) true).map Grid.toRows)
private def box14882_9_gram10_right : Option (Grid 12) := box14882_9_gram10_rightRows.map Grid.ofRows
private theorem box14882_9_gram10_right_eq : splitChild? row14882Orientation.signs box14882_9_gram2_right 0 0 2 3 (55825170886728) true = box14882_9_gram10_right := by decide +kernel

private def box14882_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram10_left.bind (run row14882Orientation.signs 2 0xb8728273))).map Grid.toRows)
private def box14882_9_gram11_run0 : Option (Grid 12) := box14882_9_gram11_run0Rows.map Grid.ofRows
private theorem box14882_9_gram11_run0_eq : (box14882_9_gram10_left.bind (run row14882Orientation.signs 2 0xb8728273)) = box14882_9_gram11_run0 := by decide +kernel

private theorem box14882_9_gram11_run : box14882_9_gram10_left.bind (run row14882Orientation.signs 2 0xb8728273) = box14882_9_gram11_run0 :=
  box14882_9_gram11_run0_eq

private def box14882_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram11_run0 0 0 2 7 (91983619744443) false).map Grid.toRows)
private def box14882_9_gram11_left : Option (Grid 12) := box14882_9_gram11_leftRows.map Grid.ofRows
private theorem box14882_9_gram11_left_eq : splitChild? row14882Orientation.signs box14882_9_gram11_run0 0 0 2 7 (91983619744443) false = box14882_9_gram11_left := by decide +kernel

private def box14882_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram11_run0 0 0 2 7 (91983619744443) true).map Grid.toRows)
private def box14882_9_gram11_right : Option (Grid 12) := box14882_9_gram11_rightRows.map Grid.ofRows
private theorem box14882_9_gram11_right_eq : splitChild? row14882Orientation.signs box14882_9_gram11_run0 0 0 2 7 (91983619744443) true = box14882_9_gram11_right := by decide +kernel

private def box14882_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram11_left.bind (run row14882Orientation.signs 1 0x6072))).map Grid.toRows)
private def box14882_9_gram12_run0 : Option (Grid 12) := box14882_9_gram12_run0Rows.map Grid.ofRows
private theorem box14882_9_gram12_run0_eq : (box14882_9_gram11_left.bind (run row14882Orientation.signs 1 0x6072)) = box14882_9_gram12_run0 := by decide +kernel

private theorem box14882_9_gram12_run : box14882_9_gram11_left.bind (run row14882Orientation.signs 1 0x6072) = box14882_9_gram12_run0 :=
  box14882_9_gram12_run0_eq

private def box14882_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram12_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box14882_9_gram12_left : Option (Grid 12) := box14882_9_gram12_leftRows.map Grid.ofRows
private theorem box14882_9_gram12_left_eq : splitChild? row14882Orientation.signs box14882_9_gram12_run0 0 0 2 3 (39571288874321) false = box14882_9_gram12_left := by decide +kernel

private def box14882_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram12_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box14882_9_gram12_right : Option (Grid 12) := box14882_9_gram12_rightRows.map Grid.ofRows
private theorem box14882_9_gram12_right_eq : splitChild? row14882Orientation.signs box14882_9_gram12_run0 0 0 2 3 (39571288874321) true = box14882_9_gram12_right := by decide +kernel

private def box14882_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram12_left.bind (run row14882Orientation.signs 14 0x86b7a586a286b285b6326532b897b972b37292738273b25363722130))).map Grid.toRows)
private def box14882_9_gram13_run0 : Option (Grid 12) := box14882_9_gram13_run0Rows.map Grid.ofRows
private theorem box14882_9_gram13_run0_eq : (box14882_9_gram12_left.bind (run row14882Orientation.signs 14 0x86b7a586a286b285b6326532b897b972b37292738273b25363722130)) = box14882_9_gram13_run0 := by decide +kernel

private theorem box14882_9_gram13_run : box14882_9_gram12_left.bind (run row14882Orientation.signs 14 0x86b7a586a286b285b6326532b897b972b37292738273b25363722130) = box14882_9_gram13_run0 :=
  box14882_9_gram13_run0_eq

private def box14882_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram13_run0 0 0 2 7 (80539250930688) false).map Grid.toRows)
private def box14882_9_gram13_left : Option (Grid 12) := box14882_9_gram13_leftRows.map Grid.ofRows
private theorem box14882_9_gram13_left_eq : splitChild? row14882Orientation.signs box14882_9_gram13_run0 0 0 2 7 (80539250930688) false = box14882_9_gram13_left := by decide +kernel

private def box14882_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram13_run0 0 0 2 7 (80539250930688) true).map Grid.toRows)
private def box14882_9_gram13_right : Option (Grid 12) := box14882_9_gram13_rightRows.map Grid.ofRows
private theorem box14882_9_gram13_right_eq : splitChild? row14882Orientation.signs box14882_9_gram13_run0 0 0 2 7 (80539250930688) true = box14882_9_gram13_right := by decide +kernel

private def box14882_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram13_left.bind (run row14882Orientation.signs 22 0x72a1a731a321a296a365a1b4ba92a592b97296726532b1329587a2965386b285968396739273827363727532))).map Grid.toRows)
private def box14882_9_gram14_run0 : Option (Grid 12) := box14882_9_gram14_run0Rows.map Grid.ofRows
private theorem box14882_9_gram14_run0_eq : (box14882_9_gram13_left.bind (run row14882Orientation.signs 22 0x72a1a731a321a296a365a1b4ba92a592b97296726532b1329587a2965386b285968396739273827363727532)) = box14882_9_gram14_run0 := by decide +kernel

private theorem box14882_9_gram14_run : box14882_9_gram13_left.bind (run row14882Orientation.signs 22 0x72a1a731a321a296a365a1b4ba92a592b97296726532b1329587a2965386b285968396739273827363727532) = box14882_9_gram14_run0 :=
  box14882_9_gram14_run0_eq

def box14882_9_gram14 : Tree 12 := .close 22 0x72a1a731a321a296a365a1b4ba92a592b97296726532b1329587a2965386b285968396739273827363727532
private theorem box14882_9_gram14_checked : box14882_9_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_9_gram14_run (by decide +kernel)

private def box14882_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram13_right.bind (run row14882Orientation.signs 22 0xa172a762a281a86186b7a296a1b4ba92a892b9729672b632b1326132a296b2859683b87392738273b3726372))).map Grid.toRows)
private def box14882_9_gram15_run0 : Option (Grid 12) := box14882_9_gram15_run0Rows.map Grid.ofRows
private theorem box14882_9_gram15_run0_eq : (box14882_9_gram13_right.bind (run row14882Orientation.signs 22 0xa172a762a281a86186b7a296a1b4ba92a892b9729672b632b1326132a296b2859683b87392738273b3726372)) = box14882_9_gram15_run0 := by decide +kernel

private theorem box14882_9_gram15_run : box14882_9_gram13_right.bind (run row14882Orientation.signs 22 0xa172a762a281a86186b7a296a1b4ba92a892b9729672b632b1326132a296b2859683b87392738273b3726372) = box14882_9_gram15_run0 :=
  box14882_9_gram15_run0_eq

def box14882_9_gram15 : Tree 12 := .close 22 0xa172a762a281a86186b7a296a1b4ba92a892b9729672b632b1326132a296b2859683b87392738273b3726372
private theorem box14882_9_gram15_checked : box14882_9_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram15_run (by decide +kernel)

def box14882_9_gram13 : Tree 12 := .split 14 0x86b7a586a286b285b6326532b897b972b37292738273b25363722130 2 7 (80539250930688) box14882_9_gram14 box14882_9_gram15
private theorem box14882_9_gram13_checked : box14882_9_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram13_run box14882_9_gram13_left_eq box14882_9_gram13_right_eq box14882_9_gram14_checked box14882_9_gram15_checked

private def box14882_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram12_right.bind (run row14882Orientation.signs 32 0xb1a4a193a362b132a391a281ba90a890a180a086b285a1b4ba90a890b897b097a0868193a892b972a062b132b03260329130a286b2859273827390738073637270322130))).map Grid.toRows)
private def box14882_9_gram16_run0 : Option (Grid 12) := box14882_9_gram16_run0Rows.map Grid.ofRows
private theorem box14882_9_gram16_run0_eq : (box14882_9_gram12_right.bind (run row14882Orientation.signs 32 0xb1a4a193a362b132a391a281ba90a890a180a086b285a1b4ba90a890b897b097a0868193a892b972a062b132b03260329130a286b2859273827390738073637270322130)) = box14882_9_gram16_run0 := by decide +kernel

private def box14882_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram16_run0.bind (run row14882Orientation.signs 2 0xb1a4a193))).map Grid.toRows)
private def box14882_9_gram16_run32 : Option (Grid 12) := box14882_9_gram16_run32Rows.map Grid.ofRows
private theorem box14882_9_gram16_run32_eq : (box14882_9_gram16_run0.bind (run row14882Orientation.signs 2 0xb1a4a193)) = box14882_9_gram16_run32 := by decide +kernel

private theorem box14882_9_gram16_run : box14882_9_gram12_right.bind (run row14882Orientation.signs 34 0xb1a4a193a362b132a391a281ba90a890a180a086b285a1b4ba90a890b897b097a0868193a892b972a062b132b03260329130a286b2859273827390738073637270322130) = box14882_9_gram16_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0xb1a4a193a362b132a391a281ba90a890a180a086b285a1b4ba90a890b897b097a0868193a892b972a062b132b03260329130a286b2859273827390738073637270322130 box14882_9_gram16_run0_eq (box14882_9_gram16_run32_eq)

def box14882_9_gram16 : Tree 12 := .close 34 0xb1a4a193a362b132a391a281ba90a890a180a086b285a1b4ba90a890b897b097a0868193a892b972a062b132b03260329130a286b2859273827390738073637270322130
private theorem box14882_9_gram16_checked : box14882_9_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram16_run (by decide +kernel)

def box14882_9_gram12 : Tree 12 := .split 1 0x6072 2 3 (39571288874321) box14882_9_gram13 box14882_9_gram16
private theorem box14882_9_gram12_checked : box14882_9_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram12_run box14882_9_gram12_left_eq box14882_9_gram12_right_eq box14882_9_gram13_checked box14882_9_gram16_checked

private def box14882_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram11_right.bind (run row14882Orientation.signs 12 0x86b7b387b632b897b253b972b372b9879273b253b8726372))).map Grid.toRows)
private def box14882_9_gram17_run0 : Option (Grid 12) := box14882_9_gram17_run0Rows.map Grid.ofRows
private theorem box14882_9_gram17_run0_eq : (box14882_9_gram11_right.bind (run row14882Orientation.signs 12 0x86b7b387b632b897b253b972b372b9879273b253b8726372)) = box14882_9_gram17_run0 := by decide +kernel

private theorem box14882_9_gram17_run : box14882_9_gram11_right.bind (run row14882Orientation.signs 12 0x86b7b387b632b897b253b972b372b9879273b253b8726372) = box14882_9_gram17_run0 :=
  box14882_9_gram17_run0_eq

private def box14882_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram17_run0 0 0 2 3 (39571288874321) false).map Grid.toRows)
private def box14882_9_gram17_left : Option (Grid 12) := box14882_9_gram17_leftRows.map Grid.ofRows
private theorem box14882_9_gram17_left_eq : splitChild? row14882Orientation.signs box14882_9_gram17_run0 0 0 2 3 (39571288874321) false = box14882_9_gram17_left := by decide +kernel

private def box14882_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram17_run0 0 0 2 3 (39571288874321) true).map Grid.toRows)
private def box14882_9_gram17_right : Option (Grid 12) := box14882_9_gram17_rightRows.map Grid.ofRows
private theorem box14882_9_gram17_right_eq : splitChild? row14882Orientation.signs box14882_9_gram17_run0 0 0 2 3 (39571288874321) true = box14882_9_gram17_right := by decide +kernel

private def box14882_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram17_left.bind (run row14882Orientation.signs 21 0xa193a362a281a1b4ba92a896a296a28692b396b786b7b972b372b632b13292738273b253b37263722130))).map Grid.toRows)
private def box14882_9_gram18_run0 : Option (Grid 12) := box14882_9_gram18_run0Rows.map Grid.ofRows
private theorem box14882_9_gram18_run0_eq : (box14882_9_gram17_left.bind (run row14882Orientation.signs 21 0xa193a362a281a1b4ba92a896a296a28692b396b786b7b972b372b632b13292738273b253b37263722130)) = box14882_9_gram18_run0 := by decide +kernel

private theorem box14882_9_gram18_run : box14882_9_gram17_left.bind (run row14882Orientation.signs 21 0xa193a362a281a1b4ba92a896a296a28692b396b786b7b972b372b632b13292738273b253b37263722130) = box14882_9_gram18_run0 :=
  box14882_9_gram18_run0_eq

def box14882_9_gram18 : Tree 12 := .close 21 0xa193a362a281a1b4ba92a896a296a28692b396b786b7b972b372b632b13292738273b253b37263722130
private theorem box14882_9_gram18_checked : box14882_9_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_9_gram18_run (by decide +kernel)

private def box14882_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram17_right.bind (run row14882Orientation.signs 31 0xb1a4ba93a193a362a281a890a896a086a1b49683ba92b972a062b132603296b786b7a896a286b2859683927382739173907380736372b632713270322130))).map Grid.toRows)
private def box14882_9_gram19_run0 : Option (Grid 12) := box14882_9_gram19_run0Rows.map Grid.ofRows
private theorem box14882_9_gram19_run0_eq : (box14882_9_gram17_right.bind (run row14882Orientation.signs 31 0xb1a4ba93a193a362a281a890a896a086a1b49683ba92b972a062b132603296b786b7a896a286b2859683927382739173907380736372b632713270322130)) = box14882_9_gram19_run0 := by decide +kernel

private theorem box14882_9_gram19_run : box14882_9_gram17_right.bind (run row14882Orientation.signs 31 0xb1a4ba93a193a362a281a890a896a086a1b49683ba92b972a062b132603296b786b7a896a286b2859683927382739173907380736372b632713270322130) = box14882_9_gram19_run0 :=
  box14882_9_gram19_run0_eq

def box14882_9_gram19 : Tree 12 := .close 31 0xb1a4ba93a193a362a281a890a896a086a1b49683ba92b972a062b132603296b786b7a896a286b2859683927382739173907380736372b632713270322130
private theorem box14882_9_gram19_checked : box14882_9_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram19_run (by decide +kernel)

def box14882_9_gram17 : Tree 12 := .split 12 0x86b7b387b632b897b253b972b372b9879273b253b8726372 2 3 (39571288874321) box14882_9_gram18 box14882_9_gram19
private theorem box14882_9_gram17_checked : box14882_9_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_9_gram17_run box14882_9_gram17_left_eq box14882_9_gram17_right_eq box14882_9_gram18_checked box14882_9_gram19_checked

def box14882_9_gram11 : Tree 12 := .split 2 0xb8728273 2 7 (91983619744443) box14882_9_gram12 box14882_9_gram17
private theorem box14882_9_gram11_checked : box14882_9_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram11_run box14882_9_gram11_left_eq box14882_9_gram11_right_eq box14882_9_gram12_checked box14882_9_gram17_checked

private def box14882_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram10_right.bind (run row14882Orientation.signs 32 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892b03240b1ba90b097b187b2858193b972a062927191307130b897a286a0869273827390738073b972607270329271827172307130b987b8727032827172302130))).map Grid.toRows)
private def box14882_9_gram20_run0 : Option (Grid 12) := box14882_9_gram20_run0Rows.map Grid.ofRows
private theorem box14882_9_gram20_run0_eq : (box14882_9_gram10_right.bind (run row14882Orientation.signs 32 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892b03240b1ba90b097b187b2858193b972a062927191307130b897a286a0869273827390738073b972607270329271827172307130b987b8727032827172302130)) = box14882_9_gram20_run0 := by decide +kernel

private def box14882_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram20_run0.bind (run row14882Orientation.signs 12 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892))).map Grid.toRows)
private def box14882_9_gram20_run32 : Option (Grid 12) := box14882_9_gram20_run32Rows.map Grid.ofRows
private theorem box14882_9_gram20_run32_eq : (box14882_9_gram20_run0.bind (run row14882Orientation.signs 12 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892)) = box14882_9_gram20_run32 := by decide +kernel

private theorem box14882_9_gram20_run : box14882_9_gram10_right.bind (run row14882Orientation.signs 44 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892b03240b1ba90b097b187b2858193b972a062927191307130b897a286a0869273827390738073b972607270329271827172307130b987b8727032827172302130) = box14882_9_gram20_run32 :=
  run_from_eq row14882Orientation.signs 32 12 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892b03240b1ba90b097b187b2858193b972a062927191307130b897a286a0869273827390738073b972607270329271827172307130b987b8727032827172302130 box14882_9_gram20_run0_eq (box14882_9_gram20_run32_eq)

def box14882_9_gram20 : Tree 12 := .close 44 0x70a990a7a097a762a062a281a081a890a180a1b4a0b4a892b03240b1ba90b097b187b2858193b972a062927191307130b897a286a0869273827390738073b972607270329271827172307130b987b8727032827172302130
private theorem box14882_9_gram20_checked : box14882_9_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram20_run (by decide +kernel)

def box14882_9_gram10 : Tree 12 := .split 0 0x0 2 3 (55825170886728) box14882_9_gram11 box14882_9_gram20
private theorem box14882_9_gram10_checked : box14882_9_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_9_gram10_run box14882_9_gram10_left_eq box14882_9_gram10_right_eq box14882_9_gram11_checked box14882_9_gram20_checked

def box14882_9_gram2 : Tree 12 := .split 3 0x612092712130 2 7 (69094882116933) box14882_9_gram3 box14882_9_gram10
private theorem box14882_9_gram2_checked : box14882_9_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram2_run box14882_9_gram2_left_eq box14882_9_gram2_right_eq box14882_9_gram3_checked box14882_9_gram10_checked

private def box14882_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_9_gram21_run0 : Option (Grid 12) := box14882_9_gram21_run0Rows.map Grid.ofRows
private theorem box14882_9_gram21_run0_eq : (box14882_9_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_9_gram21_run0 := by decide +kernel

private theorem box14882_9_gram21_run : box14882_9_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_9_gram21_run0 :=
  box14882_9_gram21_run0_eq

def box14882_9_gram21 : Tree 12 := .close 1 0x7230
private theorem box14882_9_gram21_checked : box14882_9_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram21_run (by decide +kernel)

def box14882_9_gram1 : Tree 12 := .split 0 0x0 2 3 (88332934911542) box14882_9_gram2 box14882_9_gram21
private theorem box14882_9_gram1_checked : box14882_9_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram1_run box14882_9_gram1_left_eq box14882_9_gram1_right_eq box14882_9_gram2_checked box14882_9_gram21_checked

private def box14882_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram0_right.bind (run row14882Orientation.signs 15 0x72b332106152513221303210213092b732b7b987b1875187a276b8727562))).map Grid.toRows)
private def box14882_9_gram22_run0 : Option (Grid 12) := box14882_9_gram22_run0Rows.map Grid.ofRows
private theorem box14882_9_gram22_run0_eq : (box14882_9_gram0_right.bind (run row14882Orientation.signs 15 0x72b332106152513221303210213092b732b7b987b1875187a276b8727562)) = box14882_9_gram22_run0 := by decide +kernel

private theorem box14882_9_gram22_run : box14882_9_gram0_right.bind (run row14882Orientation.signs 15 0x72b332106152513221303210213092b732b7b987b1875187a276b8727562) = box14882_9_gram22_run0 :=
  box14882_9_gram22_run0_eq

private def box14882_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram22_run0 0 0 2 3 (83470224636988) false).map Grid.toRows)
private def box14882_9_gram22_left : Option (Grid 12) := box14882_9_gram22_leftRows.map Grid.ofRows
private theorem box14882_9_gram22_left_eq : splitChild? row14882Orientation.signs box14882_9_gram22_run0 0 0 2 3 (83470224636988) false = box14882_9_gram22_left := by decide +kernel

private def box14882_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram22_run0 0 0 2 3 (83470224636988) true).map Grid.toRows)
private def box14882_9_gram22_right : Option (Grid 12) := box14882_9_gram22_rightRows.map Grid.ofRows
private theorem box14882_9_gram22_right_eq : splitChild? row14882Orientation.signs box14882_9_gram22_run0 0 0 2 3 (83470224636988) true = box14882_9_gram22_right := by decide +kernel

private def box14882_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram22_left.bind (run row14882Orientation.signs 6 0xb897b972927372b392312130))).map Grid.toRows)
private def box14882_9_gram23_run0 : Option (Grid 12) := box14882_9_gram23_run0Rows.map Grid.ofRows
private theorem box14882_9_gram23_run0_eq : (box14882_9_gram22_left.bind (run row14882Orientation.signs 6 0xb897b972927372b392312130)) = box14882_9_gram23_run0 := by decide +kernel

private theorem box14882_9_gram23_run : box14882_9_gram22_left.bind (run row14882Orientation.signs 6 0xb897b972927372b392312130) = box14882_9_gram23_run0 :=
  box14882_9_gram23_run0_eq

private def box14882_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram23_run0 0 0 2 7 (134378321041918) false).map Grid.toRows)
private def box14882_9_gram23_left : Option (Grid 12) := box14882_9_gram23_leftRows.map Grid.ofRows
private theorem box14882_9_gram23_left_eq : splitChild? row14882Orientation.signs box14882_9_gram23_run0 0 0 2 7 (134378321041918) false = box14882_9_gram23_left := by decide +kernel

private def box14882_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_9_gram23_run0 0 0 2 7 (134378321041918) true).map Grid.toRows)
private def box14882_9_gram23_right : Option (Grid 12) := box14882_9_gram23_rightRows.map Grid.ofRows
private theorem box14882_9_gram23_right_eq : splitChild? row14882Orientation.signs box14882_9_gram23_run0 0 0 2 7 (134378321041918) true = box14882_9_gram23_right := by decide +kernel

private def box14882_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram23_left.bind (run row14882Orientation.signs 29 0xa761a72161a996b7a1b4ba92b972a172a762b632a28192b0b097a1b4ba92a892b972b132b032b297b097b38792738273b972637261727032b021))).map Grid.toRows)
private def box14882_9_gram24_run0 : Option (Grid 12) := box14882_9_gram24_run0Rows.map Grid.ofRows
private theorem box14882_9_gram24_run0_eq : (box14882_9_gram23_left.bind (run row14882Orientation.signs 29 0xa761a72161a996b7a1b4ba92b972a172a762b632a28192b0b097a1b4ba92a892b972b132b032b297b097b38792738273b972637261727032b021)) = box14882_9_gram24_run0 := by decide +kernel

private theorem box14882_9_gram24_run : box14882_9_gram23_left.bind (run row14882Orientation.signs 29 0xa761a72161a996b7a1b4ba92b972a172a762b632a28192b0b097a1b4ba92a892b972b132b032b297b097b38792738273b972637261727032b021) = box14882_9_gram24_run0 :=
  box14882_9_gram24_run0_eq

def box14882_9_gram24 : Tree 12 := .close 29 0xa761a72161a996b7a1b4ba92b972a172a762b632a28192b0b097a1b4ba92a892b972b132b032b297b097b38792738273b972637261727032b021
private theorem box14882_9_gram24_checked : box14882_9_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_9_gram24_run (by decide +kernel)

private def box14882_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram23_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_9_gram25_run0 : Option (Grid 12) := box14882_9_gram25_run0Rows.map Grid.ofRows
private theorem box14882_9_gram25_run0_eq : (box14882_9_gram23_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_9_gram25_run0 := by decide +kernel

private theorem box14882_9_gram25_run : box14882_9_gram23_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_9_gram25_run0 :=
  box14882_9_gram25_run0_eq

def box14882_9_gram25 : Tree 12 := .close 1 0x32b7
private theorem box14882_9_gram25_checked : box14882_9_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram25_run (by decide +kernel)

def box14882_9_gram23 : Tree 12 := .split 6 0xb897b972927372b392312130 2 7 (134378321041918) box14882_9_gram24 box14882_9_gram25
private theorem box14882_9_gram23_checked : box14882_9_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box14882_9_gram23_run box14882_9_gram23_left_eq box14882_9_gram23_right_eq box14882_9_gram24_checked box14882_9_gram25_checked

private def box14882_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_9_gram22_right.bind (run row14882Orientation.signs 11 0xb352b290b23092b7b297b097b9729271b02172302130))).map Grid.toRows)
private def box14882_9_gram26_run0 : Option (Grid 12) := box14882_9_gram26_run0Rows.map Grid.ofRows
private theorem box14882_9_gram26_run0_eq : (box14882_9_gram22_right.bind (run row14882Orientation.signs 11 0xb352b290b23092b7b297b097b9729271b02172302130)) = box14882_9_gram26_run0 := by decide +kernel

private theorem box14882_9_gram26_run : box14882_9_gram22_right.bind (run row14882Orientation.signs 11 0xb352b290b23092b7b297b097b9729271b02172302130) = box14882_9_gram26_run0 :=
  box14882_9_gram26_run0_eq

def box14882_9_gram26 : Tree 12 := .close 11 0xb352b290b23092b7b297b097b9729271b02172302130
private theorem box14882_9_gram26_checked : box14882_9_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_9_gram26_run (by decide +kernel)

def box14882_9_gram22 : Tree 12 := .split 15 0x72b332106152513221303210213092b732b7b987b1875187a276b8727562 2 3 (83470224636988) box14882_9_gram23 box14882_9_gram26
private theorem box14882_9_gram22_checked : box14882_9_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_9_gram22_run box14882_9_gram22_left_eq box14882_9_gram22_right_eq box14882_9_gram23_checked box14882_9_gram26_checked

def box14882_9_gram0 : Tree 12 := .split 4 0x928675b35183b973 2 7 (114872357371953) box14882_9_gram1 box14882_9_gram22
private theorem box14882_9_gram0_checked : box14882_9_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_9_start = true :=
  Tree.checkToFrom_split_eq box14882_9_gram0_run box14882_9_gram0_left_eq box14882_9_gram0_right_eq box14882_9_gram1_checked box14882_9_gram22_checked

def box14882_9 : CoherenceTree 12 := .box box14882_9_gram0

theorem box14882_9_checked : box14882_9.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14882_9_gram0)
    box14882_9_start_eq box14882_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
