module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box19916_3_start : Option (Grid 12) := box19916_3_startRows.map Grid.ofRows
private theorem box19916_3_start_eq : (some (angleStart row19916Pattern row19916Cuts (204896190859312, 205265626766245))) = box19916_3_start := by decide +kernel

private def box19916_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_start.bind (run row19916Orientation.signs 23 0x213032109586215321303210856321532130321021536152653221303210215321303210b1752153326021303210))).map Grid.toRows)
private def box19916_3_gram0_run0 : Option (Grid 12) := box19916_3_gram0_run0Rows.map Grid.ofRows
private theorem box19916_3_gram0_run0_eq : (box19916_3_start.bind (run row19916Orientation.signs 23 0x213032109586215321303210856321532130321021536152653221303210215321303210b1752153326021303210)) = box19916_3_gram0_run0 := by decide +kernel

private theorem box19916_3_gram0_run : box19916_3_start.bind (run row19916Orientation.signs 23 0x213032109586215321303210856321532130321021536152653221303210215321303210b1752153326021303210) = box19916_3_gram0_run0 :=
  box19916_3_gram0_run0_eq

private def box19916_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram0_run0 0 0 1 9 (113769406671653) false).map Grid.toRows)
private def box19916_3_gram0_left : Option (Grid 12) := box19916_3_gram0_leftRows.map Grid.ofRows
private theorem box19916_3_gram0_left_eq : splitChild? row19916Orientation.signs box19916_3_gram0_run0 0 0 1 9 (113769406671653) false = box19916_3_gram0_left := by decide +kernel

private def box19916_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram0_run0 0 0 1 9 (113769406671653) true).map Grid.toRows)
private def box19916_3_gram0_right : Option (Grid 12) := box19916_3_gram0_rightRows.map Grid.ofRows
private theorem box19916_3_gram0_right_eq : splitChild? row19916Orientation.signs box19916_3_gram0_run0 0 0 1 9 (113769406671653) true = box19916_3_gram0_right := by decide +kernel

private def box19916_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321))).map Grid.toRows)
private def box19916_3_gram1_run0 : Option (Grid 12) := box19916_3_gram1_run0Rows.map Grid.ofRows
private theorem box19916_3_gram1_run0_eq : (box19916_3_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321)) = box19916_3_gram1_run0 := by decide +kernel

private theorem box19916_3_gram1_run : box19916_3_gram0_left.bind (run row19916Orientation.signs 4 0xb1929132b2919321) = box19916_3_gram1_run0 :=
  box19916_3_gram1_run0_eq

def box19916_3_gram1 : Tree 12 := .close 4 0xb1929132b2919321
private theorem box19916_3_gram1_checked : box19916_3_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_3_gram1_run (by decide +kernel)

private def box19916_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram0_right.bind (run row19916Orientation.signs 18 0xb26581636532613221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_3_gram2_run0 : Option (Grid 12) := box19916_3_gram2_run0Rows.map Grid.ofRows
private theorem box19916_3_gram2_run0_eq : (box19916_3_gram0_right.bind (run row19916Orientation.signs 18 0xb26581636532613221303210215321303210215321303210215321303210215321303210)) = box19916_3_gram2_run0 := by decide +kernel

private theorem box19916_3_gram2_run : box19916_3_gram0_right.bind (run row19916Orientation.signs 18 0xb26581636532613221303210215321303210215321303210215321303210215321303210) = box19916_3_gram2_run0 :=
  box19916_3_gram2_run0_eq

private def box19916_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram2_run0 0 0 1 8 (126633800177249) false).map Grid.toRows)
private def box19916_3_gram2_left : Option (Grid 12) := box19916_3_gram2_leftRows.map Grid.ofRows
private theorem box19916_3_gram2_left_eq : splitChild? row19916Orientation.signs box19916_3_gram2_run0 0 0 1 8 (126633800177249) false = box19916_3_gram2_left := by decide +kernel

private def box19916_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram2_run0 0 0 1 8 (126633800177249) true).map Grid.toRows)
private def box19916_3_gram2_right : Option (Grid 12) := box19916_3_gram2_rightRows.map Grid.ofRows
private theorem box19916_3_gram2_right_eq : splitChild? row19916Orientation.signs box19916_3_gram2_run0 0 0 1 8 (126633800177249) true = box19916_3_gram2_right := by decide +kernel

private def box19916_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram2_left.bind (run row19916Orientation.signs 32 0x906290326032329192319031603193216321213032106198918693658163216395326532613295412130321061985463816321636453653261324391934121303210649861989186816321636132213032106198816321636132849121303210619891868163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321021636198))).map Grid.toRows)
private def box19916_3_gram3_run0 : Option (Grid 12) := box19916_3_gram3_run0Rows.map Grid.ofRows
private theorem box19916_3_gram3_run0_eq : (box19916_3_gram2_left.bind (run row19916Orientation.signs 32 0x906290326032329192319031603193216321213032106198918693658163216395326532613295412130321061985463816321636453653261324391934121303210649861989186816321636132213032106198816321636132849121303210619891868163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321021636198)) = box19916_3_gram3_run0 := by decide +kernel

private def box19916_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram3_run0.bind (run row19916Orientation.signs 32 0x9062903260323291923190316031932163212130321061989186936581632163953265326132954121303210619854638163216364536532613243919341213032106498619891868163216361322130321061988163216361328491213032106198))).map Grid.toRows)
private def box19916_3_gram3_run32 : Option (Grid 12) := box19916_3_gram3_run32Rows.map Grid.ofRows
private theorem box19916_3_gram3_run32_eq : (box19916_3_gram3_run0.bind (run row19916Orientation.signs 32 0x9062903260323291923190316031932163212130321061989186936581632163953265326132954121303210619854638163216364536532613243919341213032106498619891868163216361322130321061988163216361328491213032106198)) = box19916_3_gram3_run32 := by decide +kernel

private def box19916_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram3_run32.bind (run row19916Orientation.signs 17 0x90629032603232919231903160319321632121303210619891869365816321639532))).map Grid.toRows)
private def box19916_3_gram3_run64 : Option (Grid 12) := box19916_3_gram3_run64Rows.map Grid.ofRows
private theorem box19916_3_gram3_run64_eq : (box19916_3_gram3_run32.bind (run row19916Orientation.signs 17 0x90629032603232919231903160319321632121303210619891869365816321639532)) = box19916_3_gram3_run64 := by decide +kernel

private theorem box19916_3_gram3_run : box19916_3_gram2_left.bind (run row19916Orientation.signs 81 0x906290326032329192319031603193216321213032106198918693658163216395326532613295412130321061985463816321636453653261324391934121303210649861989186816321636132213032106198816321636132849121303210619891868163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321021636198) = box19916_3_gram3_run64 :=
  run_from_eq row19916Orientation.signs 32 49 0x906290326032329192319031603193216321213032106198918693658163216395326532613295412130321061985463816321636453653261324391934121303210649861989186816321636132213032106198816321636132849121303210619891868163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321021636198 box19916_3_gram3_run0_eq (run_from_eq row19916Orientation.signs 32 17 0x9062903260323291923190316031932163212130321061989186936581632163953265326132954121303210619854638163216364536532613243919341213032106498619891868163216361322130321061988163216361328491213032106198 box19916_3_gram3_run32_eq (box19916_3_gram3_run64_eq))

def box19916_3_gram3 : Tree 12 := .close 81 0x906290326032329192319031603193216321213032106198918693658163216395326532613295412130321061985463816321636453653261324391934121303210649861989186816321636132213032106198816321636132849121303210619891868163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321061988163216361322130321021636198
private theorem box19916_3_gram3_checked : box19916_3_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box19916_3_gram3_run (by decide +kernel)

private theorem box19916_3_gram4_run : box19916_3_gram2_right.bind (run row19916Orientation.signs 0 0x0) = box19916_3_gram2_right :=
  run_from_zero row19916Orientation.signs 0 box19916_3_gram2_right

private def box19916_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram2_right 0 0 1 9 (159517516718949) false).map Grid.toRows)
private def box19916_3_gram4_left : Option (Grid 12) := box19916_3_gram4_leftRows.map Grid.ofRows
private theorem box19916_3_gram4_left_eq : splitChild? row19916Orientation.signs box19916_3_gram2_right 0 0 1 9 (159517516718949) false = box19916_3_gram4_left := by decide +kernel

private def box19916_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_3_gram2_right 0 0 1 9 (159517516718949) true).map Grid.toRows)
private def box19916_3_gram4_right : Option (Grid 12) := box19916_3_gram4_rightRows.map Grid.ofRows
private theorem box19916_3_gram4_right_eq : splitChild? row19916Orientation.signs box19916_3_gram2_right 0 0 1 9 (159517516718949) true = box19916_3_gram4_right := by decide +kernel

private def box19916_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram4_left.bind (run row19916Orientation.signs 8 0xb198819661946453b1924391b2919381))).map Grid.toRows)
private def box19916_3_gram5_run0 : Option (Grid 12) := box19916_3_gram5_run0Rows.map Grid.ofRows
private theorem box19916_3_gram5_run0_eq : (box19916_3_gram4_left.bind (run row19916Orientation.signs 8 0xb198819661946453b1924391b2919381)) = box19916_3_gram5_run0 := by decide +kernel

private theorem box19916_3_gram5_run : box19916_3_gram4_left.bind (run row19916Orientation.signs 8 0xb198819661946453b1924391b2919381) = box19916_3_gram5_run0 :=
  box19916_3_gram5_run0_eq

def box19916_3_gram5 : Tree 12 := .close 8 0xb198819661946453b1924391b2919381
private theorem box19916_3_gram5_checked : box19916_3_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box19916_3_gram5_run (by decide +kernel)

private def box19916_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_3_gram4_right.bind (run row19916Orientation.signs 15 0x983193219183815393529541859654639541649884965463645343919341))).map Grid.toRows)
private def box19916_3_gram6_run0 : Option (Grid 12) := box19916_3_gram6_run0Rows.map Grid.ofRows
private theorem box19916_3_gram6_run0_eq : (box19916_3_gram4_right.bind (run row19916Orientation.signs 15 0x983193219183815393529541859654639541649884965463645343919341)) = box19916_3_gram6_run0 := by decide +kernel

private theorem box19916_3_gram6_run : box19916_3_gram4_right.bind (run row19916Orientation.signs 15 0x983193219183815393529541859654639541649884965463645343919341) = box19916_3_gram6_run0 :=
  box19916_3_gram6_run0_eq

def box19916_3_gram6 : Tree 12 := .close 15 0x983193219183815393529541859654639541649884965463645343919341
private theorem box19916_3_gram6_checked : box19916_3_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box19916_3_gram6_run (by decide +kernel)

def box19916_3_gram4 : Tree 12 := .split 0 0x0 1 9 (159517516718949) box19916_3_gram5 box19916_3_gram6
private theorem box19916_3_gram4_checked : box19916_3_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_3_gram4_run box19916_3_gram4_left_eq box19916_3_gram4_right_eq box19916_3_gram5_checked box19916_3_gram6_checked

def box19916_3_gram2 : Tree 12 := .split 18 0xb26581636532613221303210215321303210215321303210215321303210215321303210 1 8 (126633800177249) box19916_3_gram3 box19916_3_gram4
private theorem box19916_3_gram2_checked : box19916_3_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_3_gram2_run box19916_3_gram2_left_eq box19916_3_gram2_right_eq box19916_3_gram3_checked box19916_3_gram4_checked

def box19916_3_gram0 : Tree 12 := .split 23 0x213032109586215321303210856321532130321021536152653221303210215321303210b1752153326021303210 1 9 (113769406671653) box19916_3_gram1 box19916_3_gram2
private theorem box19916_3_gram0_checked : box19916_3_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_3_start = true :=
  Tree.checkToFrom_split_eq box19916_3_gram0_run box19916_3_gram0_left_eq box19916_3_gram0_right_eq box19916_3_gram1_checked box19916_3_gram2_checked

def box19916_3 : CoherenceTree 12 := .box box19916_3_gram0

theorem box19916_3_checked : box19916_3.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box19916_3_gram0)
    box19916_3_start_eq box19916_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
