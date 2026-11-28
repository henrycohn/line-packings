module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21111Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21111 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21111_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21111Pattern row21111Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21111_0_start : Option (Grid 12) := box21111_0_startRows.map Grid.ofRows
private theorem box21111_0_start_eq : (some (angleStart row21111Pattern row21111Cuts (203787883138514, 205265626766245))) = box21111_0_start := by decide +kernel

private def box21111_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_start.bind (run row21111Orientation.signs 13 0x215332102153213032102153739595a332606340213063103210))).map Grid.toRows)
private def box21111_0_gram0_run0 : Option (Grid 12) := box21111_0_gram0_run0Rows.map Grid.ofRows
private theorem box21111_0_gram0_run0_eq : (box21111_0_start.bind (run row21111Orientation.signs 13 0x215332102153213032102153739595a332606340213063103210)) = box21111_0_gram0_run0 := by decide +kernel

private theorem box21111_0_gram0_run : box21111_0_start.bind (run row21111Orientation.signs 13 0x215332102153213032102153739595a332606340213063103210) = box21111_0_gram0_run0 :=
  box21111_0_gram0_run0_eq

private def box21111_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_0_gram0_run0 0 0 1 2 (79040569525258) false).map Grid.toRows)
private def box21111_0_gram0_left : Option (Grid 12) := box21111_0_gram0_leftRows.map Grid.ofRows
private theorem box21111_0_gram0_left_eq : splitChild? row21111Orientation.signs box21111_0_gram0_run0 0 0 1 2 (79040569525258) false = box21111_0_gram0_left := by decide +kernel

private def box21111_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_0_gram0_run0 0 0 1 2 (79040569525258) true).map Grid.toRows)
private def box21111_0_gram0_right : Option (Grid 12) := box21111_0_gram0_rightRows.map Grid.ofRows
private theorem box21111_0_gram0_right_eq : splitChild? row21111Orientation.signs box21111_0_gram0_run0 0 0 1 2 (79040569525258) true = box21111_0_gram0_right := by decide +kernel

private def box21111_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_gram0_left.bind (run row21111Orientation.signs 29 0xb275759495a3746276b174a9a3b8a4b5b462b352a7327132b2514231ba21b321732153215410321021b571b2b15271525432b261b25150213210))).map Grid.toRows)
private def box21111_0_gram1_run0 : Option (Grid 12) := box21111_0_gram1_run0Rows.map Grid.ofRows
private theorem box21111_0_gram1_run0_eq : (box21111_0_gram0_left.bind (run row21111Orientation.signs 29 0xb275759495a3746276b174a9a3b8a4b5b462b352a7327132b2514231ba21b321732153215410321021b571b2b15271525432b261b25150213210)) = box21111_0_gram1_run0 := by decide +kernel

private theorem box21111_0_gram1_run : box21111_0_gram0_left.bind (run row21111Orientation.signs 29 0xb275759495a3746276b174a9a3b8a4b5b462b352a7327132b2514231ba21b321732153215410321021b571b2b15271525432b261b25150213210) = box21111_0_gram1_run0 :=
  box21111_0_gram1_run0_eq

def box21111_0_gram1 : Tree 12 := .close 29 0xb275759495a3746276b174a9a3b8a4b5b462b352a7327132b2514231ba21b321732153215410321021b571b2b15271525432b261b25150213210
private theorem box21111_0_gram1_checked : box21111_0_gram1.checkToFrom row21111Orientation.signs (fun _ => false) box21111_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box21111_0_gram1_run (by decide +kernel)

private def box21111_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_gram0_right.bind (run row21111Orientation.signs 13 0x71327032b2612130541032102130321050212130542042103210))).map Grid.toRows)
private def box21111_0_gram2_run0 : Option (Grid 12) := box21111_0_gram2_run0Rows.map Grid.ofRows
private theorem box21111_0_gram2_run0_eq : (box21111_0_gram0_right.bind (run row21111Orientation.signs 13 0x71327032b2612130541032102130321050212130542042103210)) = box21111_0_gram2_run0 := by decide +kernel

private theorem box21111_0_gram2_run : box21111_0_gram0_right.bind (run row21111Orientation.signs 13 0x71327032b2612130541032102130321050212130542042103210) = box21111_0_gram2_run0 :=
  box21111_0_gram2_run0_eq

private def box21111_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_0_gram2_run0 0 0 1 2 (91344622712305) false).map Grid.toRows)
private def box21111_0_gram2_left : Option (Grid 12) := box21111_0_gram2_leftRows.map Grid.ofRows
private theorem box21111_0_gram2_left_eq : splitChild? row21111Orientation.signs box21111_0_gram2_run0 0 0 1 2 (91344622712305) false = box21111_0_gram2_left := by decide +kernel

private def box21111_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21111Orientation.signs box21111_0_gram2_run0 0 0 1 2 (91344622712305) true).map Grid.toRows)
private def box21111_0_gram2_right : Option (Grid 12) := box21111_0_gram2_rightRows.map Grid.ofRows
private theorem box21111_0_gram2_right_eq : splitChild? row21111Orientation.signs box21111_0_gram2_run0 0 0 1 2 (91344622712305) true = box21111_0_gram2_right := by decide +kernel

private def box21111_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_gram2_left.bind (run row21111Orientation.signs 32 0x427674957694759495a396727462764276b1541074a9a3b84297b1a592a3a4537453a253b3a27462b352a732a132713276b1b261b25154314231ba21732153215021712042103210))).map Grid.toRows)
private def box21111_0_gram3_run0 : Option (Grid 12) := box21111_0_gram3_run0Rows.map Grid.ofRows
private theorem box21111_0_gram3_run0_eq : (box21111_0_gram2_left.bind (run row21111Orientation.signs 32 0x427674957694759495a396727462764276b1541074a9a3b84297b1a592a3a4537453a253b3a27462b352a732a132713276b1b261b25154314231ba21732153215021712042103210)) = box21111_0_gram3_run0 := by decide +kernel

private def box21111_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_gram3_run0.bind (run row21111Orientation.signs 4 0x4276749576947594))).map Grid.toRows)
private def box21111_0_gram3_run32 : Option (Grid 12) := box21111_0_gram3_run32Rows.map Grid.ofRows
private theorem box21111_0_gram3_run32_eq : (box21111_0_gram3_run0.bind (run row21111Orientation.signs 4 0x4276749576947594)) = box21111_0_gram3_run32 := by decide +kernel

private theorem box21111_0_gram3_run : box21111_0_gram2_left.bind (run row21111Orientation.signs 36 0x427674957694759495a396727462764276b1541074a9a3b84297b1a592a3a4537453a253b3a27462b352a732a132713276b1b261b25154314231ba21732153215021712042103210) = box21111_0_gram3_run32 :=
  run_from_eq row21111Orientation.signs 32 4 0x427674957694759495a396727462764276b1541074a9a3b84297b1a592a3a4537453a253b3a27462b352a732a132713276b1b261b25154314231ba21732153215021712042103210 box21111_0_gram3_run0_eq (box21111_0_gram3_run32_eq)

def box21111_0_gram3 : Tree 12 := .close 36 0x427674957694759495a396727462764276b1541074a9a3b84297b1a592a3a4537453a253b3a27462b352a732a132713276b1b261b25154314231ba21732153215021712042103210
private theorem box21111_0_gram3_checked : box21111_0_gram3.checkToFrom row21111Orientation.signs (fun _ => false) box21111_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box21111_0_gram3_run (by decide +kernel)

private def box21111_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21111_0_gram2_right.bind (run row21111Orientation.signs 24 0x976496727462764276b174a94297b1a592a3a453a2537462a7325432a132713276b14231ba2173215321213071203210))).map Grid.toRows)
private def box21111_0_gram4_run0 : Option (Grid 12) := box21111_0_gram4_run0Rows.map Grid.ofRows
private theorem box21111_0_gram4_run0_eq : (box21111_0_gram2_right.bind (run row21111Orientation.signs 24 0x976496727462764276b174a94297b1a592a3a453a2537462a7325432a132713276b14231ba2173215321213071203210)) = box21111_0_gram4_run0 := by decide +kernel

private theorem box21111_0_gram4_run : box21111_0_gram2_right.bind (run row21111Orientation.signs 24 0x976496727462764276b174a94297b1a592a3a453a2537462a7325432a132713276b14231ba2173215321213071203210) = box21111_0_gram4_run0 :=
  box21111_0_gram4_run0_eq

def box21111_0_gram4 : Tree 12 := .close 24 0x976496727462764276b174a94297b1a592a3a453a2537462a7325432a132713276b14231ba2173215321213071203210
private theorem box21111_0_gram4_checked : box21111_0_gram4.checkToFrom row21111Orientation.signs (fun _ => false) box21111_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box21111_0_gram4_run (by decide +kernel)

def box21111_0_gram2 : Tree 12 := .split 13 0x71327032b2612130541032102130321050212130542042103210 1 2 (91344622712305) box21111_0_gram3 box21111_0_gram4
private theorem box21111_0_gram2_checked : box21111_0_gram2.checkToFrom row21111Orientation.signs (fun _ => false) box21111_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21111_0_gram2_run box21111_0_gram2_left_eq box21111_0_gram2_right_eq box21111_0_gram3_checked box21111_0_gram4_checked

def box21111_0_gram0 : Tree 12 := .split 13 0x215332102153213032102153739595a332606340213063103210 1 2 (79040569525258) box21111_0_gram1 box21111_0_gram2
private theorem box21111_0_gram0_checked : box21111_0_gram0.checkToFrom row21111Orientation.signs (fun _ => false) box21111_0_start = true :=
  Tree.checkToFrom_split_eq box21111_0_gram0_run box21111_0_gram0_left_eq box21111_0_gram0_right_eq box21111_0_gram1_checked box21111_0_gram2_checked

def box21111_0 : CoherenceTree 12 := .box box21111_0_gram0

theorem box21111_0_checked : box21111_0.withAngles row21111Pattern row21111Orientation.signs row21111Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21111Pattern) (s := row21111Orientation.signs) (cuts := row21111Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21111_0_gram0)
    box21111_0_start_eq box21111_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
