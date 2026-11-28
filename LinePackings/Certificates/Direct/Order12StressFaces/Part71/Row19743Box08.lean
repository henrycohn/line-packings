module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19743Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19743 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19743_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19743Pattern row19743Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box19743_8_start : Option (Grid 12) := box19743_8_startRows.map Grid.ofRows
private theorem box19743_8_start_eq : (some (angleStart row19743Pattern row19743Cuts (206743370393976, 207112806300908))) = box19743_8_start := by decide +kernel

private def box19743_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_start.bind (run row19743Orientation.signs 32 0x615221303210b49864a5a265b4939843904365a27051502121303210b3984398b38491849084b49321539843213032104398a38642a56375a265b3849083215398434381))).map Grid.toRows)
private def box19743_8_gram0_run0 : Option (Grid 12) := box19743_8_gram0_run0Rows.map Grid.ofRows
private theorem box19743_8_gram0_run0_eq : (box19743_8_start.bind (run row19743Orientation.signs 32 0x615221303210b49864a5a265b4939843904365a27051502121303210b3984398b38491849084b49321539843213032104398a38642a56375a265b3849083215398434381)) = box19743_8_gram0_run0 := by decide +kernel

private def box19743_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram0_run0.bind (run row19743Orientation.signs 2 0x61522130))).map Grid.toRows)
private def box19743_8_gram0_run32 : Option (Grid 12) := box19743_8_gram0_run32Rows.map Grid.ofRows
private theorem box19743_8_gram0_run32_eq : (box19743_8_gram0_run0.bind (run row19743Orientation.signs 2 0x61522130)) = box19743_8_gram0_run32 := by decide +kernel

private theorem box19743_8_gram0_run : box19743_8_start.bind (run row19743Orientation.signs 34 0x615221303210b49864a5a265b4939843904365a27051502121303210b3984398b38491849084b49321539843213032104398a38642a56375a265b3849083215398434381) = box19743_8_gram0_run32 :=
  run_from_eq row19743Orientation.signs 32 2 0x615221303210b49864a5a265b4939843904365a27051502121303210b3984398b38491849084b49321539843213032104398a38642a56375a265b3849083215398434381 box19743_8_gram0_run0_eq (box19743_8_gram0_run32_eq)

private def box19743_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram0_run32 0 0 1 10 (112995394090635) false).map Grid.toRows)
private def box19743_8_gram0_left : Option (Grid 12) := box19743_8_gram0_leftRows.map Grid.ofRows
private theorem box19743_8_gram0_left_eq : splitChild? row19743Orientation.signs box19743_8_gram0_run32 0 0 1 10 (112995394090635) false = box19743_8_gram0_left := by decide +kernel

private def box19743_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram0_run32 0 0 1 10 (112995394090635) true).map Grid.toRows)
private def box19743_8_gram0_right : Option (Grid 12) := box19743_8_gram0_rightRows.map Grid.ofRows
private theorem box19743_8_gram0_right_eq : splitChild? row19743Orientation.signs box19743_8_gram0_run32 0 0 1 10 (112995394090635) true = box19743_8_gram0_right := by decide +kernel

private def box19743_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram0_left.bind (run row19743Orientation.signs 22 0x63206120b24360526032502121303210215392103210425321303210215321303210215321303210215354a1))).map Grid.toRows)
private def box19743_8_gram1_run0 : Option (Grid 12) := box19743_8_gram1_run0Rows.map Grid.ofRows
private theorem box19743_8_gram1_run0_eq : (box19743_8_gram0_left.bind (run row19743Orientation.signs 22 0x63206120b24360526032502121303210215392103210425321303210215321303210215321303210215354a1)) = box19743_8_gram1_run0 := by decide +kernel

private theorem box19743_8_gram1_run : box19743_8_gram0_left.bind (run row19743Orientation.signs 22 0x63206120b24360526032502121303210215392103210425321303210215321303210215321303210215354a1) = box19743_8_gram1_run0 :=
  box19743_8_gram1_run0_eq

private def box19743_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram1_run0 0 0 3 10 (-121559625510743) false).map Grid.toRows)
private def box19743_8_gram1_left : Option (Grid 12) := box19743_8_gram1_leftRows.map Grid.ofRows
private theorem box19743_8_gram1_left_eq : splitChild? row19743Orientation.signs box19743_8_gram1_run0 0 0 3 10 (-121559625510743) false = box19743_8_gram1_left := by decide +kernel

private def box19743_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram1_run0 0 0 3 10 (-121559625510743) true).map Grid.toRows)
private def box19743_8_gram1_right : Option (Grid 12) := box19743_8_gram1_rightRows.map Grid.ofRows
private theorem box19743_8_gram1_right_eq : splitChild? row19743Orientation.signs box19743_8_gram1_run0 0 0 3 10 (-121559625510743) true = box19743_8_gram1_right := by decide +kernel

private def box19743_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram1_left.bind (run row19743Orientation.signs 5 0x64b9965395a454a3a943))).map Grid.toRows)
private def box19743_8_gram2_run0 : Option (Grid 12) := box19743_8_gram2_run0Rows.map Grid.ofRows
private theorem box19743_8_gram2_run0_eq : (box19743_8_gram1_left.bind (run row19743Orientation.signs 5 0x64b9965395a454a3a943)) = box19743_8_gram2_run0 := by decide +kernel

private theorem box19743_8_gram2_run : box19743_8_gram1_left.bind (run row19743Orientation.signs 5 0x64b9965395a454a3a943) = box19743_8_gram2_run0 :=
  box19743_8_gram2_run0_eq

private def box19743_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram2_run0 0 0 1 10 (67613214244363) false).map Grid.toRows)
private def box19743_8_gram2_left : Option (Grid 12) := box19743_8_gram2_leftRows.map Grid.ofRows
private theorem box19743_8_gram2_left_eq : splitChild? row19743Orientation.signs box19743_8_gram2_run0 0 0 1 10 (67613214244363) false = box19743_8_gram2_left := by decide +kernel

private def box19743_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram2_run0 0 0 1 10 (67613214244363) true).map Grid.toRows)
private def box19743_8_gram2_right : Option (Grid 12) := box19743_8_gram2_rightRows.map Grid.ofRows
private theorem box19743_8_gram2_right_eq : splitChild? row19743Orientation.signs box19743_8_gram2_run0 0 0 1 10 (67613214244363) true = box19743_8_gram2_right := by decide +kernel

private def box19743_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram2_left.bind (run row19743Orientation.signs 15 0x60526032502121303210659721a5a26595a4965365a2634254a142a1a251))).map Grid.toRows)
private def box19743_8_gram3_run0 : Option (Grid 12) := box19743_8_gram3_run0Rows.map Grid.ofRows
private theorem box19743_8_gram3_run0_eq : (box19743_8_gram2_left.bind (run row19743Orientation.signs 15 0x60526032502121303210659721a5a26595a4965365a2634254a142a1a251)) = box19743_8_gram3_run0 := by decide +kernel

private theorem box19743_8_gram3_run : box19743_8_gram2_left.bind (run row19743Orientation.signs 15 0x60526032502121303210659721a5a26595a4965365a2634254a142a1a251) = box19743_8_gram3_run0 :=
  box19743_8_gram3_run0_eq

def box19743_8_gram3 : Tree 12 := .close 15 0x60526032502121303210659721a5a26595a4965365a2634254a142a1a251
private theorem box19743_8_gram3_checked : box19743_8_gram3.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box19743_8_gram3_run (by decide +kernel)

private def box19743_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram2_right.bind (run row19743Orientation.signs 9 0x91848193864064b996a193a761a791a4a371))).map Grid.toRows)
private def box19743_8_gram4_run0 : Option (Grid 12) := box19743_8_gram4_run0Rows.map Grid.ofRows
private theorem box19743_8_gram4_run0_eq : (box19743_8_gram2_right.bind (run row19743Orientation.signs 9 0x91848193864064b996a193a761a791a4a371)) = box19743_8_gram4_run0 := by decide +kernel

private theorem box19743_8_gram4_run : box19743_8_gram2_right.bind (run row19743Orientation.signs 9 0x91848193864064b996a193a761a791a4a371) = box19743_8_gram4_run0 :=
  box19743_8_gram4_run0_eq

private def box19743_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram4_run0 0 0 3 10 (-156395471332790) false).map Grid.toRows)
private def box19743_8_gram4_left : Option (Grid 12) := box19743_8_gram4_leftRows.map Grid.ofRows
private theorem box19743_8_gram4_left_eq : splitChild? row19743Orientation.signs box19743_8_gram4_run0 0 0 3 10 (-156395471332790) false = box19743_8_gram4_left := by decide +kernel

private def box19743_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19743Orientation.signs box19743_8_gram4_run0 0 0 3 10 (-156395471332790) true).map Grid.toRows)
private def box19743_8_gram4_right : Option (Grid 12) := box19743_8_gram4_rightRows.map Grid.ofRows
private theorem box19743_8_gram4_right_eq : splitChild? row19743Orientation.signs box19743_8_gram4_run0 0 0 3 10 (-156395471332790) true = box19743_8_gram4_right := by decide +kernel

private def box19743_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram4_left.bind (run row19743Orientation.signs 1 0xa031))).map Grid.toRows)
private def box19743_8_gram5_run0 : Option (Grid 12) := box19743_8_gram5_run0Rows.map Grid.ofRows
private theorem box19743_8_gram5_run0_eq : (box19743_8_gram4_left.bind (run row19743Orientation.signs 1 0xa031)) = box19743_8_gram5_run0 := by decide +kernel

private theorem box19743_8_gram5_run : box19743_8_gram4_left.bind (run row19743Orientation.signs 1 0xa031) = box19743_8_gram5_run0 :=
  box19743_8_gram5_run0_eq

def box19743_8_gram5 : Tree 12 := .close 1 0xa031
private theorem box19743_8_gram5_checked : box19743_8_gram5.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box19743_8_gram5_run (by decide +kernel)

private def box19743_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram4_right.bind (run row19743Orientation.signs 23 0x6210619721a6a26565a491a461a460a4a1646152653296a1a96164a06430612063a886a763a760a487a3a073a043))).map Grid.toRows)
private def box19743_8_gram6_run0 : Option (Grid 12) := box19743_8_gram6_run0Rows.map Grid.ofRows
private theorem box19743_8_gram6_run0_eq : (box19743_8_gram4_right.bind (run row19743Orientation.signs 23 0x6210619721a6a26565a491a461a460a4a1646152653296a1a96164a06430612063a886a763a760a487a3a073a043)) = box19743_8_gram6_run0 := by decide +kernel

private theorem box19743_8_gram6_run : box19743_8_gram4_right.bind (run row19743Orientation.signs 23 0x6210619721a6a26565a491a461a460a4a1646152653296a1a96164a06430612063a886a763a760a487a3a073a043) = box19743_8_gram6_run0 :=
  box19743_8_gram6_run0_eq

def box19743_8_gram6 : Tree 12 := .close 23 0x6210619721a6a26565a491a461a460a4a1646152653296a1a96164a06430612063a886a763a760a487a3a073a043
private theorem box19743_8_gram6_checked : box19743_8_gram6.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box19743_8_gram6_run (by decide +kernel)

def box19743_8_gram4 : Tree 12 := .split 9 0x91848193864064b996a193a761a791a4a371 3 10 (-156395471332790) box19743_8_gram5 box19743_8_gram6
private theorem box19743_8_gram4_checked : box19743_8_gram4.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box19743_8_gram4_run box19743_8_gram4_left_eq box19743_8_gram4_right_eq box19743_8_gram5_checked box19743_8_gram6_checked

def box19743_8_gram2 : Tree 12 := .split 5 0x64b9965395a454a3a943 1 10 (67613214244363) box19743_8_gram3 box19743_8_gram4
private theorem box19743_8_gram2_checked : box19743_8_gram2.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box19743_8_gram2_run box19743_8_gram2_left_eq box19743_8_gram2_right_eq box19743_8_gram3_checked box19743_8_gram4_checked

private def box19743_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram1_right.bind (run row19743Orientation.signs 24 0x327663a56395a36595a3657395639653725395435362a9326532634064b963a863a7968792b695a487a396a3a983a973))).map Grid.toRows)
private def box19743_8_gram7_run0 : Option (Grid 12) := box19743_8_gram7_run0Rows.map Grid.ofRows
private theorem box19743_8_gram7_run0_eq : (box19743_8_gram1_right.bind (run row19743Orientation.signs 24 0x327663a56395a36595a3657395639653725395435362a9326532634064b963a863a7968792b695a487a396a3a983a973)) = box19743_8_gram7_run0 := by decide +kernel

private theorem box19743_8_gram7_run : box19743_8_gram1_right.bind (run row19743Orientation.signs 24 0x327663a56395a36595a3657395639653725395435362a9326532634064b963a863a7968792b695a487a396a3a983a973) = box19743_8_gram7_run0 :=
  box19743_8_gram7_run0_eq

def box19743_8_gram7 : Tree 12 := .close 24 0x327663a56395a36595a3657395639653725395435362a9326532634064b963a863a7968792b695a487a396a3a983a973
private theorem box19743_8_gram7_checked : box19743_8_gram7.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box19743_8_gram7_run (by decide +kernel)

def box19743_8_gram1 : Tree 12 := .split 22 0x63206120b24360526032502121303210215392103210425321303210215321303210215321303210215354a1 3 10 (-121559625510743) box19743_8_gram2 box19743_8_gram7
private theorem box19743_8_gram1_checked : box19743_8_gram1.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box19743_8_gram1_run box19743_8_gram1_left_eq box19743_8_gram1_right_eq box19743_8_gram2_checked box19743_8_gram7_checked

private def box19743_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19743_8_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971))).map Grid.toRows)
private def box19743_8_gram8_run0 : Option (Grid 12) := box19743_8_gram8_run0Rows.map Grid.ofRows
private theorem box19743_8_gram8_run0_eq : (box19743_8_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971)) = box19743_8_gram8_run0 := by decide +kernel

private theorem box19743_8_gram8_run : box19743_8_gram0_right.bind (run row19743Orientation.signs 7 0x61a76197968791a4a19487a1a971) = box19743_8_gram8_run0 :=
  box19743_8_gram8_run0_eq

def box19743_8_gram8 : Tree 12 := .close 7 0x61a76197968791a4a19487a1a971
private theorem box19743_8_gram8_checked : box19743_8_gram8.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box19743_8_gram8_run (by decide +kernel)

def box19743_8_gram0 : Tree 12 := .split 34 0x615221303210b49864a5a265b4939843904365a27051502121303210b3984398b38491849084b49321539843213032104398a38642a56375a265b3849083215398434381 1 10 (112995394090635) box19743_8_gram1 box19743_8_gram8
private theorem box19743_8_gram0_checked : box19743_8_gram0.checkToFrom row19743Orientation.signs (fun _ => false) box19743_8_start = true :=
  Tree.checkToFrom_split_eq box19743_8_gram0_run box19743_8_gram0_left_eq box19743_8_gram0_right_eq box19743_8_gram1_checked box19743_8_gram8_checked

def box19743_8 : CoherenceTree 12 := .box box19743_8_gram0

theorem box19743_8_checked : box19743_8.withAngles row19743Pattern row19743Orientation.signs row19743Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19743Pattern) (s := row19743Orientation.signs) (cuts := row19743Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box19743_8_gram0)
    box19743_8_start_eq box19743_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
