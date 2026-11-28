module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box19932_1_start : Option (Grid 12) := box19932_1_startRows.map Grid.ofRows
private theorem box19932_1_start_eq : (some (angleStart row19932Pattern row19932Cuts (204526754952379, 205265626766245))) = box19932_1_start := by decide +kernel

private def box19932_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_1_start.bind (run row19932Orientation.signs 12 0x215321303210215321303210907490419174215321303210))).map Grid.toRows)
private def box19932_1_gram0_run0 : Option (Grid 12) := box19932_1_gram0_run0Rows.map Grid.ofRows
private theorem box19932_1_gram0_run0_eq : (box19932_1_start.bind (run row19932Orientation.signs 12 0x215321303210215321303210907490419174215321303210)) = box19932_1_gram0_run0 := by decide +kernel

private theorem box19932_1_gram0_run : box19932_1_start.bind (run row19932Orientation.signs 12 0x215321303210215321303210907490419174215321303210) = box19932_1_gram0_run0 :=
  box19932_1_gram0_run0_eq

private def box19932_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_1_gram0_run0 0 0 3 6 (94898310748165) false).map Grid.toRows)
private def box19932_1_gram0_left : Option (Grid 12) := box19932_1_gram0_leftRows.map Grid.ofRows
private theorem box19932_1_gram0_left_eq : splitChild? row19932Orientation.signs box19932_1_gram0_run0 0 0 3 6 (94898310748165) false = box19932_1_gram0_left := by decide +kernel

private def box19932_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_1_gram0_run0 0 0 3 6 (94898310748165) true).map Grid.toRows)
private def box19932_1_gram0_right : Option (Grid 12) := box19932_1_gram0_rightRows.map Grid.ofRows
private theorem box19932_1_gram0_right_eq : splitChild? row19932Orientation.signs box19932_1_gram0_run0 0 0 3 6 (94898310748165) true = box19932_1_gram0_right := by decide +kernel

private def box19932_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_1_gram0_left.bind (run row19932Orientation.signs 30 0x439193b89271b96186b9615260526532603272919271b961502121303210b365b1652153615265327291213032102153213032106153215321303210))).map Grid.toRows)
private def box19932_1_gram1_run0 : Option (Grid 12) := box19932_1_gram1_run0Rows.map Grid.ofRows
private theorem box19932_1_gram1_run0_eq : (box19932_1_gram0_left.bind (run row19932Orientation.signs 30 0x439193b89271b96186b9615260526532603272919271b961502121303210b365b1652153615265327291213032102153213032106153215321303210)) = box19932_1_gram1_run0 := by decide +kernel

private theorem box19932_1_gram1_run : box19932_1_gram0_left.bind (run row19932Orientation.signs 30 0x439193b89271b96186b9615260526532603272919271b961502121303210b365b1652153615265327291213032102153213032106153215321303210) = box19932_1_gram1_run0 :=
  box19932_1_gram1_run0_eq

private def box19932_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_1_gram1_run0 0 0 0 6 (111315818161761) false).map Grid.toRows)
private def box19932_1_gram1_left : Option (Grid 12) := box19932_1_gram1_leftRows.map Grid.ofRows
private theorem box19932_1_gram1_left_eq : splitChild? row19932Orientation.signs box19932_1_gram1_run0 0 0 0 6 (111315818161761) false = box19932_1_gram1_left := by decide +kernel

private def box19932_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_1_gram1_run0 0 0 0 6 (111315818161761) true).map Grid.toRows)
private def box19932_1_gram1_right : Option (Grid 12) := box19932_1_gram1_rightRows.map Grid.ofRows
private theorem box19932_1_gram1_right_eq : splitChild? row19932Orientation.signs box19932_1_gram1_run0 0 0 0 6 (111315818161761) true = box19932_1_gram1_right := by decide +kernel

private def box19932_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_1_gram1_left.bind (run row19932Orientation.signs 8 0xa43043104096a0767094609490626480))).map Grid.toRows)
private def box19932_1_gram2_run0 : Option (Grid 12) := box19932_1_gram2_run0Rows.map Grid.ofRows
private theorem box19932_1_gram2_run0_eq : (box19932_1_gram1_left.bind (run row19932Orientation.signs 8 0xa43043104096a0767094609490626480)) = box19932_1_gram2_run0 := by decide +kernel

private theorem box19932_1_gram2_run : box19932_1_gram1_left.bind (run row19932Orientation.signs 8 0xa43043104096a0767094609490626480) = box19932_1_gram2_run0 :=
  box19932_1_gram2_run0_eq

def box19932_1_gram2 : Tree 12 := .close 8 0xa43043104096a0767094609490626480
private theorem box19932_1_gram2_checked : box19932_1_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_1_gram2_run (by decide +kernel)

private def box19932_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_1_gram1_right.bind (run row19932Orientation.signs 21 0xb398b36553626532b961931032102196b165618486918491648190818190819384906470931070949062))).map Grid.toRows)
private def box19932_1_gram3_run0 : Option (Grid 12) := box19932_1_gram3_run0Rows.map Grid.ofRows
private theorem box19932_1_gram3_run0_eq : (box19932_1_gram1_right.bind (run row19932Orientation.signs 21 0xb398b36553626532b961931032102196b165618486918491648190818190819384906470931070949062)) = box19932_1_gram3_run0 := by decide +kernel

private theorem box19932_1_gram3_run : box19932_1_gram1_right.bind (run row19932Orientation.signs 21 0xb398b36553626532b961931032102196b165618486918491648190818190819384906470931070949062) = box19932_1_gram3_run0 :=
  box19932_1_gram3_run0_eq

def box19932_1_gram3 : Tree 12 := .close 21 0xb398b36553626532b961931032102196b165618486918491648190818190819384906470931070949062
private theorem box19932_1_gram3_checked : box19932_1_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box19932_1_gram3_run (by decide +kernel)

def box19932_1_gram1 : Tree 12 := .split 30 0x439193b89271b96186b9615260526532603272919271b961502121303210b365b1652153615265327291213032102153213032106153215321303210 0 6 (111315818161761) box19932_1_gram2 box19932_1_gram3
private theorem box19932_1_gram1_checked : box19932_1_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_1_gram1_run box19932_1_gram1_left_eq box19932_1_gram1_right_eq box19932_1_gram2_checked box19932_1_gram3_checked

private def box19932_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_1_gram0_right.bind (run row19932Orientation.signs 4 0x3276729121303210))).map Grid.toRows)
private def box19932_1_gram4_run0 : Option (Grid 12) := box19932_1_gram4_run0Rows.map Grid.ofRows
private theorem box19932_1_gram4_run0_eq : (box19932_1_gram0_right.bind (run row19932Orientation.signs 4 0x3276729121303210)) = box19932_1_gram4_run0 := by decide +kernel

private theorem box19932_1_gram4_run : box19932_1_gram0_right.bind (run row19932Orientation.signs 4 0x3276729121303210) = box19932_1_gram4_run0 :=
  box19932_1_gram4_run0_eq

def box19932_1_gram4 : Tree 12 := .close 4 0x3276729121303210
private theorem box19932_1_gram4_checked : box19932_1_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_1_gram4_run (by decide +kernel)

def box19932_1_gram0 : Tree 12 := .split 12 0x215321303210215321303210907490419174215321303210 3 6 (94898310748165) box19932_1_gram1 box19932_1_gram4
private theorem box19932_1_gram0_checked : box19932_1_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_1_start = true :=
  Tree.checkToFrom_split_eq box19932_1_gram0_run box19932_1_gram0_left_eq box19932_1_gram0_right_eq box19932_1_gram1_checked box19932_1_gram4_checked

def box19932_1 : CoherenceTree 12 := .box box19932_1_gram0

theorem box19932_1_checked : box19932_1.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box19932_1_gram0)
    box19932_1_start_eq box19932_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
