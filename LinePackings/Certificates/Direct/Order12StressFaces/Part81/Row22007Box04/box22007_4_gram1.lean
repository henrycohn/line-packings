module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box04.Bounds

/-! # Gram checks for row 22007 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram0_left.bind (run row22007Orientation.signs 32 0x42766072746070646072406270646072406270646072406270646072406270646072406270646072406270646072406270642153607240623210706421536072213032104076706421536072213032104076706421536072213074203210))).map Grid.toRows)
private def box22007_4_gram1_run0 : Option (Grid 12) := box22007_4_gram1_run0Rows.map Grid.ofRows
private theorem box22007_4_gram1_run0_eq : (box22007_4_gram0_left.bind (run row22007Orientation.signs 32 0x42766072746070646072406270646072406270646072406270646072406270646072406270646072406270646072406270642153607240623210706421536072213032104076706421536072213032104076706421536072213074203210)) = box22007_4_gram1_run0 := by decide +kernel

private def box22007_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram1_run0.bind (run row22007Orientation.signs 15 0x427660727460706460724062706460724062706460724062706460724062))).map Grid.toRows)
private def box22007_4_gram1_run32 : Option (Grid 12) := box22007_4_gram1_run32Rows.map Grid.ofRows
private theorem box22007_4_gram1_run32_eq : (box22007_4_gram1_run0.bind (run row22007Orientation.signs 15 0x427660727460706460724062706460724062706460724062706460724062)) = box22007_4_gram1_run32 := by decide +kernel

private theorem box22007_4_gram1_run : box22007_4_gram0_left.bind (run row22007Orientation.signs 47 0x42766072746070646072406270646072406270646072406270646072406270646072406270646072406270646072406270642153607240623210706421536072213032104076706421536072213032104076706421536072213074203210) = box22007_4_gram1_run32 :=
  run_from_eq row22007Orientation.signs 32 15 0x42766072746070646072406270646072406270646072406270646072406270646072406270646072406270646072406270642153607240623210706421536072213032104076706421536072213032104076706421536072213074203210 box22007_4_gram1_run0_eq (box22007_4_gram1_run32_eq)

private def box22007_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram1_run32 0 0 1 2 (79665673173824) false).map Grid.toRows)
private def box22007_4_gram1_left : Option (Grid 12) := box22007_4_gram1_leftRows.map Grid.ofRows
private theorem box22007_4_gram1_left_eq : splitChild? row22007Orientation.signs box22007_4_gram1_run32 0 0 1 2 (79665673173824) false = box22007_4_gram1_left := by decide +kernel

private def box22007_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram1_run32 0 0 1 2 (79665673173824) true).map Grid.toRows)
private def box22007_4_gram1_right : Option (Grid 12) := box22007_4_gram1_rightRows.map Grid.ofRows
private theorem box22007_4_gram1_right_eq : splitChild? row22007Orientation.signs box22007_4_gram1_run32 0 0 1 2 (79665673173824) true = box22007_4_gram1_right := by decide +kernel

private def box22007_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram1_left.bind (run row22007Orientation.signs 24 0x426042104076215360727042325140515421532142602140541021536072406270423251405154315421532143215021))).map Grid.toRows)
private def box22007_4_gram2_run0 : Option (Grid 12) := box22007_4_gram2_run0Rows.map Grid.ofRows
private theorem box22007_4_gram2_run0_eq : (box22007_4_gram1_left.bind (run row22007Orientation.signs 24 0x426042104076215360727042325140515421532142602140541021536072406270423251405154315421532143215021)) = box22007_4_gram2_run0 := by decide +kernel

private theorem box22007_4_gram2_run : box22007_4_gram1_left.bind (run row22007Orientation.signs 24 0x426042104076215360727042325140515421532142602140541021536072406270423251405154315421532143215021) = box22007_4_gram2_run0 :=
  box22007_4_gram2_run0_eq

def box22007_4_gram2 : Tree 12 := .close 24 0x426042104076215360727042325140515421532142602140541021536072406270423251405154315421532143215021
private theorem box22007_4_gram2_checked : box22007_4_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22007_4_gram2_run (by decide +kernel)

private def box22007_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_gram1_right.bind (run row22007Orientation.signs 4 0x3041432121303210))).map Grid.toRows)
private def box22007_4_gram3_run0 : Option (Grid 12) := box22007_4_gram3_run0Rows.map Grid.ofRows
private theorem box22007_4_gram3_run0_eq : (box22007_4_gram1_right.bind (run row22007Orientation.signs 4 0x3041432121303210)) = box22007_4_gram3_run0 := by decide +kernel

private theorem box22007_4_gram3_run : box22007_4_gram1_right.bind (run row22007Orientation.signs 4 0x3041432121303210) = box22007_4_gram3_run0 :=
  box22007_4_gram3_run0_eq

def box22007_4_gram3 : Tree 12 := .close 4 0x3041432121303210
private theorem box22007_4_gram3_checked : box22007_4_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box22007_4_gram3_run (by decide +kernel)

def box22007_4_gram1 : Tree 12 := .split 47 0x42766072746070646072406270646072406270646072406270646072406270646072406270646072406270646072406270642153607240623210706421536072213032104076706421536072213032104076706421536072213074203210 1 2 (79665673173824) box22007_4_gram2 box22007_4_gram3
theorem box22007_4_gram1_checked : box22007_4_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22007_4_gram1_run box22007_4_gram1_left_eq box22007_4_gram1_right_eq box22007_4_gram2_checked box22007_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
