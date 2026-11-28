module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box26378_2_start : Option (Grid 12) := box26378_2_startRows.map Grid.ofRows
private theorem box26378_2_start_eq : (some (angleStart row26378Pattern row26378Cuts (205265626766245, 206004498580110))) = box26378_2_start := by decide +kernel

private def box26378_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_2_start.bind (run row26378Orientation.signs 14 0xa29792a7a29792a72160321073a571a59043504354a1526160312160))).map Grid.toRows)
private def box26378_2_gram0_run0 : Option (Grid 12) := box26378_2_gram0_run0Rows.map Grid.ofRows
private theorem box26378_2_gram0_run0_eq : (box26378_2_start.bind (run row26378Orientation.signs 14 0xa29792a7a29792a72160321073a571a59043504354a1526160312160)) = box26378_2_gram0_run0 := by decide +kernel

private theorem box26378_2_gram0_run : box26378_2_start.bind (run row26378Orientation.signs 14 0xa29792a7a29792a72160321073a571a59043504354a1526160312160) = box26378_2_gram0_run0 :=
  box26378_2_gram0_run0_eq

private def box26378_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_2_gram0_run0 0 0 4 5 (126195800567349) false).map Grid.toRows)
private def box26378_2_gram0_left : Option (Grid 12) := box26378_2_gram0_leftRows.map Grid.ofRows
private theorem box26378_2_gram0_left_eq : splitChild? row26378Orientation.signs box26378_2_gram0_run0 0 0 4 5 (126195800567349) false = box26378_2_gram0_left := by decide +kernel

private def box26378_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_2_gram0_run0 0 0 4 5 (126195800567349) true).map Grid.toRows)
private def box26378_2_gram0_right : Option (Grid 12) := box26378_2_gram0_rightRows.map Grid.ofRows
private theorem box26378_2_gram0_right_eq : splitChild? row26378Orientation.signs box26378_2_gram0_run0 0 0 4 5 (126195800567349) true = box26378_2_gram0_right := by decide +kernel

private theorem box26378_2_gram1_run : box26378_2_gram0_left.bind (run row26378Orientation.signs 0 0x0) = box26378_2_gram0_left :=
  run_from_zero row26378Orientation.signs 0 box26378_2_gram0_left

private def box26378_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_2_gram0_left 0 0 4 5 (86291451560968) false).map Grid.toRows)
private def box26378_2_gram1_left : Option (Grid 12) := box26378_2_gram1_leftRows.map Grid.ofRows
private theorem box26378_2_gram1_left_eq : splitChild? row26378Orientation.signs box26378_2_gram0_left 0 0 4 5 (86291451560968) false = box26378_2_gram1_left := by decide +kernel

private def box26378_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_2_gram0_left 0 0 4 5 (86291451560968) true).map Grid.toRows)
private def box26378_2_gram1_right : Option (Grid 12) := box26378_2_gram1_rightRows.map Grid.ofRows
private theorem box26378_2_gram1_right_eq : splitChild? row26378Orientation.signs box26378_2_gram0_left 0 0 4 5 (86291451560968) true = box26378_2_gram1_right := by decide +kernel

private def box26378_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_2_gram1_left.bind (run row26378Orientation.signs 25 0x52b3b2535240324042b6b2935273b953b45353413290b39892a7739554a1a271a19571959354735491549054745153415041))).map Grid.toRows)
private def box26378_2_gram2_run0 : Option (Grid 12) := box26378_2_gram2_run0Rows.map Grid.ofRows
private theorem box26378_2_gram2_run0_eq : (box26378_2_gram1_left.bind (run row26378Orientation.signs 25 0x52b3b2535240324042b6b2935273b953b45353413290b39892a7739554a1a271a19571959354735491549054745153415041)) = box26378_2_gram2_run0 := by decide +kernel

private theorem box26378_2_gram2_run : box26378_2_gram1_left.bind (run row26378Orientation.signs 25 0x52b3b2535240324042b6b2935273b953b45353413290b39892a7739554a1a271a19571959354735491549054745153415041) = box26378_2_gram2_run0 :=
  box26378_2_gram2_run0_eq

def box26378_2_gram2 : Tree 12 := .close 25 0x52b3b2535240324042b6b2935273b953b45353413290b39892a7739554a1a271a19571959354735491549054745153415041
private theorem box26378_2_gram2_checked : box26378_2_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box26378_2_gram2_run (by decide +kernel)

private def box26378_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_2_gram1_right.bind (run row26378Orientation.signs 22 0x5230532032b552b35273b2533250b398b2735273b953b75373503250b39870545273b7957495739553415041))).map Grid.toRows)
private def box26378_2_gram3_run0 : Option (Grid 12) := box26378_2_gram3_run0Rows.map Grid.ofRows
private theorem box26378_2_gram3_run0_eq : (box26378_2_gram1_right.bind (run row26378Orientation.signs 22 0x5230532032b552b35273b2533250b398b2735273b953b75373503250b39870545273b7957495739553415041)) = box26378_2_gram3_run0 := by decide +kernel

private theorem box26378_2_gram3_run : box26378_2_gram1_right.bind (run row26378Orientation.signs 22 0x5230532032b552b35273b2533250b398b2735273b953b75373503250b39870545273b7957495739553415041) = box26378_2_gram3_run0 :=
  box26378_2_gram3_run0_eq

def box26378_2_gram3 : Tree 12 := .close 22 0x5230532032b552b35273b2533250b398b2735273b953b75373503250b39870545273b7957495739553415041
private theorem box26378_2_gram3_checked : box26378_2_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box26378_2_gram3_run (by decide +kernel)

def box26378_2_gram1 : Tree 12 := .split 0 0x0 4 5 (86291451560968) box26378_2_gram2 box26378_2_gram3
private theorem box26378_2_gram1_checked : box26378_2_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_2_gram1_run box26378_2_gram1_left_eq box26378_2_gram1_right_eq box26378_2_gram2_checked box26378_2_gram3_checked

private def box26378_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_2_gram0_right.bind (run row26378Orientation.signs 7 0x7540549774957054745074a55041))).map Grid.toRows)
private def box26378_2_gram4_run0 : Option (Grid 12) := box26378_2_gram4_run0Rows.map Grid.ofRows
private theorem box26378_2_gram4_run0_eq : (box26378_2_gram0_right.bind (run row26378Orientation.signs 7 0x7540549774957054745074a55041)) = box26378_2_gram4_run0 := by decide +kernel

private theorem box26378_2_gram4_run : box26378_2_gram0_right.bind (run row26378Orientation.signs 7 0x7540549774957054745074a55041) = box26378_2_gram4_run0 :=
  box26378_2_gram4_run0_eq

def box26378_2_gram4 : Tree 12 := .close 7 0x7540549774957054745074a55041
private theorem box26378_2_gram4_checked : box26378_2_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_2_gram4_run (by decide +kernel)

def box26378_2_gram0 : Tree 12 := .split 14 0xa29792a7a29792a72160321073a571a59043504354a1526160312160 4 5 (126195800567349) box26378_2_gram1 box26378_2_gram4
private theorem box26378_2_gram0_checked : box26378_2_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_2_start = true :=
  Tree.checkToFrom_split_eq box26378_2_gram0_run box26378_2_gram0_left_eq box26378_2_gram0_right_eq box26378_2_gram1_checked box26378_2_gram4_checked

def box26378_2 : CoherenceTree 12 := .box box26378_2_gram0

theorem box26378_2_checked : box26378_2.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box26378_2_gram0)
    box26378_2_start_eq box26378_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
