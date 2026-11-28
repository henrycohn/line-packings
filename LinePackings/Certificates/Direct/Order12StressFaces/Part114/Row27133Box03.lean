module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27133 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27133_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27133Pattern row27133Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27133_3_start : Option (Grid 12) := box27133_3_startRows.map Grid.ofRows
private theorem box27133_3_start_eq : (some (angleStart row27133Pattern row27133Cuts (204896190859312, 205265626766245))) = box27133_3_start := by decide +kernel

private def box27133_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_start.bind (run row27133Orientation.signs 13 0x804392819031213032109384849321303210a043904121303210))).map Grid.toRows)
private def box27133_3_gram0_run0 : Option (Grid 12) := box27133_3_gram0_run0Rows.map Grid.ofRows
private theorem box27133_3_gram0_run0_eq : (box27133_3_start.bind (run row27133Orientation.signs 13 0x804392819031213032109384849321303210a043904121303210)) = box27133_3_gram0_run0 := by decide +kernel

private theorem box27133_3_gram0_run : box27133_3_start.bind (run row27133Orientation.signs 13 0x804392819031213032109384849321303210a043904121303210) = box27133_3_gram0_run0 :=
  box27133_3_gram0_run0_eq

private def box27133_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram0_run0 0 0 0 7 (111046945961443) false).map Grid.toRows)
private def box27133_3_gram0_left : Option (Grid 12) := box27133_3_gram0_leftRows.map Grid.ofRows
private theorem box27133_3_gram0_left_eq : splitChild? row27133Orientation.signs box27133_3_gram0_run0 0 0 0 7 (111046945961443) false = box27133_3_gram0_left := by decide +kernel

private def box27133_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram0_run0 0 0 0 7 (111046945961443) true).map Grid.toRows)
private def box27133_3_gram0_right : Option (Grid 12) := box27133_3_gram0_rightRows.map Grid.ofRows
private theorem box27133_3_gram0_right_eq : splitChild? row27133Orientation.signs box27133_3_gram0_run0 0 0 0 7 (111046945961443) true = box27133_3_gram0_right := by decide +kernel

private def box27133_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072))).map Grid.toRows)
private def box27133_3_gram1_run0 : Option (Grid 12) := box27133_3_gram1_run0Rows.map Grid.ofRows
private theorem box27133_3_gram1_run0_eq : (box27133_3_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072)) = box27133_3_gram1_run0 := by decide +kernel

private theorem box27133_3_gram1_run : box27133_3_gram0_left.bind (run row27133Orientation.signs 2 0xa0729072) = box27133_3_gram1_run0 :=
  box27133_3_gram1_run0_eq

private def box27133_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram1_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27133_3_gram1_left : Option (Grid 12) := box27133_3_gram1_leftRows.map Grid.ofRows
private theorem box27133_3_gram1_left_eq : splitChild? row27133Orientation.signs box27133_3_gram1_run0 0 0 4 7 (-111046945961444) false = box27133_3_gram1_left := by decide +kernel

private def box27133_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram1_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27133_3_gram1_right : Option (Grid 12) := box27133_3_gram1_rightRows.map Grid.ofRows
private theorem box27133_3_gram1_right_eq : splitChild? row27133Orientation.signs box27133_3_gram1_run0 0 0 4 7 (-111046945961444) true = box27133_3_gram1_right := by decide +kernel

private def box27133_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4))).map Grid.toRows)
private def box27133_3_gram2_run0 : Option (Grid 12) := box27133_3_gram2_run0Rows.map Grid.ofRows
private theorem box27133_3_gram2_run0_eq : (box27133_3_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4)) = box27133_3_gram2_run0 := by decide +kernel

private theorem box27133_3_gram2_run : box27133_3_gram1_left.bind (run row27133Orientation.signs 3 0x7094907270a4) = box27133_3_gram2_run0 :=
  box27133_3_gram2_run0_eq

def box27133_3_gram2 : Tree 12 := .close 3 0x7094907270a4
private theorem box27133_3_gram2_checked : box27133_3_gram2.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box27133_3_gram2_run (by decide +kernel)

private def box27133_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram1_right.bind (run row27133Orientation.signs 6 0x703273a032a0a340a097a974))).map Grid.toRows)
private def box27133_3_gram3_run0 : Option (Grid 12) := box27133_3_gram3_run0Rows.map Grid.ofRows
private theorem box27133_3_gram3_run0_eq : (box27133_3_gram1_right.bind (run row27133Orientation.signs 6 0x703273a032a0a340a097a974)) = box27133_3_gram3_run0 := by decide +kernel

private theorem box27133_3_gram3_run : box27133_3_gram1_right.bind (run row27133Orientation.signs 6 0x703273a032a0a340a097a974) = box27133_3_gram3_run0 :=
  box27133_3_gram3_run0_eq

def box27133_3_gram3 : Tree 12 := .close 6 0x703273a032a0a340a097a974
private theorem box27133_3_gram3_checked : box27133_3_gram3.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27133_3_gram3_run (by decide +kernel)

def box27133_3_gram1 : Tree 12 := .split 2 0xa0729072 4 7 (-111046945961444) box27133_3_gram2 box27133_3_gram3
private theorem box27133_3_gram1_checked : box27133_3_gram1.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27133_3_gram1_run box27133_3_gram1_left_eq box27133_3_gram1_right_eq box27133_3_gram2_checked box27133_3_gram3_checked

private def box27133_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram0_right.bind (run row27133Orientation.signs 2 0x80919072))).map Grid.toRows)
private def box27133_3_gram4_run0 : Option (Grid 12) := box27133_3_gram4_run0Rows.map Grid.ofRows
private theorem box27133_3_gram4_run0_eq : (box27133_3_gram0_right.bind (run row27133Orientation.signs 2 0x80919072)) = box27133_3_gram4_run0 := by decide +kernel

private theorem box27133_3_gram4_run : box27133_3_gram0_right.bind (run row27133Orientation.signs 2 0x80919072) = box27133_3_gram4_run0 :=
  box27133_3_gram4_run0_eq

private def box27133_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram4_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27133_3_gram4_left : Option (Grid 12) := box27133_3_gram4_leftRows.map Grid.ofRows
private theorem box27133_3_gram4_left_eq : splitChild? row27133Orientation.signs box27133_3_gram4_run0 0 0 4 7 (-111046945961444) false = box27133_3_gram4_left := by decide +kernel

private def box27133_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram4_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27133_3_gram4_right : Option (Grid 12) := box27133_3_gram4_rightRows.map Grid.ofRows
private theorem box27133_3_gram4_right_eq : splitChild? row27133Orientation.signs box27133_3_gram4_run0 0 0 4 7 (-111046945961444) true = box27133_3_gram4_right := by decide +kernel

private theorem box27133_3_gram5_run : box27133_3_gram4_left.bind (run row27133Orientation.signs 0 0x0) = box27133_3_gram4_left :=
  run_from_zero row27133Orientation.signs 0 box27133_3_gram4_left

private def box27133_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram4_left 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27133_3_gram5_left : Option (Grid 12) := box27133_3_gram5_leftRows.map Grid.ofRows
private theorem box27133_3_gram5_left_eq : splitChild? row27133Orientation.signs box27133_3_gram4_left 0 0 0 7 (158156286363844) false = box27133_3_gram5_left := by decide +kernel

private def box27133_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram4_left 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27133_3_gram5_right : Option (Grid 12) := box27133_3_gram5_rightRows.map Grid.ofRows
private theorem box27133_3_gram5_right_eq : splitChild? row27133Orientation.signs box27133_3_gram4_left 0 0 0 7 (158156286363844) true = box27133_3_gram5_right := by decide +kernel

private def box27133_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram5_left.bind (run row27133Orientation.signs 5 0x98319340914093109072))).map Grid.toRows)
private def box27133_3_gram6_run0 : Option (Grid 12) := box27133_3_gram6_run0Rows.map Grid.ofRows
private theorem box27133_3_gram6_run0_eq : (box27133_3_gram5_left.bind (run row27133Orientation.signs 5 0x98319340914093109072)) = box27133_3_gram6_run0 := by decide +kernel

private theorem box27133_3_gram6_run : box27133_3_gram5_left.bind (run row27133Orientation.signs 5 0x98319340914093109072) = box27133_3_gram6_run0 :=
  box27133_3_gram6_run0_eq

def box27133_3_gram6 : Tree 12 := .close 5 0x98319340914093109072
private theorem box27133_3_gram6_checked : box27133_3_gram6.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27133_3_gram6_run (by decide +kernel)

private def box27133_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram5_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270))).map Grid.toRows)
private def box27133_3_gram7_run0 : Option (Grid 12) := box27133_3_gram7_run0Rows.map Grid.ofRows
private theorem box27133_3_gram7_run0_eq : (box27133_3_gram5_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270)) = box27133_3_gram7_run0 := by decide +kernel

private theorem box27133_3_gram7_run : box27133_3_gram5_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270) = box27133_3_gram7_run0 :=
  box27133_3_gram7_run0_eq

def box27133_3_gram7 : Tree 12 := .close 16 0x9843849093108094907292819031827084309384849380919310907292818270
private theorem box27133_3_gram7_checked : box27133_3_gram7.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box27133_3_gram7_run (by decide +kernel)

def box27133_3_gram5 : Tree 12 := .split 0 0x0 0 7 (158156286363844) box27133_3_gram6 box27133_3_gram7
private theorem box27133_3_gram5_checked : box27133_3_gram5.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box27133_3_gram5_run box27133_3_gram5_left_eq box27133_3_gram5_right_eq box27133_3_gram6_checked box27133_3_gram7_checked

private def box27133_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram4_right.bind (run row27133Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27133_3_gram8_run0 : Option (Grid 12) := box27133_3_gram8_run0Rows.map Grid.ofRows
private theorem box27133_3_gram8_run0_eq : (box27133_3_gram4_right.bind (run row27133Orientation.signs 1 0xa974)) = box27133_3_gram8_run0 := by decide +kernel

private theorem box27133_3_gram8_run : box27133_3_gram4_right.bind (run row27133Orientation.signs 1 0xa974) = box27133_3_gram8_run0 :=
  box27133_3_gram8_run0_eq

private def box27133_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram8_run0 0 0 0 7 (158156286363844) false).map Grid.toRows)
private def box27133_3_gram8_left : Option (Grid 12) := box27133_3_gram8_leftRows.map Grid.ofRows
private theorem box27133_3_gram8_left_eq : splitChild? row27133Orientation.signs box27133_3_gram8_run0 0 0 0 7 (158156286363844) false = box27133_3_gram8_left := by decide +kernel

private def box27133_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27133Orientation.signs box27133_3_gram8_run0 0 0 0 7 (158156286363844) true).map Grid.toRows)
private def box27133_3_gram8_right : Option (Grid 12) := box27133_3_gram8_rightRows.map Grid.ofRows
private theorem box27133_3_gram8_right_eq : splitChild? row27133Orientation.signs box27133_3_gram8_run0 0 0 0 7 (158156286363844) true = box27133_3_gram8_right := by decide +kernel

private def box27133_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram8_left.bind (run row27133Orientation.signs 4 0xa097a087a0949072))).map Grid.toRows)
private def box27133_3_gram9_run0 : Option (Grid 12) := box27133_3_gram9_run0Rows.map Grid.ofRows
private theorem box27133_3_gram9_run0_eq : (box27133_3_gram8_left.bind (run row27133Orientation.signs 4 0xa097a087a0949072)) = box27133_3_gram9_run0 := by decide +kernel

private theorem box27133_3_gram9_run : box27133_3_gram8_left.bind (run row27133Orientation.signs 4 0xa097a087a0949072) = box27133_3_gram9_run0 :=
  box27133_3_gram9_run0_eq

def box27133_3_gram9 : Tree 12 := .close 4 0xa097a087a0949072
private theorem box27133_3_gram9_checked : box27133_3_gram9.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27133_3_gram9_run (by decide +kernel)

private def box27133_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27133_3_gram8_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270))).map Grid.toRows)
private def box27133_3_gram10_run0 : Option (Grid 12) := box27133_3_gram10_run0Rows.map Grid.ofRows
private theorem box27133_3_gram10_run0_eq : (box27133_3_gram8_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270)) = box27133_3_gram10_run0 := by decide +kernel

private theorem box27133_3_gram10_run : box27133_3_gram8_right.bind (run row27133Orientation.signs 16 0x9843849093108094907292819031827084309384849380919310907292818270) = box27133_3_gram10_run0 :=
  box27133_3_gram10_run0_eq

def box27133_3_gram10 : Tree 12 := .close 16 0x9843849093108094907292819031827084309384849380919310907292818270
private theorem box27133_3_gram10_checked : box27133_3_gram10.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27133_3_gram10_run (by decide +kernel)

def box27133_3_gram8 : Tree 12 := .split 1 0xa974 0 7 (158156286363844) box27133_3_gram9 box27133_3_gram10
private theorem box27133_3_gram8_checked : box27133_3_gram8.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box27133_3_gram8_run box27133_3_gram8_left_eq box27133_3_gram8_right_eq box27133_3_gram9_checked box27133_3_gram10_checked

def box27133_3_gram4 : Tree 12 := .split 2 0x80919072 4 7 (-111046945961444) box27133_3_gram5 box27133_3_gram8
private theorem box27133_3_gram4_checked : box27133_3_gram4.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27133_3_gram4_run box27133_3_gram4_left_eq box27133_3_gram4_right_eq box27133_3_gram5_checked box27133_3_gram8_checked

def box27133_3_gram0 : Tree 12 := .split 13 0x804392819031213032109384849321303210a043904121303210 0 7 (111046945961443) box27133_3_gram1 box27133_3_gram4
private theorem box27133_3_gram0_checked : box27133_3_gram0.checkToFrom row27133Orientation.signs (fun _ => false) box27133_3_start = true :=
  Tree.checkToFrom_split_eq box27133_3_gram0_run box27133_3_gram0_left_eq box27133_3_gram0_right_eq box27133_3_gram1_checked box27133_3_gram4_checked

def box27133_3 : CoherenceTree 12 := .box box27133_3_gram0

theorem box27133_3_checked : box27133_3.withAngles row27133Pattern row27133Orientation.signs row27133Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27133Pattern) (s := row27133Orientation.signs) (cuts := row27133Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27133_3_gram0)
    box27133_3_start_eq box27133_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
