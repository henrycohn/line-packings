module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29514Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29514 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29514_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29514Pattern row29514Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box29514_2_start : Option (Grid 12) := box29514_2_startRows.map Grid.ofRows
private theorem box29514_2_start_eq : (some (angleStart row29514Pattern row29514Cuts (204896190859312, 205265626766245))) = box29514_2_start := by decide +kernel

private def box29514_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_2_start.bind (run row29514Orientation.signs 14 0x50415470807550415470504154702130637450714270327073407310))).map Grid.toRows)
private def box29514_2_gram0_run0 : Option (Grid 12) := box29514_2_gram0_run0Rows.map Grid.ofRows
private theorem box29514_2_gram0_run0_eq : (box29514_2_start.bind (run row29514Orientation.signs 14 0x50415470807550415470504154702130637450714270327073407310)) = box29514_2_gram0_run0 := by decide +kernel

private theorem box29514_2_gram0_run : box29514_2_start.bind (run row29514Orientation.signs 14 0x50415470807550415470504154702130637450714270327073407310) = box29514_2_gram0_run0 :=
  box29514_2_gram0_run0_eq

private def box29514_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_2_gram0_run0 0 0 2 4 (-101662979667132) false).map Grid.toRows)
private def box29514_2_gram0_left : Option (Grid 12) := box29514_2_gram0_leftRows.map Grid.ofRows
private theorem box29514_2_gram0_left_eq : splitChild? row29514Orientation.signs box29514_2_gram0_run0 0 0 2 4 (-101662979667132) false = box29514_2_gram0_left := by decide +kernel

private def box29514_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_2_gram0_run0 0 0 2 4 (-101662979667132) true).map Grid.toRows)
private def box29514_2_gram0_right : Option (Grid 12) := box29514_2_gram0_rightRows.map Grid.ofRows
private theorem box29514_2_gram0_right_eq : splitChild? row29514Orientation.signs box29514_2_gram0_run0 0 0 2 4 (-101662979667132) true = box29514_2_gram0_right := by decide +kernel

private def box29514_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_2_gram0_left.bind (run row29514Orientation.signs 23 0x86a4a653867284726472874263428432875032404276638580758364326464728742427663858374847264728750))).map Grid.toRows)
private def box29514_2_gram1_run0 : Option (Grid 12) := box29514_2_gram1_run0Rows.map Grid.ofRows
private theorem box29514_2_gram1_run0_eq : (box29514_2_gram0_left.bind (run row29514Orientation.signs 23 0x86a4a653867284726472874263428432875032404276638580758364326464728742427663858374847264728750)) = box29514_2_gram1_run0 := by decide +kernel

private theorem box29514_2_gram1_run : box29514_2_gram0_left.bind (run row29514Orientation.signs 23 0x86a4a653867284726472874263428432875032404276638580758364326464728742427663858374847264728750) = box29514_2_gram1_run0 :=
  box29514_2_gram1_run0_eq

def box29514_2_gram1 : Tree 12 := .close 23 0x86a4a653867284726472874263428432875032404276638580758364326464728742427663858374847264728750
private theorem box29514_2_gram1_checked : box29514_2_gram1.checkToFrom row29514Orientation.signs (fun _ => false) box29514_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box29514_2_gram1_run (by decide +kernel)

private theorem box29514_2_gram2_run : box29514_2_gram0_right.bind (run row29514Orientation.signs 0 0x0) = box29514_2_gram0_right :=
  run_from_zero row29514Orientation.signs 0 box29514_2_gram0_right

private def box29514_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_2_gram0_right 0 0 2 4 (-59245622411887) false).map Grid.toRows)
private def box29514_2_gram2_left : Option (Grid 12) := box29514_2_gram2_leftRows.map Grid.ofRows
private theorem box29514_2_gram2_left_eq : splitChild? row29514Orientation.signs box29514_2_gram0_right 0 0 2 4 (-59245622411887) false = box29514_2_gram2_left := by decide +kernel

private def box29514_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29514Orientation.signs box29514_2_gram0_right 0 0 2 4 (-59245622411887) true).map Grid.toRows)
private def box29514_2_gram2_right : Option (Grid 12) := box29514_2_gram2_rightRows.map Grid.ofRows
private theorem box29514_2_gram2_right_eq : splitChild? row29514Orientation.signs box29514_2_gram0_right 0 0 2 4 (-59245622411887) true = box29514_2_gram2_right := by decide +kernel

private def box29514_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_2_gram2_left.bind (run row29514Orientation.signs 9 0x816561722140213081202143324021303274))).map Grid.toRows)
private def box29514_2_gram3_run0 : Option (Grid 12) := box29514_2_gram3_run0Rows.map Grid.ofRows
private theorem box29514_2_gram3_run0_eq : (box29514_2_gram2_left.bind (run row29514Orientation.signs 9 0x816561722140213081202143324021303274)) = box29514_2_gram3_run0 := by decide +kernel

private theorem box29514_2_gram3_run : box29514_2_gram2_left.bind (run row29514Orientation.signs 9 0x816561722140213081202143324021303274) = box29514_2_gram3_run0 :=
  box29514_2_gram3_run0_eq

def box29514_2_gram3 : Tree 12 := .close 9 0x816561722140213081202143324021303274
private theorem box29514_2_gram3_checked : box29514_2_gram3.checkToFrom row29514Orientation.signs (fun _ => false) box29514_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box29514_2_gram3_run (by decide +kernel)

private def box29514_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29514_2_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29514_2_gram4_run0 : Option (Grid 12) := box29514_2_gram4_run0Rows.map Grid.ofRows
private theorem box29514_2_gram4_run0_eq : (box29514_2_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140)) = box29514_2_gram4_run0 := by decide +kernel

private theorem box29514_2_gram4_run : box29514_2_gram2_right.bind (run row29514Orientation.signs 3 0x432132402140) = box29514_2_gram4_run0 :=
  box29514_2_gram4_run0_eq

def box29514_2_gram4 : Tree 12 := .close 3 0x432132402140
private theorem box29514_2_gram4_checked : box29514_2_gram4.checkToFrom row29514Orientation.signs (fun _ => false) box29514_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box29514_2_gram4_run (by decide +kernel)

def box29514_2_gram2 : Tree 12 := .split 0 0x0 2 4 (-59245622411887) box29514_2_gram3 box29514_2_gram4
private theorem box29514_2_gram2_checked : box29514_2_gram2.checkToFrom row29514Orientation.signs (fun _ => false) box29514_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box29514_2_gram2_run box29514_2_gram2_left_eq box29514_2_gram2_right_eq box29514_2_gram3_checked box29514_2_gram4_checked

def box29514_2_gram0 : Tree 12 := .split 14 0x50415470807550415470504154702130637450714270327073407310 2 4 (-101662979667132) box29514_2_gram1 box29514_2_gram2
private theorem box29514_2_gram0_checked : box29514_2_gram0.checkToFrom row29514Orientation.signs (fun _ => false) box29514_2_start = true :=
  Tree.checkToFrom_split_eq box29514_2_gram0_run box29514_2_gram0_left_eq box29514_2_gram0_right_eq box29514_2_gram1_checked box29514_2_gram2_checked

def box29514_2 : CoherenceTree 12 := .box box29514_2_gram0

theorem box29514_2_checked : box29514_2.withAngles row29514Pattern row29514Orientation.signs row29514Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29514Pattern) (s := row29514Orientation.signs) (cuts := row29514Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box29514_2_gram0)
    box29514_2_start_eq box29514_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
