module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box26394_2_start : Option (Grid 12) := box26394_2_startRows.map Grid.ofRows
private theorem box26394_2_start_eq : (some (angleStart row26394Pattern row26394Cuts (206743370393976, 207482242207841))) = box26394_2_start := by decide +kernel

private def box26394_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_start.bind (run row26394Orientation.signs 10 0x92a38273807332107398216073a9a39884939043))).map Grid.toRows)
private def box26394_2_gram0_run0 : Option (Grid 12) := box26394_2_gram0_run0Rows.map Grid.ofRows
private theorem box26394_2_gram0_run0_eq : (box26394_2_start.bind (run row26394Orientation.signs 10 0x92a38273807332107398216073a9a39884939043)) = box26394_2_gram0_run0 := by decide +kernel

private theorem box26394_2_gram0_run : box26394_2_start.bind (run row26394Orientation.signs 10 0x92a38273807332107398216073a9a39884939043) = box26394_2_gram0_run0 :=
  box26394_2_gram0_run0_eq

private def box26394_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_2_gram0_run0 0 0 4 8 (100703675825385) false).map Grid.toRows)
private def box26394_2_gram0_left : Option (Grid 12) := box26394_2_gram0_leftRows.map Grid.ofRows
private theorem box26394_2_gram0_left_eq : splitChild? row26394Orientation.signs box26394_2_gram0_run0 0 0 4 8 (100703675825385) false = box26394_2_gram0_left := by decide +kernel

private def box26394_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_2_gram0_run0 0 0 4 8 (100703675825385) true).map Grid.toRows)
private def box26394_2_gram0_right : Option (Grid 12) := box26394_2_gram0_rightRows.map Grid.ofRows
private theorem box26394_2_gram0_right_eq : splitChild? row26394Orientation.signs box26394_2_gram0_run0 0 0 4 8 (100703675825385) true = box26394_2_gram0_right := by decide +kernel

private def box26394_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram0_left.bind (run row26394Orientation.signs 24 0x821021988297809491849084809390729281849021303210219882979184907292a332a09140a098a087908470838043))).map Grid.toRows)
private def box26394_2_gram1_run0 : Option (Grid 12) := box26394_2_gram1_run0Rows.map Grid.ofRows
private theorem box26394_2_gram1_run0_eq : (box26394_2_gram0_left.bind (run row26394Orientation.signs 24 0x821021988297809491849084809390729281849021303210219882979184907292a332a09140a098a087908470838043)) = box26394_2_gram1_run0 := by decide +kernel

private theorem box26394_2_gram1_run : box26394_2_gram0_left.bind (run row26394Orientation.signs 24 0x821021988297809491849084809390729281849021303210219882979184907292a332a09140a098a087908470838043) = box26394_2_gram1_run0 :=
  box26394_2_gram1_run0_eq

def box26394_2_gram1 : Tree 12 := .close 24 0x821021988297809491849084809390729281849021303210219882979184907292a332a09140a098a087908470838043
private theorem box26394_2_gram1_checked : box26394_2_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box26394_2_gram1_run (by decide +kernel)

private def box26394_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram0_right.bind (run row26394Orientation.signs 32 0x829791829082904192802180829791829082904192802180829791829041928091829082904192802180829791829280218082979280829790829280829792808297908292808297908381438043))).map Grid.toRows)
private def box26394_2_gram2_run0 : Option (Grid 12) := box26394_2_gram2_run0Rows.map Grid.ofRows
private theorem box26394_2_gram2_run0_eq : (box26394_2_gram0_right.bind (run row26394Orientation.signs 32 0x829791829082904192802180829791829082904192802180829791829041928091829082904192802180829791829280218082979280829790829280829792808297908292808297908381438043)) = box26394_2_gram2_run0 := by decide +kernel

private def box26394_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram2_run0.bind (run row26394Orientation.signs 7 0x8297918290829041928021808297))).map Grid.toRows)
private def box26394_2_gram2_run32 : Option (Grid 12) := box26394_2_gram2_run32Rows.map Grid.ofRows
private theorem box26394_2_gram2_run32_eq : (box26394_2_gram2_run0.bind (run row26394Orientation.signs 7 0x8297918290829041928021808297)) = box26394_2_gram2_run32 := by decide +kernel

private theorem box26394_2_gram2_run : box26394_2_gram0_right.bind (run row26394Orientation.signs 39 0x829791829082904192802180829791829082904192802180829791829041928091829082904192802180829791829280218082979280829790829280829792808297908292808297908381438043) = box26394_2_gram2_run32 :=
  run_from_eq row26394Orientation.signs 32 7 0x829791829082904192802180829791829082904192802180829791829041928091829082904192802180829791829280218082979280829790829280829792808297908292808297908381438043 box26394_2_gram2_run0_eq (box26394_2_gram2_run32_eq)

private def box26394_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_2_gram2_run32 0 0 4 8 (137778393939116) false).map Grid.toRows)
private def box26394_2_gram2_left : Option (Grid 12) := box26394_2_gram2_leftRows.map Grid.ofRows
private theorem box26394_2_gram2_left_eq : splitChild? row26394Orientation.signs box26394_2_gram2_run32 0 0 4 8 (137778393939116) false = box26394_2_gram2_left := by decide +kernel

private def box26394_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_2_gram2_run32 0 0 4 8 (137778393939116) true).map Grid.toRows)
private def box26394_2_gram2_right : Option (Grid 12) := box26394_2_gram2_rightRows.map Grid.ofRows
private theorem box26394_2_gram2_right_eq : splitChild? row26394Orientation.signs box26394_2_gram2_run32 0 0 4 8 (137778393939116) true = box26394_2_gram2_right := by decide +kernel

private def box26394_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram2_left.bind (run row26394Orientation.signs 32 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476b17561849182b46286b176b1b481b2818271b2618621762192804280218071988297b17591829280218071988297748371838143804391829082904192802180))).map Grid.toRows)
private def box26394_2_gram3_run0 : Option (Grid 12) := box26394_2_gram3_run0Rows.map Grid.ofRows
private theorem box26394_2_gram3_run0_eq : (box26394_2_gram2_left.bind (run row26394Orientation.signs 32 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476b17561849182b46286b176b1b481b2818271b2618621762192804280218071988297b17591829280218071988297748371838143804391829082904192802180)) = box26394_2_gram3_run0 := by decide +kernel

private def box26394_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram3_run0.bind (run row26394Orientation.signs 19 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476))).map Grid.toRows)
private def box26394_2_gram3_run32 : Option (Grid 12) := box26394_2_gram3_run32Rows.map Grid.ofRows
private theorem box26394_2_gram3_run32_eq : (box26394_2_gram3_run0.bind (run row26394Orientation.signs 19 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476)) = box26394_2_gram3_run32 := by decide +kernel

private theorem box26394_2_gram3_run : box26394_2_gram2_left.bind (run row26394Orientation.signs 51 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476b17561849182b46286b176b1b481b2818271b2618621762192804280218071988297b17591829280218071988297748371838143804391829082904192802180) = box26394_2_gram3_run32 :=
  run_from_eq row26394Orientation.signs 32 19 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476b17561849182b46286b176b1b481b2818271b2618621762192804280218071988297b17591829280218071988297748371838143804391829082904192802180 box26394_2_gram3_run0_eq (box26394_2_gram3_run32_eq)

def box26394_2_gram3 : Tree 12 := .close 51 0xb17671b5b175b174617471b27182b74282b1b2818271b2618261862176214280719842b6b476b17561849182b46286b176b1b481b2818271b2618621762192804280218071988297b17591829280218071988297748371838143804391829082904192802180
private theorem box26394_2_gram3_checked : box26394_2_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box26394_2_gram3_run (by decide +kernel)

private def box26394_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_2_gram2_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_2_gram4_run0 : Option (Grid 12) := box26394_2_gram4_run0Rows.map Grid.ofRows
private theorem box26394_2_gram4_run0_eq : (box26394_2_gram2_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_2_gram4_run0 := by decide +kernel

private theorem box26394_2_gram4_run : box26394_2_gram2_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_2_gram4_run0 :=
  box26394_2_gram4_run0_eq

def box26394_2_gram4 : Tree 12 := .close 1 0x9084
private theorem box26394_2_gram4_checked : box26394_2_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box26394_2_gram4_run (by decide +kernel)

def box26394_2_gram2 : Tree 12 := .split 39 0x829791829082904192802180829791829082904192802180829791829041928091829082904192802180829791829280218082979280829790829280829792808297908292808297908381438043 4 8 (137778393939116) box26394_2_gram3 box26394_2_gram4
private theorem box26394_2_gram2_checked : box26394_2_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_2_gram2_run box26394_2_gram2_left_eq box26394_2_gram2_right_eq box26394_2_gram3_checked box26394_2_gram4_checked

def box26394_2_gram0 : Tree 12 := .split 10 0x92a38273807332107398216073a9a39884939043 4 8 (100703675825385) box26394_2_gram1 box26394_2_gram2
private theorem box26394_2_gram0_checked : box26394_2_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_2_start = true :=
  Tree.checkToFrom_split_eq box26394_2_gram0_run box26394_2_gram0_left_eq box26394_2_gram0_right_eq box26394_2_gram1_checked box26394_2_gram2_checked

def box26394_2 : CoherenceTree 12 := .box box26394_2_gram0

theorem box26394_2_checked : box26394_2.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box26394_2_gram0)
    box26394_2_start_eq box26394_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
