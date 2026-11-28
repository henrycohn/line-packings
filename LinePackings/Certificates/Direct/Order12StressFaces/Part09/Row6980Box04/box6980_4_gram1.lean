module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box04.Bounds

/-! # Gram checks for row 6980 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram0_left.bind (run row6980Orientation.signs 8 0x86735371762121303210518353713261213032103261))).map Grid.toRows)
private def box6980_4_gram1_run0 : Option (Grid 12) := box6980_4_gram1_run0Rows.map Grid.ofRows
private theorem box6980_4_gram1_run0_eq : (box6980_4_gram0_left.bind (run row6980Orientation.signs 8 0x86735371762121303210518353713261213032103261)) = box6980_4_gram1_run0 := by decide +kernel

private def box6980_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram1_run0.bind (run row6980Orientation.signs 3 0x867353717621))).map Grid.toRows)
private def box6980_4_gram1_run8 : Option (Grid 12) := box6980_4_gram1_run8Rows.map Grid.ofRows
private theorem box6980_4_gram1_run8_eq : (box6980_4_gram1_run0.bind (run row6980Orientation.signs 3 0x867353717621)) = box6980_4_gram1_run8 := by decide +kernel

private theorem box6980_4_gram1_run : box6980_4_gram0_left.bind (run row6980Orientation.signs 11 0x86735371762121303210518353713261213032103261) = box6980_4_gram1_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x86735371762121303210518353713261213032103261 box6980_4_gram1_run0_eq (box6980_4_gram1_run8_eq)

private def box6980_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram1_run8 0 0 3 4 (111770001300543) false).map Grid.toRows)
private def box6980_4_gram1_left : Option (Grid 12) := box6980_4_gram1_leftRows.map Grid.ofRows
private theorem box6980_4_gram1_left_eq : splitChild? row6980Orientation.signs box6980_4_gram1_run8 0 0 3 4 (111770001300543) false = box6980_4_gram1_left := by decide +kernel

private def box6980_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram1_run8 0 0 3 4 (111770001300543) true).map Grid.toRows)
private def box6980_4_gram1_right : Option (Grid 12) := box6980_4_gram1_rightRows.map Grid.ofRows
private theorem box6980_4_gram1_right_eq : splitChild? row6980Orientation.signs box6980_4_gram1_run8 0 0 3 4 (111770001300543) true = box6980_4_gram1_right := by decide +kernel

private theorem box6980_4_gram2_run : box6980_4_gram1_left.bind (run row6980Orientation.signs 0 0x0) = box6980_4_gram1_left :=
  run_from_zero row6980Orientation.signs 0 box6980_4_gram1_left

private def box6980_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram1_left 0 0 3 5 (-127298051615278) false).map Grid.toRows)
private def box6980_4_gram2_left : Option (Grid 12) := box6980_4_gram2_leftRows.map Grid.ofRows
private theorem box6980_4_gram2_left_eq : splitChild? row6980Orientation.signs box6980_4_gram1_left 0 0 3 5 (-127298051615278) false = box6980_4_gram2_left := by decide +kernel

private def box6980_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_4_gram1_left 0 0 3 5 (-127298051615278) true).map Grid.toRows)
private def box6980_4_gram2_right : Option (Grid 12) := box6980_4_gram2_rightRows.map Grid.ofRows
private theorem box6980_4_gram2_right_eq : splitChild? row6980Orientation.signs box6980_4_gram1_left 0 0 3 5 (-127298051615278) true = box6980_4_gram2_right := by decide +kernel

private def box6980_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram2_left.bind (run row6980Orientation.signs 3 0x618565735163))).map Grid.toRows)
private def box6980_4_gram3_run0 : Option (Grid 12) := box6980_4_gram3_run0Rows.map Grid.ofRows
private theorem box6980_4_gram3_run0_eq : (box6980_4_gram2_left.bind (run row6980Orientation.signs 3 0x618565735163)) = box6980_4_gram3_run0 := by decide +kernel

private theorem box6980_4_gram3_run : box6980_4_gram2_left.bind (run row6980Orientation.signs 3 0x618565735163) = box6980_4_gram3_run0 :=
  box6980_4_gram3_run0_eq

def box6980_4_gram3 : Tree 12 := .close 3 0x618565735163
private theorem box6980_4_gram3_checked : box6980_4_gram3.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box6980_4_gram3_run (by decide +kernel)

private def box6980_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram2_right.bind (run row6980Orientation.signs 8 0x318551835381518681758673765165212170518681758673706376517251652121705186817586737063765172516521518681758673765165215186817586737651652151868175518353716521518353715183))).map Grid.toRows)
private def box6980_4_gram4_run0 : Option (Grid 12) := box6980_4_gram4_run0Rows.map Grid.ofRows
private theorem box6980_4_gram4_run0_eq : (box6980_4_gram2_right.bind (run row6980Orientation.signs 8 0x318551835381518681758673765165212170518681758673706376517251652121705186817586737063765172516521518681758673765165215186817586737651652151868175518353716521518353715183)) = box6980_4_gram4_run0 := by decide +kernel

private def box6980_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram4_run0.bind (run row6980Orientation.signs 8 0x3185518353815186817586737651652121705186817586737063765172516521217051868175867370637651725165215186817586737651652151868175867376516521))).map Grid.toRows)
private def box6980_4_gram4_run8 : Option (Grid 12) := box6980_4_gram4_run8Rows.map Grid.ofRows
private theorem box6980_4_gram4_run8_eq : (box6980_4_gram4_run0.bind (run row6980Orientation.signs 8 0x3185518353815186817586737651652121705186817586737063765172516521217051868175867370637651725165215186817586737651652151868175867376516521)) = box6980_4_gram4_run8 := by decide +kernel

private def box6980_4_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram4_run8.bind (run row6980Orientation.signs 8 0x31855183538151868175867376516521217051868175867370637651725165212170518681758673706376517251652151868175))).map Grid.toRows)
private def box6980_4_gram4_run16 : Option (Grid 12) := box6980_4_gram4_run16Rows.map Grid.ofRows
private theorem box6980_4_gram4_run16_eq : (box6980_4_gram4_run8.bind (run row6980Orientation.signs 8 0x31855183538151868175867376516521217051868175867370637651725165212170518681758673706376517251652151868175)) = box6980_4_gram4_run16 := by decide +kernel

private def box6980_4_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram4_run16.bind (run row6980Orientation.signs 8 0x318551835381518681758673765165212170518681758673706376517251652121705186))).map Grid.toRows)
private def box6980_4_gram4_run24 : Option (Grid 12) := box6980_4_gram4_run24Rows.map Grid.ofRows
private theorem box6980_4_gram4_run24_eq : (box6980_4_gram4_run16.bind (run row6980Orientation.signs 8 0x318551835381518681758673765165212170518681758673706376517251652121705186)) = box6980_4_gram4_run24 := by decide +kernel

private def box6980_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram4_run24.bind (run row6980Orientation.signs 8 0x3185518353815186817586737651652121705186))).map Grid.toRows)
private def box6980_4_gram4_run32 : Option (Grid 12) := box6980_4_gram4_run32Rows.map Grid.ofRows
private theorem box6980_4_gram4_run32_eq : (box6980_4_gram4_run24.bind (run row6980Orientation.signs 8 0x3185518353815186817586737651652121705186)) = box6980_4_gram4_run32 := by decide +kernel

private def box6980_4_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram4_run32.bind (run row6980Orientation.signs 2 0x31855183))).map Grid.toRows)
private def box6980_4_gram4_run40 : Option (Grid 12) := box6980_4_gram4_run40Rows.map Grid.ofRows
private theorem box6980_4_gram4_run40_eq : (box6980_4_gram4_run32.bind (run row6980Orientation.signs 2 0x31855183)) = box6980_4_gram4_run40 := by decide +kernel

private theorem box6980_4_gram4_run : box6980_4_gram2_right.bind (run row6980Orientation.signs 42 0x318551835381518681758673765165212170518681758673706376517251652121705186817586737063765172516521518681758673765165215186817586737651652151868175518353716521518353715183) = box6980_4_gram4_run40 :=
  run_from_eq row6980Orientation.signs 8 34 0x318551835381518681758673765165212170518681758673706376517251652121705186817586737063765172516521518681758673765165215186817586737651652151868175518353716521518353715183 box6980_4_gram4_run0_eq (run_from_eq row6980Orientation.signs 8 26 0x3185518353815186817586737651652121705186817586737063765172516521217051868175867370637651725165215186817586737651652151868175867376516521 box6980_4_gram4_run8_eq (run_from_eq row6980Orientation.signs 8 18 0x31855183538151868175867376516521217051868175867370637651725165212170518681758673706376517251652151868175 box6980_4_gram4_run16_eq (run_from_eq row6980Orientation.signs 8 10 0x318551835381518681758673765165212170518681758673706376517251652121705186 box6980_4_gram4_run24_eq (run_from_eq row6980Orientation.signs 8 2 0x3185518353815186817586737651652121705186 box6980_4_gram4_run32_eq (box6980_4_gram4_run40_eq)))))

def box6980_4_gram4 : Tree 12 := .close 42 0x318551835381518681758673765165212170518681758673706376517251652121705186817586737063765172516521518681758673765165215186817586737651652151868175518353716521518353715183
private theorem box6980_4_gram4_checked : box6980_4_gram4.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram4_run (by decide +kernel)

def box6980_4_gram2 : Tree 12 := .split 0 0x0 3 5 (-127298051615278) box6980_4_gram3 box6980_4_gram4
private theorem box6980_4_gram2_checked : box6980_4_gram2.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram2_run box6980_4_gram2_left_eq box6980_4_gram2_right_eq box6980_4_gram3_checked box6980_4_gram4_checked

private def box6980_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_4_gram1_right.bind (run row6980Orientation.signs 1 0x3041))).map Grid.toRows)
private def box6980_4_gram5_run0 : Option (Grid 12) := box6980_4_gram5_run0Rows.map Grid.ofRows
private theorem box6980_4_gram5_run0_eq : (box6980_4_gram1_right.bind (run row6980Orientation.signs 1 0x3041)) = box6980_4_gram5_run0 := by decide +kernel

private theorem box6980_4_gram5_run : box6980_4_gram1_right.bind (run row6980Orientation.signs 1 0x3041) = box6980_4_gram5_run0 :=
  box6980_4_gram5_run0_eq

def box6980_4_gram5 : Tree 12 := .close 1 0x3041
private theorem box6980_4_gram5_checked : box6980_4_gram5.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box6980_4_gram5_run (by decide +kernel)

def box6980_4_gram1 : Tree 12 := .split 11 0x86735371762121303210518353713261213032103261 3 4 (111770001300543) box6980_4_gram2 box6980_4_gram5
theorem box6980_4_gram1_checked : box6980_4_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box6980_4_gram1_run box6980_4_gram1_left_eq box6980_4_gram1_right_eq box6980_4_gram2_checked box6980_4_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
