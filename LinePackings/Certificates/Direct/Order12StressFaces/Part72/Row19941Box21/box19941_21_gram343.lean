module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_21_gram343_run : box19941_21_gram342_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram342_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram342_left

private def box19941_21_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_left 0 0 3 11 (-80395408221482) false).map Grid.toRows)
private def box19941_21_gram343_left : Option (Grid 12) := box19941_21_gram343_leftRows.map Grid.ofRows
private theorem box19941_21_gram343_left_eq : splitChild? row19941Orientation.signs box19941_21_gram342_left 0 0 3 11 (-80395408221482) false = box19941_21_gram343_left := by decide +kernel

private def box19941_21_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram342_left 0 0 3 11 (-80395408221482) true).map Grid.toRows)
private def box19941_21_gram343_right : Option (Grid 12) := box19941_21_gram343_rightRows.map Grid.ofRows
private theorem box19941_21_gram343_right_eq : splitChild? row19941Orientation.signs box19941_21_gram342_left 0 0 3 11 (-80395408221482) true = box19941_21_gram343_right := by decide +kernel

private theorem box19941_21_gram344_run : box19941_21_gram343_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram343_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram343_left

private def box19941_21_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram343_left 0 0 4 11 (70675871172963) false).map Grid.toRows)
private def box19941_21_gram344_left : Option (Grid 12) := box19941_21_gram344_leftRows.map Grid.ofRows
private theorem box19941_21_gram344_left_eq : splitChild? row19941Orientation.signs box19941_21_gram343_left 0 0 4 11 (70675871172963) false = box19941_21_gram344_left := by decide +kernel

private def box19941_21_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram343_left 0 0 4 11 (70675871172963) true).map Grid.toRows)
private def box19941_21_gram344_right : Option (Grid 12) := box19941_21_gram344_rightRows.map Grid.ofRows
private theorem box19941_21_gram344_right_eq : splitChild? row19941Orientation.signs box19941_21_gram343_left 0 0 4 11 (70675871172963) true = box19941_21_gram344_right := by decide +kernel

private theorem box19941_21_gram345_run : box19941_21_gram344_left.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram344_left :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram344_left

private def box19941_21_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram344_left 0 0 1 11 (148686075929553) false).map Grid.toRows)
private def box19941_21_gram345_left : Option (Grid 12) := box19941_21_gram345_leftRows.map Grid.ofRows
private theorem box19941_21_gram345_left_eq : splitChild? row19941Orientation.signs box19941_21_gram344_left 0 0 1 11 (148686075929553) false = box19941_21_gram345_left := by decide +kernel

private def box19941_21_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram344_left 0 0 1 11 (148686075929553) true).map Grid.toRows)
private def box19941_21_gram345_right : Option (Grid 12) := box19941_21_gram345_rightRows.map Grid.ofRows
private theorem box19941_21_gram345_right_eq : splitChild? row19941Orientation.signs box19941_21_gram344_left 0 0 1 11 (148686075929553) true = box19941_21_gram345_right := by decide +kernel

private def box19941_21_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram345_left.bind (run row19941Orientation.signs 3 0x43b1b251b051))).map Grid.toRows)
private def box19941_21_gram346_run0 : Option (Grid 12) := box19941_21_gram346_run0Rows.map Grid.ofRows
private theorem box19941_21_gram346_run0_eq : (box19941_21_gram345_left.bind (run row19941Orientation.signs 3 0x43b1b251b051)) = box19941_21_gram346_run0 := by decide +kernel

private theorem box19941_21_gram346_run : box19941_21_gram345_left.bind (run row19941Orientation.signs 3 0x43b1b251b051) = box19941_21_gram346_run0 :=
  box19941_21_gram346_run0_eq

private def box19941_21_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram346_run0 0 0 4 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram346_left : Option (Grid 12) := box19941_21_gram346_leftRows.map Grid.ofRows
private theorem box19941_21_gram346_left_eq : splitChild? row19941Orientation.signs box19941_21_gram346_run0 0 0 4 11 (47813236682661) false = box19941_21_gram346_left := by decide +kernel

private def box19941_21_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram346_run0 0 0 4 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram346_right : Option (Grid 12) := box19941_21_gram346_rightRows.map Grid.ofRows
private theorem box19941_21_gram346_right_eq : splitChild? row19941Orientation.signs box19941_21_gram346_run0 0 0 4 11 (47813236682661) true = box19941_21_gram346_right := by decide +kernel

private def box19941_21_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram346_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1))).map Grid.toRows)
private def box19941_21_gram347_run0 : Option (Grid 12) := box19941_21_gram347_run0Rows.map Grid.ofRows
private theorem box19941_21_gram347_run0_eq : (box19941_21_gram346_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1)) = box19941_21_gram347_run0 := by decide +kernel

private theorem box19941_21_gram347_run : box19941_21_gram346_left.bind (run row19941Orientation.signs 3 0xb031b3a443b1) = box19941_21_gram347_run0 :=
  box19941_21_gram347_run0_eq

def box19941_21_gram347 : Tree 12 := .close 3 0xb031b3a443b1
private theorem box19941_21_gram347_checked : box19941_21_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram346_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram347_run (by decide +kernel)

private def box19941_21_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram346_right.bind (run row19941Orientation.signs 26 0xa653a25360526532632043ba50b4a5b360526571b3414031612043ba50b4b341a341b041a531403143baa2b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_21_gram348_run0 : Option (Grid 12) := box19941_21_gram348_run0Rows.map Grid.ofRows
private theorem box19941_21_gram348_run0_eq : (box19941_21_gram346_right.bind (run row19941Orientation.signs 26 0xa653a25360526532632043ba50b4a5b360526571b3414031612043ba50b4b341a341b041a531403143baa2b5a5b4a1b454b1b341)) = box19941_21_gram348_run0 := by decide +kernel

private theorem box19941_21_gram348_run : box19941_21_gram346_right.bind (run row19941Orientation.signs 26 0xa653a25360526532632043ba50b4a5b360526571b3414031612043ba50b4b341a341b041a531403143baa2b5a5b4a1b454b1b341) = box19941_21_gram348_run0 :=
  box19941_21_gram348_run0_eq

private def box19941_21_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram348_run0 0 0 1 11 (132543608041560) false).map Grid.toRows)
private def box19941_21_gram348_left : Option (Grid 12) := box19941_21_gram348_leftRows.map Grid.ofRows
private theorem box19941_21_gram348_left_eq : splitChild? row19941Orientation.signs box19941_21_gram348_run0 0 0 1 11 (132543608041560) false = box19941_21_gram348_left := by decide +kernel

private def box19941_21_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram348_run0 0 0 1 11 (132543608041560) true).map Grid.toRows)
private def box19941_21_gram348_right : Option (Grid 12) := box19941_21_gram348_rightRows.map Grid.ofRows
private theorem box19941_21_gram348_right_eq : splitChild? row19941Orientation.signs box19941_21_gram348_run0 0 0 1 11 (132543608041560) true = box19941_21_gram348_right := by decide +kernel

private def box19941_21_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram348_left.bind (run row19941Orientation.signs 32 0xa36263b0b630a253b632b620632060b4a5b3b2536052b341a341b04150414031b62043ba60b4b2536052b6714351b341b04150414031612043bab6a76052a63254b150b1b051b341b041b73140316320))).map Grid.toRows)
private def box19941_21_gram349_run0 : Option (Grid 12) := box19941_21_gram349_run0Rows.map Grid.ofRows
private theorem box19941_21_gram349_run0_eq : (box19941_21_gram348_left.bind (run row19941Orientation.signs 32 0xa36263b0b630a253b632b620632060b4a5b3b2536052b341a341b04150414031b62043ba60b4b2536052b6714351b341b04150414031612043bab6a76052a63254b150b1b051b341b041b73140316320)) = box19941_21_gram349_run0 := by decide +kernel

private def box19941_21_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram349_run0.bind (run row19941Orientation.signs 8 0xa36263b0b630a253b632b620632060b4))).map Grid.toRows)
private def box19941_21_gram349_run32 : Option (Grid 12) := box19941_21_gram349_run32Rows.map Grid.ofRows
private theorem box19941_21_gram349_run32_eq : (box19941_21_gram349_run0.bind (run row19941Orientation.signs 8 0xa36263b0b630a253b632b620632060b4)) = box19941_21_gram349_run32 := by decide +kernel

private theorem box19941_21_gram349_run : box19941_21_gram348_left.bind (run row19941Orientation.signs 40 0xa36263b0b630a253b632b620632060b4a5b3b2536052b341a341b04150414031b62043ba60b4b2536052b6714351b341b04150414031612043bab6a76052a63254b150b1b051b341b041b73140316320) = box19941_21_gram349_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0xa36263b0b630a253b632b620632060b4a5b3b2536052b341a341b04150414031b62043ba60b4b2536052b6714351b341b04150414031612043bab6a76052a63254b150b1b051b341b041b73140316320 box19941_21_gram349_run0_eq (box19941_21_gram349_run32_eq)

def box19941_21_gram349 : Tree 12 := .close 40 0xa36263b0b630a253b632b620632060b4a5b3b2536052b341a341b04150414031b62043ba60b4b2536052b6714351b341b04150414031612043bab6a76052a63254b150b1b051b341b041b73140316320
private theorem box19941_21_gram349_checked : box19941_21_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram348_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram349_run (by decide +kernel)

private def box19941_21_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram348_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram350_run0 : Option (Grid 12) := box19941_21_gram350_run0Rows.map Grid.ofRows
private theorem box19941_21_gram350_run0_eq : (box19941_21_gram348_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram350_run0 := by decide +kernel

private theorem box19941_21_gram350_run : box19941_21_gram348_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram350_run0 :=
  box19941_21_gram350_run0_eq

def box19941_21_gram350 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram350_checked : box19941_21_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram348_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram350_run (by decide +kernel)

def box19941_21_gram348 : Tree 12 := .split 26 0xa653a25360526532632043ba50b4a5b360526571b3414031612043ba50b4b341a341b041a531403143baa2b5a5b4a1b454b1b341 1 11 (132543608041560) box19941_21_gram349 box19941_21_gram350
private theorem box19941_21_gram348_checked : box19941_21_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram346_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram348_run box19941_21_gram348_left_eq box19941_21_gram348_right_eq box19941_21_gram349_checked box19941_21_gram350_checked

def box19941_21_gram346 : Tree 12 := .split 3 0x43b1b251b051 4 11 (47813236682661) box19941_21_gram347 box19941_21_gram348
private theorem box19941_21_gram346_checked : box19941_21_gram346.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram345_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram346_run box19941_21_gram346_left_eq box19941_21_gram346_right_eq box19941_21_gram347_checked box19941_21_gram348_checked

private def box19941_21_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram345_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram351_run0 : Option (Grid 12) := box19941_21_gram351_run0Rows.map Grid.ofRows
private theorem box19941_21_gram351_run0_eq : (box19941_21_gram345_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram351_run0 := by decide +kernel

private theorem box19941_21_gram351_run : box19941_21_gram345_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram351_run0 :=
  box19941_21_gram351_run0_eq

def box19941_21_gram351 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram351_checked : box19941_21_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram345_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram351_run (by decide +kernel)

def box19941_21_gram345 : Tree 12 := .split 0 0x0 1 11 (148686075929553) box19941_21_gram346 box19941_21_gram351
private theorem box19941_21_gram345_checked : box19941_21_gram345.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram344_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram345_run box19941_21_gram345_left_eq box19941_21_gram345_right_eq box19941_21_gram346_checked box19941_21_gram351_checked

private def box19941_21_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram344_right.bind (run row19941Orientation.signs 2 0xb251b153))).map Grid.toRows)
private def box19941_21_gram352_run0 : Option (Grid 12) := box19941_21_gram352_run0Rows.map Grid.ofRows
private theorem box19941_21_gram352_run0_eq : (box19941_21_gram344_right.bind (run row19941Orientation.signs 2 0xb251b153)) = box19941_21_gram352_run0 := by decide +kernel

private theorem box19941_21_gram352_run : box19941_21_gram344_right.bind (run row19941Orientation.signs 2 0xb251b153) = box19941_21_gram352_run0 :=
  box19941_21_gram352_run0_eq

private def box19941_21_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram352_run0 0 0 1 11 (146984002872631) false).map Grid.toRows)
private def box19941_21_gram352_left : Option (Grid 12) := box19941_21_gram352_leftRows.map Grid.ofRows
private theorem box19941_21_gram352_left_eq : splitChild? row19941Orientation.signs box19941_21_gram352_run0 0 0 1 11 (146984002872631) false = box19941_21_gram352_left := by decide +kernel

private def box19941_21_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram352_run0 0 0 1 11 (146984002872631) true).map Grid.toRows)
private def box19941_21_gram352_right : Option (Grid 12) := box19941_21_gram352_rightRows.map Grid.ofRows
private theorem box19941_21_gram352_right_eq : splitChild? row19941Orientation.signs box19941_21_gram352_run0 0 0 1 11 (146984002872631) true = box19941_21_gram352_right := by decide +kernel

private def box19941_21_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram352_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731))).map Grid.toRows)
private def box19941_21_gram353_run0 : Option (Grid 12) := box19941_21_gram353_run0Rows.map Grid.ofRows
private theorem box19941_21_gram353_run0_eq : (box19941_21_gram352_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731)) = box19941_21_gram353_run0 := by decide +kernel

private theorem box19941_21_gram353_run : box19941_21_gram352_left.bind (run row19941Orientation.signs 6 0x74baa2b5a5b454b1b051b731) = box19941_21_gram353_run0 :=
  box19941_21_gram353_run0_eq

private def box19941_21_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram353_run0 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram353_left : Option (Grid 12) := box19941_21_gram353_leftRows.map Grid.ofRows
private theorem box19941_21_gram353_left_eq : splitChild? row19941Orientation.signs box19941_21_gram353_run0 0 0 4 11 (93538505663265) false = box19941_21_gram353_left := by decide +kernel

private def box19941_21_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram353_run0 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram353_right : Option (Grid 12) := box19941_21_gram353_rightRows.map Grid.ofRows
private theorem box19941_21_gram353_right_eq : splitChild? row19941Orientation.signs box19941_21_gram353_run0 0 0 4 11 (93538505663265) true = box19941_21_gram353_right := by decide +kernel

private def box19941_21_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram353_left.bind (run row19941Orientation.signs 3 0x43bab34170b4))).map Grid.toRows)
private def box19941_21_gram354_run0 : Option (Grid 12) := box19941_21_gram354_run0Rows.map Grid.ofRows
private theorem box19941_21_gram354_run0_eq : (box19941_21_gram353_left.bind (run row19941Orientation.signs 3 0x43bab34170b4)) = box19941_21_gram354_run0 := by decide +kernel

private theorem box19941_21_gram354_run : box19941_21_gram353_left.bind (run row19941Orientation.signs 3 0x43bab34170b4) = box19941_21_gram354_run0 :=
  box19941_21_gram354_run0_eq

private def box19941_21_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram354_run0 0 0 1 11 (131692571513099) false).map Grid.toRows)
private def box19941_21_gram354_left : Option (Grid 12) := box19941_21_gram354_leftRows.map Grid.ofRows
private theorem box19941_21_gram354_left_eq : splitChild? row19941Orientation.signs box19941_21_gram354_run0 0 0 1 11 (131692571513099) false = box19941_21_gram354_left := by decide +kernel

private def box19941_21_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram354_run0 0 0 1 11 (131692571513099) true).map Grid.toRows)
private def box19941_21_gram354_right : Option (Grid 12) := box19941_21_gram354_rightRows.map Grid.ofRows
private theorem box19941_21_gram354_right_eq : splitChild? row19941Orientation.signs box19941_21_gram354_run0 0 0 1 11 (131692571513099) true = box19941_21_gram354_right := by decide +kernel

private def box19941_21_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram354_left.bind (run row19941Orientation.signs 32 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b372b381b3b253b34143ba9781b34143bab341904143ba917497816571b341a341612043ba91a4b974a97487b381b34351b34174ba43baa1b454b1b051b341b731))).map Grid.toRows)
private def box19941_21_gram355_run0 : Option (Grid 12) := box19941_21_gram355_run0Rows.map Grid.ofRows
private theorem box19941_21_gram355_run0_eq : (box19941_21_gram354_left.bind (run row19941Orientation.signs 32 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b372b381b3b253b34143ba9781b34143bab341904143ba917497816571b341a341612043ba91a4b974a97487b381b34351b34174ba43baa1b454b1b051b341b731)) = box19941_21_gram355_run0 := by decide +kernel

private def box19941_21_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram355_run0.bind (run row19941Orientation.signs 32 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b3))).map Grid.toRows)
private def box19941_21_gram355_run32 : Option (Grid 12) := box19941_21_gram355_run32Rows.map Grid.ofRows
private theorem box19941_21_gram355_run32_eq : (box19941_21_gram355_run0.bind (run row19941Orientation.signs 32 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b3)) = box19941_21_gram355_run32 := by decide +kernel

private def box19941_21_gram355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram355_run32.bind (run row19941Orientation.signs 3 0x906290819271))).map Grid.toRows)
private def box19941_21_gram355_run64 : Option (Grid 12) := box19941_21_gram355_run64Rows.map Grid.ofRows
private theorem box19941_21_gram355_run64_eq : (box19941_21_gram355_run32.bind (run row19941Orientation.signs 3 0x906290819271)) = box19941_21_gram355_run64 := by decide +kernel

private theorem box19941_21_gram355_run : box19941_21_gram354_left.bind (run row19941Orientation.signs 67 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b372b381b3b253b34143ba9781b34143bab341904143ba917497816571b341a341612043ba91a4b974a97487b381b34351b34174ba43baa1b454b1b051b341b731) = box19941_21_gram355_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b372b381b3b253b34143ba9781b34143bab341904143ba917497816571b341a341612043ba91a4b974a97487b381b34351b34174ba43baa1b454b1b051b341b731 box19941_21_gram355_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b3 box19941_21_gram355_run32_eq (box19941_21_gram355_run64_eq))

private def box19941_21_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram355_run64 0 0 4 11 (82107188418114) false).map Grid.toRows)
private def box19941_21_gram355_left : Option (Grid 12) := box19941_21_gram355_leftRows.map Grid.ofRows
private theorem box19941_21_gram355_left_eq : splitChild? row19941Orientation.signs box19941_21_gram355_run64 0 0 4 11 (82107188418114) false = box19941_21_gram355_left := by decide +kernel

private def box19941_21_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram355_run64 0 0 4 11 (82107188418114) true).map Grid.toRows)
private def box19941_21_gram355_right : Option (Grid 12) := box19941_21_gram355_rightRows.map Grid.ofRows
private theorem box19941_21_gram355_right_eq : splitChild? row19941Orientation.signs box19941_21_gram355_run64 0 0 4 11 (82107188418114) true = box19941_21_gram355_right := by decide +kernel

private def box19941_21_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram355_left.bind (run row19941Orientation.signs 20 0xa362a632a34163b0b630b62063206094a2b3b253906260524351b341b0415041403164b043ba54b1))).map Grid.toRows)
private def box19941_21_gram356_run0 : Option (Grid 12) := box19941_21_gram356_run0Rows.map Grid.ofRows
private theorem box19941_21_gram356_run0_eq : (box19941_21_gram355_left.bind (run row19941Orientation.signs 20 0xa362a632a34163b0b630b62063206094a2b3b253906260524351b341b0415041403164b043ba54b1)) = box19941_21_gram356_run0 := by decide +kernel

private theorem box19941_21_gram356_run : box19941_21_gram355_left.bind (run row19941Orientation.signs 20 0xa362a632a34163b0b630b62063206094a2b3b253906260524351b341b0415041403164b043ba54b1) = box19941_21_gram356_run0 :=
  box19941_21_gram356_run0_eq

def box19941_21_gram356 : Tree 12 := .close 20 0xa362a632a34163b0b630b62063206094a2b3b253906260524351b341b0415041403164b043ba54b1
private theorem box19941_21_gram356_checked : box19941_21_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram355_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram356_run (by decide +kernel)

private def box19941_21_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram355_right.bind (run row19941Orientation.signs 26 0x321032baa27672b4a2b3a653b253725321535362653242b1b341a34143ba65a742966375a5b475b4a1b492b3b25354b1b341b940))).map Grid.toRows)
private def box19941_21_gram357_run0 : Option (Grid 12) := box19941_21_gram357_run0Rows.map Grid.ofRows
private theorem box19941_21_gram357_run0_eq : (box19941_21_gram355_right.bind (run row19941Orientation.signs 26 0x321032baa27672b4a2b3a653b253725321535362653242b1b341a34143ba65a742966375a5b475b4a1b492b3b25354b1b341b940)) = box19941_21_gram357_run0 := by decide +kernel

private theorem box19941_21_gram357_run : box19941_21_gram355_right.bind (run row19941Orientation.signs 26 0x321032baa27672b4a2b3a653b253725321535362653242b1b341a34143ba65a742966375a5b475b4a1b492b3b25354b1b341b940) = box19941_21_gram357_run0 :=
  box19941_21_gram357_run0_eq

def box19941_21_gram357 : Tree 12 := .close 26 0x321032baa27672b4a2b3a653b253725321535362653242b1b341a34143ba65a742966375a5b475b4a1b492b3b25354b1b341b940
private theorem box19941_21_gram357_checked : box19941_21_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram355_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram357_run (by decide +kernel)

def box19941_21_gram355 : Tree 12 := .split 67 0x90629081927164b0b6a79174a65365329781b6719371632061209174a5b3b0738073605265329781b34150414031632043ba93b8917460529781b3415041403143ba917487b372b381b3b253b34143ba9781b34143bab341904143ba917497816571b341a341612043ba91a4b974a97487b381b34351b34174ba43baa1b454b1b051b341b731 4 11 (82107188418114) box19941_21_gram356 box19941_21_gram357
private theorem box19941_21_gram355_checked : box19941_21_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram354_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram355_run box19941_21_gram355_left_eq box19941_21_gram355_right_eq box19941_21_gram356_checked box19941_21_gram357_checked

private def box19941_21_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram354_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram358_run0 : Option (Grid 12) := box19941_21_gram358_run0Rows.map Grid.ofRows
private theorem box19941_21_gram358_run0_eq : (box19941_21_gram354_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram358_run0 := by decide +kernel

private theorem box19941_21_gram358_run : box19941_21_gram354_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram358_run0 :=
  box19941_21_gram358_run0_eq

def box19941_21_gram358 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram358_checked : box19941_21_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram354_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram358_run (by decide +kernel)

def box19941_21_gram354 : Tree 12 := .split 3 0x43bab34170b4 1 11 (131692571513099) box19941_21_gram355 box19941_21_gram358
private theorem box19941_21_gram354_checked : box19941_21_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram353_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram354_run box19941_21_gram354_left_eq box19941_21_gram354_right_eq box19941_21_gram355_checked box19941_21_gram358_checked

private def box19941_21_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram353_right.bind (run row19941Orientation.signs 12 0xb253b341b6a791a4a974a674435174baa1b481b354b1b341))).map Grid.toRows)
private def box19941_21_gram359_run0 : Option (Grid 12) := box19941_21_gram359_run0Rows.map Grid.ofRows
private theorem box19941_21_gram359_run0_eq : (box19941_21_gram353_right.bind (run row19941Orientation.signs 12 0xb253b341b6a791a4a974a674435174baa1b481b354b1b341)) = box19941_21_gram359_run0 := by decide +kernel

private theorem box19941_21_gram359_run : box19941_21_gram353_right.bind (run row19941Orientation.signs 12 0xb253b341b6a791a4a974a674435174baa1b481b354b1b341) = box19941_21_gram359_run0 :=
  box19941_21_gram359_run0_eq

private def box19941_21_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram359_run0 0 0 1 11 (131692571513099) false).map Grid.toRows)
private def box19941_21_gram359_left : Option (Grid 12) := box19941_21_gram359_leftRows.map Grid.ofRows
private theorem box19941_21_gram359_left_eq : splitChild? row19941Orientation.signs box19941_21_gram359_run0 0 0 1 11 (131692571513099) false = box19941_21_gram359_left := by decide +kernel

private def box19941_21_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram359_run0 0 0 1 11 (131692571513099) true).map Grid.toRows)
private def box19941_21_gram359_right : Option (Grid 12) := box19941_21_gram359_rightRows.map Grid.ofRows
private theorem box19941_21_gram359_right_eq : splitChild? row19941Orientation.signs box19941_21_gram359_run0 0 0 1 11 (131692571513099) true = box19941_21_gram359_right := by decide +kernel

private def box19941_21_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram359_left.bind (run row19941Orientation.signs 32 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3b2536152653264b19781b671b741b34174ba63b8a3b7b6a7a674917487b3615364b19781b6714351b74174ba63b8b6a7a67487b365b264b154b1b671b051b741))).map Grid.toRows)
private def box19941_21_gram360_run0 : Option (Grid 12) := box19941_21_gram360_run0Rows.map Grid.ofRows
private theorem box19941_21_gram360_run0_eq : (box19941_21_gram359_left.bind (run row19941Orientation.signs 32 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3b2536152653264b19781b671b741b34174ba63b8a3b7b6a7a674917487b3615364b19781b6714351b74174ba63b8b6a7a67487b365b264b154b1b671b051b741)) = box19941_21_gram360_run0 := by decide +kernel

private def box19941_21_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram360_run0.bind (run row19941Orientation.signs 31 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3))).map Grid.toRows)
private def box19941_21_gram360_run32 : Option (Grid 12) := box19941_21_gram360_run32Rows.map Grid.ofRows
private theorem box19941_21_gram360_run32_eq : (box19941_21_gram360_run0.bind (run row19941Orientation.signs 31 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3)) = box19941_21_gram360_run32 := by decide +kernel

private theorem box19941_21_gram360_run : box19941_21_gram359_left.bind (run row19941Orientation.signs 63 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3b2536152653264b19781b671b741b34174ba63b8a3b7b6a7a674917487b3615364b19781b6714351b74174ba63b8b6a7a67487b365b264b154b1b671b051b741) = box19941_21_gram360_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3b2536152653264b19781b671b741b34174ba63b8a3b7b6a7a674917487b3615364b19781b6714351b74174ba63b8b6a7a67487b365b264b154b1b671b051b741 box19941_21_gram360_run0_eq (box19941_21_gram360_run32_eq)

def box19941_21_gram360 : Tree 12 := .close 63 0x42baa2767294a67497617261612074ba7296429661b4917460b3b63264b192b142b1b691978163b8b6a764a7b974b674a674917487b3a2b372b381b361b3b2536152653264b19781b671b741b34174ba63b8a3b7b6a7a674917487b3615364b19781b6714351b74174ba63b8b6a7a67487b365b264b154b1b671b051b741
private theorem box19941_21_gram360_checked : box19941_21_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram359_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram360_run (by decide +kernel)

private def box19941_21_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram359_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram361_run0 : Option (Grid 12) := box19941_21_gram361_run0Rows.map Grid.ofRows
private theorem box19941_21_gram361_run0_eq : (box19941_21_gram359_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram361_run0 := by decide +kernel

private theorem box19941_21_gram361_run : box19941_21_gram359_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram361_run0 :=
  box19941_21_gram361_run0_eq

def box19941_21_gram361 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram361_checked : box19941_21_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram359_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram361_run (by decide +kernel)

def box19941_21_gram359 : Tree 12 := .split 12 0xb253b341b6a791a4a974a674435174baa1b481b354b1b341 1 11 (131692571513099) box19941_21_gram360 box19941_21_gram361
private theorem box19941_21_gram359_checked : box19941_21_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram353_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram359_run box19941_21_gram359_left_eq box19941_21_gram359_right_eq box19941_21_gram360_checked box19941_21_gram361_checked

def box19941_21_gram353 : Tree 12 := .split 6 0x74baa2b5a5b454b1b051b731 4 11 (93538505663265) box19941_21_gram354 box19941_21_gram359
private theorem box19941_21_gram353_checked : box19941_21_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram352_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram353_run box19941_21_gram353_left_eq box19941_21_gram353_right_eq box19941_21_gram354_checked box19941_21_gram359_checked

private def box19941_21_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram352_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram362_run0 : Option (Grid 12) := box19941_21_gram362_run0Rows.map Grid.ofRows
private theorem box19941_21_gram362_run0_eq : (box19941_21_gram352_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram362_run0 := by decide +kernel

private theorem box19941_21_gram362_run : box19941_21_gram352_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram362_run0 :=
  box19941_21_gram362_run0_eq

def box19941_21_gram362 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram362_checked : box19941_21_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram352_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram362_run (by decide +kernel)

def box19941_21_gram352 : Tree 12 := .split 2 0xb251b153 1 11 (146984002872631) box19941_21_gram353 box19941_21_gram362
private theorem box19941_21_gram352_checked : box19941_21_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram344_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram352_run box19941_21_gram352_left_eq box19941_21_gram352_right_eq box19941_21_gram353_checked box19941_21_gram362_checked

def box19941_21_gram344 : Tree 12 := .split 0 0x0 4 11 (70675871172963) box19941_21_gram345 box19941_21_gram352
private theorem box19941_21_gram344_checked : box19941_21_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram343_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram344_run box19941_21_gram344_left_eq box19941_21_gram344_right_eq box19941_21_gram345_checked box19941_21_gram352_checked

private def box19941_21_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram343_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_21_gram363_run0 : Option (Grid 12) := box19941_21_gram363_run0Rows.map Grid.ofRows
private theorem box19941_21_gram363_run0_eq : (box19941_21_gram343_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_21_gram363_run0 := by decide +kernel

private theorem box19941_21_gram363_run : box19941_21_gram343_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_21_gram363_run0 :=
  box19941_21_gram363_run0_eq

private def box19941_21_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram363_run0 0 0 1 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram363_left : Option (Grid 12) := box19941_21_gram363_leftRows.map Grid.ofRows
private theorem box19941_21_gram363_left_eq : splitChild? row19941Orientation.signs box19941_21_gram363_run0 0 0 1 11 (162126409134170) false = box19941_21_gram363_left := by decide +kernel

private def box19941_21_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram363_run0 0 0 1 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram363_right : Option (Grid 12) := box19941_21_gram363_rightRows.map Grid.ofRows
private theorem box19941_21_gram363_right_eq : splitChild? row19941Orientation.signs box19941_21_gram363_run0 0 0 1 11 (162126409134170) true = box19941_21_gram363_right := by decide +kernel

private def box19941_21_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram363_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721))).map Grid.toRows)
private def box19941_21_gram364_run0 : Option (Grid 12) := box19941_21_gram364_run0Rows.map Grid.ofRows
private theorem box19941_21_gram364_run0_eq : (box19941_21_gram363_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721)) = box19941_21_gram364_run0 := by decide +kernel

private theorem box19941_21_gram364_run : box19941_21_gram363_left.bind (run row19941Orientation.signs 4 0x708181b0b051b721) = box19941_21_gram364_run0 :=
  box19941_21_gram364_run0_eq

private def box19941_21_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram364_run0 0 0 4 11 (70675871172963) false).map Grid.toRows)
private def box19941_21_gram364_left : Option (Grid 12) := box19941_21_gram364_leftRows.map Grid.ofRows
private theorem box19941_21_gram364_left_eq : splitChild? row19941Orientation.signs box19941_21_gram364_run0 0 0 4 11 (70675871172963) false = box19941_21_gram364_left := by decide +kernel

private def box19941_21_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram364_run0 0 0 4 11 (70675871172963) true).map Grid.toRows)
private def box19941_21_gram364_right : Option (Grid 12) := box19941_21_gram364_rightRows.map Grid.ofRows
private theorem box19941_21_gram364_right_eq : splitChild? row19941Orientation.signs box19941_21_gram364_run0 0 0 4 11 (70675871172963) true = box19941_21_gram364_right := by decide +kernel

private def box19941_21_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram364_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a35150416520632075ba54baa5b3b7a36052a53250b4b754b35454b3a2b3a2437541a341b041a53174314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_21_gram365_run0 : Option (Grid 12) := box19941_21_gram365_run0Rows.map Grid.ofRows
private theorem box19941_21_gram365_run0_eq : (box19941_21_gram364_left.bind (run row19941Orientation.signs 32 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a35150416520632075ba54baa5b3b7a36052a53250b4b754b35454b3a2b3a2437541a341b041a53174314231403143ba43b5a1b454b1)) = box19941_21_gram365_run0 := by decide +kernel

private def box19941_21_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram365_run0.bind (run row19941Orientation.signs 7 0x536263525341632054ba43ba65a7))).map Grid.toRows)
private def box19941_21_gram365_run32 : Option (Grid 12) := box19941_21_gram365_run32Rows.map Grid.ofRows
private theorem box19941_21_gram365_run32_eq : (box19941_21_gram365_run0.bind (run row19941Orientation.signs 7 0x536263525341632054ba43ba65a7)) = box19941_21_gram365_run32 := by decide +kernel

private theorem box19941_21_gram365_run : box19941_21_gram364_left.bind (run row19941Orientation.signs 39 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a35150416520632075ba54baa5b3b7a36052a53250b4b754b35454b3a2b3a2437541a341b041a53174314231403143ba43b5a1b454b1) = box19941_21_gram365_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a35150416520632075ba54baa5b3b7a36052a53250b4b754b35454b3a2b3a2437541a341b041a53174314231403143ba43b5a1b454b1 box19941_21_gram365_run0_eq (box19941_21_gram365_run32_eq)

def box19941_21_gram365 : Tree 12 := .close 39 0x536263525341632054ba43ba65a7b4a5a5b3a65360526532a35150416520632075ba54baa5b3b7a36052a53250b4b754b35454b3a2b3a2437541a341b041a53174314231403143ba43b5a1b454b1
private theorem box19941_21_gram365_checked : box19941_21_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram364_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram365_run (by decide +kernel)

private def box19941_21_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram364_right.bind (run row19941Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box19941_21_gram366_run0 : Option (Grid 12) := box19941_21_gram366_run0Rows.map Grid.ofRows
private theorem box19941_21_gram366_run0_eq : (box19941_21_gram364_right.bind (run row19941Orientation.signs 1 0xa2b5)) = box19941_21_gram366_run0 := by decide +kernel

private theorem box19941_21_gram366_run : box19941_21_gram364_right.bind (run row19941Orientation.signs 1 0xa2b5) = box19941_21_gram366_run0 :=
  box19941_21_gram366_run0_eq

private def box19941_21_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram366_run0 0 0 3 11 (-52673005206921) false).map Grid.toRows)
private def box19941_21_gram366_left : Option (Grid 12) := box19941_21_gram366_leftRows.map Grid.ofRows
private theorem box19941_21_gram366_left_eq : splitChild? row19941Orientation.signs box19941_21_gram366_run0 0 0 3 11 (-52673005206921) false = box19941_21_gram366_left := by decide +kernel

private def box19941_21_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram366_run0 0 0 3 11 (-52673005206921) true).map Grid.toRows)
private def box19941_21_gram366_right : Option (Grid 12) := box19941_21_gram366_rightRows.map Grid.ofRows
private theorem box19941_21_gram366_right_eq : splitChild? row19941Orientation.signs box19941_21_gram366_run0 0 0 3 11 (-52673005206921) true = box19941_21_gram366_right := by decide +kernel

private def box19941_21_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram366_left.bind (run row19941Orientation.signs 2 0xb253b731))).map Grid.toRows)
private def box19941_21_gram367_run0 : Option (Grid 12) := box19941_21_gram367_run0Rows.map Grid.ofRows
private theorem box19941_21_gram367_run0_eq : (box19941_21_gram366_left.bind (run row19941Orientation.signs 2 0xb253b731)) = box19941_21_gram367_run0 := by decide +kernel

private theorem box19941_21_gram367_run : box19941_21_gram366_left.bind (run row19941Orientation.signs 2 0xb253b731) = box19941_21_gram367_run0 :=
  box19941_21_gram367_run0_eq

private def box19941_21_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram367_run0 0 0 4 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram367_left : Option (Grid 12) := box19941_21_gram367_leftRows.map Grid.ofRows
private theorem box19941_21_gram367_left_eq : splitChild? row19941Orientation.signs box19941_21_gram367_run0 0 0 4 11 (93538505663265) false = box19941_21_gram367_left := by decide +kernel

private def box19941_21_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram367_run0 0 0 4 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram367_right : Option (Grid 12) := box19941_21_gram367_rightRows.map Grid.ofRows
private theorem box19941_21_gram367_right_eq : splitChild? row19941Orientation.signs box19941_21_gram367_run0 0 0 4 11 (93538505663265) true = box19941_21_gram367_right := by decide +kernel

private def box19941_21_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram367_left.bind (run row19941Orientation.signs 20 0x75ba74a5a5b3a35175bab754a5b3a351403174a5a5b343517541a341743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram368_run0 : Option (Grid 12) := box19941_21_gram368_run0Rows.map Grid.ofRows
private theorem box19941_21_gram368_run0_eq : (box19941_21_gram367_left.bind (run row19941Orientation.signs 20 0x75ba74a5a5b3a35175bab754a5b3a351403174a5a5b343517541a341743043ba43b5a5b4a1b454b1)) = box19941_21_gram368_run0 := by decide +kernel

private theorem box19941_21_gram368_run : box19941_21_gram367_left.bind (run row19941Orientation.signs 20 0x75ba74a5a5b3a35175bab754a5b3a351403174a5a5b343517541a341743043ba43b5a5b4a1b454b1) = box19941_21_gram368_run0 :=
  box19941_21_gram368_run0_eq

private def box19941_21_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram368_run0 0 0 1 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram368_left : Option (Grid 12) := box19941_21_gram368_leftRows.map Grid.ofRows
private theorem box19941_21_gram368_left_eq : splitChild? row19941Orientation.signs box19941_21_gram368_run0 0 0 1 11 (139263774643868) false = box19941_21_gram368_left := by decide +kernel

private def box19941_21_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram368_run0 0 0 1 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram368_right : Option (Grid 12) := box19941_21_gram368_rightRows.map Grid.ofRows
private theorem box19941_21_gram368_right_eq : splitChild? row19941Orientation.signs box19941_21_gram368_run0 0 0 1 11 (139263774643868) true = box19941_21_gram368_right := by decide +kernel

private def box19941_21_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram368_left.bind (run row19941Orientation.signs 32 0x536263526320321065a775b4a5b3a6532153536260526532632074ba65a775b4a65360526532657150414031b7306320612074ba70b4b75460524351b0415041403143b074a575b4b75454b1b051))).map Grid.toRows)
private def box19941_21_gram369_run0 : Option (Grid 12) := box19941_21_gram369_run0Rows.map Grid.ofRows
private theorem box19941_21_gram369_run0_eq : (box19941_21_gram368_left.bind (run row19941Orientation.signs 32 0x536263526320321065a775b4a5b3a6532153536260526532632074ba65a775b4a65360526532657150414031b7306320612074ba70b4b75460524351b0415041403143b074a575b4b75454b1b051)) = box19941_21_gram369_run0 := by decide +kernel

private def box19941_21_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram369_run0.bind (run row19941Orientation.signs 7 0x536263526320321065a775b4a5b3))).map Grid.toRows)
private def box19941_21_gram369_run32 : Option (Grid 12) := box19941_21_gram369_run32Rows.map Grid.ofRows
private theorem box19941_21_gram369_run32_eq : (box19941_21_gram369_run0.bind (run row19941Orientation.signs 7 0x536263526320321065a775b4a5b3)) = box19941_21_gram369_run32 := by decide +kernel

private theorem box19941_21_gram369_run : box19941_21_gram368_left.bind (run row19941Orientation.signs 39 0x536263526320321065a775b4a5b3a6532153536260526532632074ba65a775b4a65360526532657150414031b7306320612074ba70b4b75460524351b0415041403143b074a575b4b75454b1b051) = box19941_21_gram369_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x536263526320321065a775b4a5b3a6532153536260526532632074ba65a775b4a65360526532657150414031b7306320612074ba70b4b75460524351b0415041403143b074a575b4b75454b1b051 box19941_21_gram369_run0_eq (box19941_21_gram369_run32_eq)

def box19941_21_gram369 : Tree 12 := .close 39 0x536263526320321065a775b4a5b3a6532153536260526532632074ba65a775b4a65360526532657150414031b7306320612074ba70b4b75460524351b0415041403143b074a575b4b75454b1b051
private theorem box19941_21_gram369_checked : box19941_21_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram369_run (by decide +kernel)

private def box19941_21_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram368_right.bind (run row19941Orientation.signs 32 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b341b0415041403143b0612043ba74a5a5b475b4a1b4a5b381b3605254b150b1b051b341b041b731))).map Grid.toRows)
private def box19941_21_gram370_run0 : Option (Grid 12) := box19941_21_gram370_run0Rows.map Grid.ofRows
private theorem box19941_21_gram370_run0_eq : (box19941_21_gram368_right.bind (run row19941Orientation.signs 32 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b341b0415041403143b0612043ba74a5a5b475b4a1b4a5b381b3605254b150b1b051b341b041b731)) = box19941_21_gram370_run0 := by decide +kernel

private def box19941_21_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram370_run0.bind (run row19941Orientation.signs 6 0x653263b0b630b62063b8b6a7))).map Grid.toRows)
private def box19941_21_gram370_run32 : Option (Grid 12) := box19941_21_gram370_run32Rows.map Grid.ofRows
private theorem box19941_21_gram370_run32_eq : (box19941_21_gram370_run0.bind (run row19941Orientation.signs 6 0x653263b0b630b62063b8b6a7)) = box19941_21_gram370_run32 := by decide +kernel

private theorem box19941_21_gram370_run : box19941_21_gram368_right.bind (run row19941Orientation.signs 38 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b341b0415041403143b0612043ba74a5a5b475b4a1b4a5b381b3605254b150b1b051b341b041b731) = box19941_21_gram370_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b341b0415041403143b0612043ba74a5a5b475b4a1b4a5b381b3605254b150b1b051b341b041b731 box19941_21_gram370_run0_eq (box19941_21_gram370_run32_eq)

def box19941_21_gram370 : Tree 12 := .close 38 0x653263b0b630b62063b8b6a765a7a67575b4b754a5b3b7a3a653b253605265326381a351b341b0415041403143b0612043ba74a5a5b475b4a1b4a5b381b3605254b150b1b051b341b041b731
private theorem box19941_21_gram370_checked : box19941_21_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram370_run (by decide +kernel)

def box19941_21_gram368 : Tree 12 := .split 20 0x75ba74a5a5b3a35175bab754a5b3a351403174a5a5b343517541a341743043ba43b5a5b4a1b454b1 1 11 (139263774643868) box19941_21_gram369 box19941_21_gram370
private theorem box19941_21_gram368_checked : box19941_21_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram367_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram368_run box19941_21_gram368_left_eq box19941_21_gram368_right_eq box19941_21_gram369_checked box19941_21_gram370_checked

private def box19941_21_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram367_right.bind (run row19941Orientation.signs 10 0xa5b3a3514351754174ba43baa9b4a5b4a1b454b1))).map Grid.toRows)
private def box19941_21_gram371_run0 : Option (Grid 12) := box19941_21_gram371_run0Rows.map Grid.ofRows
private theorem box19941_21_gram371_run0_eq : (box19941_21_gram367_right.bind (run row19941Orientation.signs 10 0xa5b3a3514351754174ba43baa9b4a5b4a1b454b1)) = box19941_21_gram371_run0 := by decide +kernel

private theorem box19941_21_gram371_run : box19941_21_gram367_right.bind (run row19941Orientation.signs 10 0xa5b3a3514351754174ba43baa9b4a5b4a1b454b1) = box19941_21_gram371_run0 :=
  box19941_21_gram371_run0_eq

private def box19941_21_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram371_run0 0 0 1 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram371_left : Option (Grid 12) := box19941_21_gram371_leftRows.map Grid.ofRows
private theorem box19941_21_gram371_left_eq : splitChild? row19941Orientation.signs box19941_21_gram371_run0 0 0 1 11 (139263774643868) false = box19941_21_gram371_left := by decide +kernel

private def box19941_21_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram371_run0 0 0 1 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram371_right : Option (Grid 12) := box19941_21_gram371_rightRows.map Grid.ofRows
private theorem box19941_21_gram371_right_eq : splitChild? row19941Orientation.signs box19941_21_gram371_run0 0 0 1 11 (139263774643868) true = box19941_21_gram371_right := by decide +kernel

private def box19941_21_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram371_left.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4b974917487b39783b74174ba93b891a4b974a97487b3a5b3b74174bab74174ba4031b73070b4b75443517541403143b074baa1b4b754a35454b142b1b051b731))).map Grid.toRows)
private def box19941_21_gram372_run0 : Option (Grid 12) := box19941_21_gram372_run0Rows.map Grid.ofRows
private theorem box19941_21_gram372_run0_eq : (box19941_21_gram371_left.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4b974917487b39783b74174ba93b891a4b974a97487b3a5b3b74174bab74174ba4031b73070b4b75443517541403143b074baa1b4b754a35454b142b1b051b731)) = box19941_21_gram372_run0 := by decide +kernel

private def box19941_21_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram372_run0.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4))).map Grid.toRows)
private def box19941_21_gram372_run32 : Option (Grid 12) := box19941_21_gram372_run32Rows.map Grid.ofRows
private theorem box19941_21_gram372_run32_eq : (box19941_21_gram372_run0.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4)) = box19941_21_gram372_run32 := by decide +kernel

private def box19941_21_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram372_run32.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b974))).map Grid.toRows)
private def box19941_21_gram372_run64 : Option (Grid 12) := box19941_21_gram372_run64Rows.map Grid.ofRows
private theorem box19941_21_gram372_run64_eq : (box19941_21_gram372_run32.bind (run row19941Orientation.signs 32 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b974)) = box19941_21_gram372_run64 := by decide +kernel

private def box19941_21_gram372_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram372_run64.bind (run row19941Orientation.signs 4 0x21baa2767294a2b3))).map Grid.toRows)
private def box19941_21_gram372_run96 : Option (Grid 12) := box19941_21_gram372_run96Rows.map Grid.ofRows
private theorem box19941_21_gram372_run96_eq : (box19941_21_gram372_run64.bind (run row19941Orientation.signs 4 0x21baa2767294a2b3)) = box19941_21_gram372_run96 := by decide +kernel

private theorem box19941_21_gram372_run : box19941_21_gram371_left.bind (run row19941Orientation.signs 100 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4b974917487b39783b74174ba93b891a4b974a97487b3a5b3b74174bab74174ba4031b73070b4b75443517541403143b074baa1b4b754a35454b142b1b051b731) = box19941_21_gram372_run96 :=
  run_from_eq row19941Orientation.signs 32 68 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4b974917487b39783b74174ba93b891a4b974a97487b3a5b3b74174bab74174ba4031b73070b4b75443517541403143b074baa1b4b754a35454b142b1b051b731 box19941_21_gram372_run0_eq (run_from_eq row19941Orientation.signs 32 36 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4 box19941_21_gram372_run32_eq (run_from_eq row19941Orientation.signs 32 4 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b974 box19941_21_gram372_run64_eq (box19941_21_gram372_run96_eq)))

def box19941_21_gram372 : Tree 12 := .close 100 0x21baa2767294a2b3b2535362a6326391974074ba93b865a7a29672964296a37575b47094b974a5b3a2b39783a65390b26152653264b16391b74192b074ba93b8b6a7a37575b4b97491749074a5b39783a653615390b29062615265326391b74174ba93b8a37575b4b974917487b3a5b392b3978365b29081b6719371b741904174ba93b8a37575b4b974917487b39783b74174ba93b891a4b974a97487b3a5b3b74174bab74174ba4031b73070b4b75443517541403143b074baa1b4b754a35454b142b1b051b731
private theorem box19941_21_gram372_checked : box19941_21_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram371_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram372_run (by decide +kernel)

private def box19941_21_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram371_right.bind (run row19941Orientation.signs 26 0x53626352638132b065a775b4a5b36183a653b253615265326381b081a351b34174ba43baa1b4a5b381b354b1a351b051b341b731))).map Grid.toRows)
private def box19941_21_gram373_run0 : Option (Grid 12) := box19941_21_gram373_run0Rows.map Grid.ofRows
private theorem box19941_21_gram373_run0_eq : (box19941_21_gram371_right.bind (run row19941Orientation.signs 26 0x53626352638132b065a775b4a5b36183a653b253615265326381b081a351b34174ba43baa1b4a5b381b354b1a351b051b341b731)) = box19941_21_gram373_run0 := by decide +kernel

private theorem box19941_21_gram373_run : box19941_21_gram371_right.bind (run row19941Orientation.signs 26 0x53626352638132b065a775b4a5b36183a653b253615265326381b081a351b34174ba43baa1b4a5b381b354b1a351b051b341b731) = box19941_21_gram373_run0 :=
  box19941_21_gram373_run0_eq

def box19941_21_gram373 : Tree 12 := .close 26 0x53626352638132b065a775b4a5b36183a653b253615265326381b081a351b34174ba43baa1b4a5b381b354b1a351b051b341b731
private theorem box19941_21_gram373_checked : box19941_21_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram371_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram373_run (by decide +kernel)

def box19941_21_gram371 : Tree 12 := .split 10 0xa5b3a3514351754174ba43baa9b4a5b4a1b454b1 1 11 (139263774643868) box19941_21_gram372 box19941_21_gram373
private theorem box19941_21_gram371_checked : box19941_21_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram367_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram371_run box19941_21_gram371_left_eq box19941_21_gram371_right_eq box19941_21_gram372_checked box19941_21_gram373_checked

def box19941_21_gram367 : Tree 12 := .split 2 0xb253b731 4 11 (93538505663265) box19941_21_gram368 box19941_21_gram371
private theorem box19941_21_gram367_checked : box19941_21_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram366_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram367_run box19941_21_gram367_left_eq box19941_21_gram367_right_eq box19941_21_gram368_checked box19941_21_gram371_checked

private def box19941_21_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram366_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_21_gram374_run0 : Option (Grid 12) := box19941_21_gram374_run0Rows.map Grid.ofRows
private theorem box19941_21_gram374_run0_eq : (box19941_21_gram366_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_21_gram374_run0 := by decide +kernel

private theorem box19941_21_gram374_run : box19941_21_gram366_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_21_gram374_run0 :=
  box19941_21_gram374_run0_eq

def box19941_21_gram374 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_21_gram374_checked : box19941_21_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram366_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram374_run (by decide +kernel)

def box19941_21_gram366 : Tree 12 := .split 1 0xa2b5 3 11 (-52673005206921) box19941_21_gram367 box19941_21_gram374
private theorem box19941_21_gram366_checked : box19941_21_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram366_run box19941_21_gram366_left_eq box19941_21_gram366_right_eq box19941_21_gram367_checked box19941_21_gram374_checked

def box19941_21_gram364 : Tree 12 := .split 4 0x708181b0b051b721 4 11 (70675871172963) box19941_21_gram365 box19941_21_gram366
private theorem box19941_21_gram364_checked : box19941_21_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram363_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram364_run box19941_21_gram364_left_eq box19941_21_gram364_right_eq box19941_21_gram365_checked box19941_21_gram366_checked

private def box19941_21_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram363_right.bind (run row19941Orientation.signs 32 0x63ba63b8b386a653b6326381a351b310a5b3b6526152a53265326381a2b3615265326381b051a341b1306183615265326381b0814351a2b5a5b4a1b481b3b25354b1b451b351b051))).map Grid.toRows)
private def box19941_21_gram375_run0 : Option (Grid 12) := box19941_21_gram375_run0Rows.map Grid.ofRows
private theorem box19941_21_gram375_run0_eq : (box19941_21_gram363_right.bind (run row19941Orientation.signs 32 0x63ba63b8b386a653b6326381a351b310a5b3b6526152a53265326381a2b3615265326381b051a341b1306183615265326381b0814351a2b5a5b4a1b481b3b25354b1b451b351b051)) = box19941_21_gram375_run0 := by decide +kernel

private def box19941_21_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram375_run0.bind (run row19941Orientation.signs 4 0x63ba63b8b386a653))).map Grid.toRows)
private def box19941_21_gram375_run32 : Option (Grid 12) := box19941_21_gram375_run32Rows.map Grid.ofRows
private theorem box19941_21_gram375_run32_eq : (box19941_21_gram375_run0.bind (run row19941Orientation.signs 4 0x63ba63b8b386a653)) = box19941_21_gram375_run32 := by decide +kernel

private theorem box19941_21_gram375_run : box19941_21_gram363_right.bind (run row19941Orientation.signs 36 0x63ba63b8b386a653b6326381a351b310a5b3b6526152a53265326381a2b3615265326381b051a341b1306183615265326381b0814351a2b5a5b4a1b481b3b25354b1b451b351b051) = box19941_21_gram375_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x63ba63b8b386a653b6326381a351b310a5b3b6526152a53265326381a2b3615265326381b051a341b1306183615265326381b0814351a2b5a5b4a1b481b3b25354b1b451b351b051 box19941_21_gram375_run0_eq (box19941_21_gram375_run32_eq)

def box19941_21_gram375 : Tree 12 := .close 36 0x63ba63b8b386a653b6326381a351b310a5b3b6526152a53265326381a2b3615265326381b051a341b1306183615265326381b0814351a2b5a5b4a1b481b3b25354b1b451b351b051
private theorem box19941_21_gram375_checked : box19941_21_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram363_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram375_run (by decide +kernel)

def box19941_21_gram363 : Tree 12 := .split 2 0xb083b253 1 11 (162126409134170) box19941_21_gram364 box19941_21_gram375
private theorem box19941_21_gram363_checked : box19941_21_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram343_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram363_run box19941_21_gram363_left_eq box19941_21_gram363_right_eq box19941_21_gram364_checked box19941_21_gram375_checked

def box19941_21_gram343 : Tree 12 := .split 0 0x0 3 11 (-80395408221482) box19941_21_gram344 box19941_21_gram363
theorem box19941_21_gram343_checked : box19941_21_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram342_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram343_run box19941_21_gram343_left_eq box19941_21_gram343_right_eq box19941_21_gram344_checked box19941_21_gram363_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
