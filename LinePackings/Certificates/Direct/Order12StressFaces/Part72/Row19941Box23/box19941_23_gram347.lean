module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram347_run : box19941_23_gram215_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram215_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram215_right

private def box19941_23_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram215_right 0 0 3 11 (-71586646132274) false).map Grid.toRows)
private def box19941_23_gram347_left : Option (Grid 12) := box19941_23_gram347_leftRows.map Grid.ofRows
private theorem box19941_23_gram347_left_eq : splitChild? row19941Orientation.signs box19941_23_gram215_right 0 0 3 11 (-71586646132274) false = box19941_23_gram347_left := by decide +kernel

private def box19941_23_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram215_right 0 0 3 11 (-71586646132274) true).map Grid.toRows)
private def box19941_23_gram347_right : Option (Grid 12) := box19941_23_gram347_rightRows.map Grid.ofRows
private theorem box19941_23_gram347_right_eq : splitChild? row19941Orientation.signs box19941_23_gram215_right 0 0 3 11 (-71586646132274) true = box19941_23_gram347_right := by decide +kernel

private theorem box19941_23_gram348_run : box19941_23_gram347_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram347_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram347_left

private def box19941_23_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram347_left 0 0 4 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram348_left : Option (Grid 12) := box19941_23_gram348_leftRows.map Grid.ofRows
private theorem box19941_23_gram348_left_eq : splitChild? row19941Orientation.signs box19941_23_gram347_left 0 0 4 11 (162676291391895) false = box19941_23_gram348_left := by decide +kernel

private def box19941_23_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram347_left 0 0 4 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram348_right : Option (Grid 12) := box19941_23_gram348_rightRows.map Grid.ofRows
private theorem box19941_23_gram348_right_eq : splitChild? row19941Orientation.signs box19941_23_gram347_left 0 0 4 11 (162676291391895) true = box19941_23_gram348_right := by decide +kernel

private theorem box19941_23_gram349_run : box19941_23_gram348_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram348_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram348_left

private def box19941_23_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram348_left 0 0 1 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram349_left : Option (Grid 12) := box19941_23_gram349_leftRows.map Grid.ofRows
private theorem box19941_23_gram349_left_eq : splitChild? row19941Orientation.signs box19941_23_gram348_left 0 0 1 11 (71586646132273) false = box19941_23_gram349_left := by decide +kernel

private def box19941_23_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram348_left 0 0 1 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram349_right : Option (Grid 12) := box19941_23_gram349_rightRows.map Grid.ofRows
private theorem box19941_23_gram349_right_eq : splitChild? row19941Orientation.signs box19941_23_gram348_left 0 0 1 11 (71586646132273) true = box19941_23_gram349_right := by decide +kernel

private theorem box19941_23_gram350_run : box19941_23_gram349_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram349_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram349_left

private def box19941_23_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram349_left 0 0 1 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram350_left : Option (Grid 12) := box19941_23_gram350_leftRows.map Grid.ofRows
private theorem box19941_23_gram350_left_eq : splitChild? row19941Orientation.signs box19941_23_gram349_left 0 0 1 11 (48814234817367) false = box19941_23_gram350_left := by decide +kernel

private def box19941_23_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram349_left 0 0 1 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram350_right : Option (Grid 12) := box19941_23_gram350_rightRows.map Grid.ofRows
private theorem box19941_23_gram350_right_eq : splitChild? row19941Orientation.signs box19941_23_gram349_left 0 0 1 11 (48814234817367) true = box19941_23_gram350_right := by decide +kernel

private def box19941_23_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram350_left.bind (run row19941Orientation.signs 11 0x652043105041432143b040b1b03142b5b05254b1b251))).map Grid.toRows)
private def box19941_23_gram351_run0 : Option (Grid 12) := box19941_23_gram351_run0Rows.map Grid.ofRows
private theorem box19941_23_gram351_run0_eq : (box19941_23_gram350_left.bind (run row19941Orientation.signs 11 0x652043105041432143b040b1b03142b5b05254b1b251)) = box19941_23_gram351_run0 := by decide +kernel

private theorem box19941_23_gram351_run : box19941_23_gram350_left.bind (run row19941Orientation.signs 11 0x652043105041432143b040b1b03142b5b05254b1b251) = box19941_23_gram351_run0 :=
  box19941_23_gram351_run0_eq

private def box19941_23_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram351_run0 0 0 4 11 (139903880076989) false).map Grid.toRows)
private def box19941_23_gram351_left : Option (Grid 12) := box19941_23_gram351_leftRows.map Grid.ofRows
private theorem box19941_23_gram351_left_eq : splitChild? row19941Orientation.signs box19941_23_gram351_run0 0 0 4 11 (139903880076989) false = box19941_23_gram351_left := by decide +kernel

private def box19941_23_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram351_run0 0 0 4 11 (139903880076989) true).map Grid.toRows)
private def box19941_23_gram351_right : Option (Grid 12) := box19941_23_gram351_rightRows.map Grid.ofRows
private theorem box19941_23_gram351_right_eq : splitChild? row19941Orientation.signs box19941_23_gram351_run0 0 0 4 11 (139903880076989) true = box19941_23_gram351_right := by decide +kernel

private theorem box19941_23_gram352_run : box19941_23_gram351_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram351_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram351_left

private def box19941_23_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram351_left 0 0 3 11 (-96530951702646) false).map Grid.toRows)
private def box19941_23_gram352_left : Option (Grid 12) := box19941_23_gram352_leftRows.map Grid.ofRows
private theorem box19941_23_gram352_left_eq : splitChild? row19941Orientation.signs box19941_23_gram351_left 0 0 3 11 (-96530951702646) false = box19941_23_gram352_left := by decide +kernel

private def box19941_23_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram351_left 0 0 3 11 (-96530951702646) true).map Grid.toRows)
private def box19941_23_gram352_right : Option (Grid 12) := box19941_23_gram352_rightRows.map Grid.ofRows
private theorem box19941_23_gram352_right_eq : splitChild? row19941Orientation.signs box19941_23_gram351_left 0 0 3 11 (-96530951702646) true = box19941_23_gram352_right := by decide +kernel

private def box19941_23_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram352_left.bind (run row19941Orientation.signs 11 0x43b55362324042b554b353626532324042b554b343b1))).map Grid.toRows)
private def box19941_23_gram353_run0 : Option (Grid 12) := box19941_23_gram353_run0Rows.map Grid.ofRows
private theorem box19941_23_gram353_run0_eq : (box19941_23_gram352_left.bind (run row19941Orientation.signs 11 0x43b55362324042b554b353626532324042b554b343b1)) = box19941_23_gram353_run0 := by decide +kernel

private theorem box19941_23_gram353_run : box19941_23_gram352_left.bind (run row19941Orientation.signs 11 0x43b55362324042b554b353626532324042b554b343b1) = box19941_23_gram353_run0 :=
  box19941_23_gram353_run0_eq

def box19941_23_gram353 : Tree 12 := .close 11 0x43b55362324042b554b353626532324042b554b343b1
private theorem box19941_23_gram353_checked : box19941_23_gram353.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram352_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram353_run (by decide +kernel)

private def box19941_23_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram352_right.bind (run row19941Orientation.signs 1 0xb453))).map Grid.toRows)
private def box19941_23_gram354_run0 : Option (Grid 12) := box19941_23_gram354_run0Rows.map Grid.ofRows
private theorem box19941_23_gram354_run0_eq : (box19941_23_gram352_right.bind (run row19941Orientation.signs 1 0xb453)) = box19941_23_gram354_run0 := by decide +kernel

private theorem box19941_23_gram354_run : box19941_23_gram352_right.bind (run row19941Orientation.signs 1 0xb453) = box19941_23_gram354_run0 :=
  box19941_23_gram354_run0_eq

def box19941_23_gram354 : Tree 12 := .close 1 0xb453
private theorem box19941_23_gram354_checked : box19941_23_gram354.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram352_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram354_run (by decide +kernel)

def box19941_23_gram352 : Tree 12 := .split 0 0x0 3 11 (-96530951702646) box19941_23_gram353 box19941_23_gram354
private theorem box19941_23_gram352_checked : box19941_23_gram352.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram351_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram352_run box19941_23_gram352_left_eq box19941_23_gram352_right_eq box19941_23_gram353_checked box19941_23_gram354_checked

private def box19941_23_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram351_right.bind (run row19941Orientation.signs 11 0xb453536265323240b310431043b542b554b140b1b041))).map Grid.toRows)
private def box19941_23_gram355_run0 : Option (Grid 12) := box19941_23_gram355_run0Rows.map Grid.ofRows
private theorem box19941_23_gram355_run0_eq : (box19941_23_gram351_right.bind (run row19941Orientation.signs 11 0xb453536265323240b310431043b542b554b140b1b041)) = box19941_23_gram355_run0 := by decide +kernel

private theorem box19941_23_gram355_run : box19941_23_gram351_right.bind (run row19941Orientation.signs 11 0xb453536265323240b310431043b542b554b140b1b041) = box19941_23_gram355_run0 :=
  box19941_23_gram355_run0_eq

def box19941_23_gram355 : Tree 12 := .close 11 0xb453536265323240b310431043b542b554b140b1b041
private theorem box19941_23_gram355_checked : box19941_23_gram355.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram351_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram355_run (by decide +kernel)

def box19941_23_gram351 : Tree 12 := .split 11 0x652043105041432143b040b1b03142b5b05254b1b251 4 11 (139903880076989) box19941_23_gram352 box19941_23_gram355
private theorem box19941_23_gram351_checked : box19941_23_gram351.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram350_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram351_run box19941_23_gram351_left_eq box19941_23_gram351_right_eq box19941_23_gram352_checked box19941_23_gram355_checked

private def box19941_23_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram350_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_23_gram356_run0 : Option (Grid 12) := box19941_23_gram356_run0Rows.map Grid.ofRows
private theorem box19941_23_gram356_run0_eq : (box19941_23_gram350_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_23_gram356_run0 := by decide +kernel

private theorem box19941_23_gram356_run : box19941_23_gram350_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_23_gram356_run0 :=
  box19941_23_gram356_run0_eq

private def box19941_23_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram356_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram356_left : Option (Grid 12) := box19941_23_gram356_leftRows.map Grid.ofRows
private theorem box19941_23_gram356_left_eq : splitChild? row19941Orientation.signs box19941_23_gram356_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram356_left := by decide +kernel

private def box19941_23_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram356_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram356_right : Option (Grid 12) := box19941_23_gram356_rightRows.map Grid.ofRows
private theorem box19941_23_gram356_right_eq : splitChild? row19941Orientation.signs box19941_23_gram356_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram356_right := by decide +kernel

private def box19941_23_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram356_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_23_gram357_run0 : Option (Grid 12) := box19941_23_gram357_run0Rows.map Grid.ofRows
private theorem box19941_23_gram357_run0_eq : (box19941_23_gram356_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_23_gram357_run0 := by decide +kernel

private theorem box19941_23_gram357_run : box19941_23_gram356_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_23_gram357_run0 :=
  box19941_23_gram357_run0_eq

private def box19941_23_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram357_run0 0 0 4 11 (139903880076989) false).map Grid.toRows)
private def box19941_23_gram357_left : Option (Grid 12) := box19941_23_gram357_leftRows.map Grid.ofRows
private theorem box19941_23_gram357_left_eq : splitChild? row19941Orientation.signs box19941_23_gram357_run0 0 0 4 11 (139903880076989) false = box19941_23_gram357_left := by decide +kernel

private def box19941_23_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram357_run0 0 0 4 11 (139903880076989) true).map Grid.toRows)
private def box19941_23_gram357_right : Option (Grid 12) := box19941_23_gram357_rightRows.map Grid.ofRows
private theorem box19941_23_gram357_right_eq : splitChild? row19941Orientation.signs box19941_23_gram357_run0 0 0 4 11 (139903880076989) true = box19941_23_gram357_right := by decide +kernel

private def box19941_23_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram357_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram358_run0 : Option (Grid 12) := box19941_23_gram358_run0Rows.map Grid.ofRows
private theorem box19941_23_gram358_run0_eq : (box19941_23_gram357_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram358_run0 := by decide +kernel

private theorem box19941_23_gram358_run : box19941_23_gram357_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram358_run0 :=
  box19941_23_gram358_run0_eq

private def box19941_23_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram358_run0 0 0 1 11 (60200440474820) false).map Grid.toRows)
private def box19941_23_gram358_left : Option (Grid 12) := box19941_23_gram358_leftRows.map Grid.ofRows
private theorem box19941_23_gram358_left_eq : splitChild? row19941Orientation.signs box19941_23_gram358_run0 0 0 1 11 (60200440474820) false = box19941_23_gram358_left := by decide +kernel

private def box19941_23_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram358_run0 0 0 1 11 (60200440474820) true).map Grid.toRows)
private def box19941_23_gram358_right : Option (Grid 12) := box19941_23_gram358_rightRows.map Grid.ofRows
private theorem box19941_23_gram358_right_eq : splitChild? row19941Orientation.signs box19941_23_gram358_run0 0 0 1 11 (60200440474820) true = box19941_23_gram358_right := by decide +kernel

private def box19941_23_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram358_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731))).map Grid.toRows)
private def box19941_23_gram359_run0 : Option (Grid 12) := box19941_23_gram359_run0Rows.map Grid.ofRows
private theorem box19941_23_gram359_run0_eq : (box19941_23_gram358_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731)) = box19941_23_gram359_run0 := by decide +kernel

private theorem box19941_23_gram359_run : box19941_23_gram358_left.bind (run row19941Orientation.signs 5 0xb07370b1b7a1b051b731) = box19941_23_gram359_run0 :=
  box19941_23_gram359_run0_eq

def box19941_23_gram359 : Tree 12 := .close 5 0xb07370b1b7a1b051b731
private theorem box19941_23_gram359_checked : box19941_23_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram358_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram359_run (by decide +kernel)

private def box19941_23_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_23_gram360_run0 : Option (Grid 12) := box19941_23_gram360_run0Rows.map Grid.ofRows
private theorem box19941_23_gram360_run0_eq : (box19941_23_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731)) = box19941_23_gram360_run0 := by decide +kernel

private theorem box19941_23_gram360_run : box19941_23_gram358_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731) = box19941_23_gram360_run0 :=
  box19941_23_gram360_run0_eq

def box19941_23_gram360 : Tree 12 := .close 6 0xb7a1b74174ba71baa1b4b731
private theorem box19941_23_gram360_checked : box19941_23_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram360_run (by decide +kernel)

def box19941_23_gram358 : Tree 12 := .split 1 0xa1b4 1 11 (60200440474820) box19941_23_gram359 box19941_23_gram360
private theorem box19941_23_gram358_checked : box19941_23_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram357_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram358_run box19941_23_gram358_left_eq box19941_23_gram358_right_eq box19941_23_gram359_checked box19941_23_gram360_checked

private def box19941_23_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram357_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_23_gram361_run0 : Option (Grid 12) := box19941_23_gram361_run0Rows.map Grid.ofRows
private theorem box19941_23_gram361_run0_eq : (box19941_23_gram357_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1)) = box19941_23_gram361_run0 := by decide +kernel

private theorem box19941_23_gram361_run : box19941_23_gram357_right.bind (run row19941Orientation.signs 8 0xb47575b475b374b1b7a174baa1b454b1) = box19941_23_gram361_run0 :=
  box19941_23_gram361_run0_eq

def box19941_23_gram361 : Tree 12 := .close 8 0xb47575b475b374b1b7a174baa1b454b1
private theorem box19941_23_gram361_checked : box19941_23_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram357_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram361_run (by decide +kernel)

def box19941_23_gram357 : Tree 12 := .split 1 0xb731 4 11 (139903880076989) box19941_23_gram358 box19941_23_gram361
private theorem box19941_23_gram357_checked : box19941_23_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram356_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram357_run box19941_23_gram357_left_eq box19941_23_gram357_right_eq box19941_23_gram358_checked box19941_23_gram361_checked

private def box19941_23_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram356_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_23_gram362_run0 : Option (Grid 12) := box19941_23_gram362_run0Rows.map Grid.ofRows
private theorem box19941_23_gram362_run0_eq : (box19941_23_gram356_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_23_gram362_run0 := by decide +kernel

private theorem box19941_23_gram362_run : box19941_23_gram356_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_23_gram362_run0 :=
  box19941_23_gram362_run0_eq

def box19941_23_gram362 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_23_gram362_checked : box19941_23_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram356_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram362_run (by decide +kernel)

def box19941_23_gram356 : Tree 12 := .split 1 0xb051 3 11 (-94359057447180) box19941_23_gram357 box19941_23_gram362
private theorem box19941_23_gram356_checked : box19941_23_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram350_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram356_run box19941_23_gram356_left_eq box19941_23_gram356_right_eq box19941_23_gram357_checked box19941_23_gram362_checked

def box19941_23_gram350 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram351 box19941_23_gram356
private theorem box19941_23_gram350_checked : box19941_23_gram350.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram349_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram350_run box19941_23_gram350_left_eq box19941_23_gram350_right_eq box19941_23_gram351_checked box19941_23_gram356_checked

private theorem box19941_23_gram363_run : box19941_23_gram349_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram349_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram349_right

private def box19941_23_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram349_right 0 0 1 11 (94359057447178) false).map Grid.toRows)
private def box19941_23_gram363_left : Option (Grid 12) := box19941_23_gram363_leftRows.map Grid.ofRows
private theorem box19941_23_gram363_left_eq : splitChild? row19941Orientation.signs box19941_23_gram349_right 0 0 1 11 (94359057447178) false = box19941_23_gram363_left := by decide +kernel

private def box19941_23_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram349_right 0 0 1 11 (94359057447178) true).map Grid.toRows)
private def box19941_23_gram363_right : Option (Grid 12) := box19941_23_gram363_rightRows.map Grid.ofRows
private theorem box19941_23_gram363_right_eq : splitChild? row19941Orientation.signs box19941_23_gram349_right 0 0 1 11 (94359057447178) true = box19941_23_gram363_right := by decide +kernel

private def box19941_23_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram363_left.bind (run row19941Orientation.signs 2 0xa1b4b251))).map Grid.toRows)
private def box19941_23_gram364_run0 : Option (Grid 12) := box19941_23_gram364_run0Rows.map Grid.ofRows
private theorem box19941_23_gram364_run0_eq : (box19941_23_gram363_left.bind (run row19941Orientation.signs 2 0xa1b4b251)) = box19941_23_gram364_run0 := by decide +kernel

private theorem box19941_23_gram364_run : box19941_23_gram363_left.bind (run row19941Orientation.signs 2 0xa1b4b251) = box19941_23_gram364_run0 :=
  box19941_23_gram364_run0_eq

private def box19941_23_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram364_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram364_left : Option (Grid 12) := box19941_23_gram364_leftRows.map Grid.ofRows
private theorem box19941_23_gram364_left_eq : splitChild? row19941Orientation.signs box19941_23_gram364_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram364_left := by decide +kernel

private def box19941_23_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram364_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram364_right : Option (Grid 12) := box19941_23_gram364_rightRows.map Grid.ofRows
private theorem box19941_23_gram364_right_eq : splitChild? row19941Orientation.signs box19941_23_gram364_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram364_right := by decide +kernel

private def box19941_23_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram364_left.bind (run row19941Orientation.signs 8 0x41baa1b7b7a474b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_23_gram365_run0 : Option (Grid 12) := box19941_23_gram365_run0Rows.map Grid.ofRows
private theorem box19941_23_gram365_run0_eq : (box19941_23_gram364_left.bind (run row19941Orientation.signs 8 0x41baa1b7b7a474b1b7a1b74174bab731)) = box19941_23_gram365_run0 := by decide +kernel

private theorem box19941_23_gram365_run : box19941_23_gram364_left.bind (run row19941Orientation.signs 8 0x41baa1b7b7a474b1b7a1b74174bab731) = box19941_23_gram365_run0 :=
  box19941_23_gram365_run0_eq

def box19941_23_gram365 : Tree 12 := .close 8 0x41baa1b7b7a474b1b7a1b74174bab731
private theorem box19941_23_gram365_checked : box19941_23_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram364_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram365_run (by decide +kernel)

private def box19941_23_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram364_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1))).map Grid.toRows)
private def box19941_23_gram366_run0 : Option (Grid 12) := box19941_23_gram366_run0Rows.map Grid.ofRows
private theorem box19941_23_gram366_run0_eq : (box19941_23_gram364_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1)) = box19941_23_gram366_run0 := by decide +kernel

private theorem box19941_23_gram366_run : box19941_23_gram364_right.bind (run row19941Orientation.signs 6 0xb2312130321021b5b25353b1) = box19941_23_gram366_run0 :=
  box19941_23_gram366_run0_eq

def box19941_23_gram366 : Tree 12 := .close 6 0xb2312130321021b5b25353b1
private theorem box19941_23_gram366_checked : box19941_23_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram364_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram366_run (by decide +kernel)

def box19941_23_gram364 : Tree 12 := .split 2 0xa1b4b251 3 11 (-94359057447180) box19941_23_gram365 box19941_23_gram366
private theorem box19941_23_gram364_checked : box19941_23_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram363_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram364_run box19941_23_gram364_left_eq box19941_23_gram364_right_eq box19941_23_gram365_checked box19941_23_gram366_checked

private def box19941_23_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram363_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196a6749074b0739062615265326391708164719271904181b961b993b8b6a7b7a46194b974a6749174b671b74174ba64a797b4b7a471a4b74174bab74174bab74174baa1b4b051b731))).map Grid.toRows)
private def box19941_23_gram367_run0 : Option (Grid 12) := box19941_23_gram367_run0Rows.map Grid.ofRows
private theorem box19941_23_gram367_run0_eq : (box19941_23_gram363_right.bind (run row19941Orientation.signs 32 0x926121306120321061b960b9b6a72196a6749074b0739062615265326391708164719271904181b961b993b8b6a7b7a46194b974a6749174b671b74174ba64a797b4b7a471a4b74174bab74174bab74174baa1b4b051b731)) = box19941_23_gram367_run0 := by decide +kernel

private def box19941_23_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram367_run0.bind (run row19941Orientation.signs 12 0x926121306120321061b960b9b6a72196a6749074b0739062))).map Grid.toRows)
private def box19941_23_gram367_run32 : Option (Grid 12) := box19941_23_gram367_run32Rows.map Grid.ofRows
private theorem box19941_23_gram367_run32_eq : (box19941_23_gram367_run0.bind (run row19941Orientation.signs 12 0x926121306120321061b960b9b6a72196a6749074b0739062)) = box19941_23_gram367_run32 := by decide +kernel

private theorem box19941_23_gram367_run : box19941_23_gram363_right.bind (run row19941Orientation.signs 44 0x926121306120321061b960b9b6a72196a6749074b0739062615265326391708164719271904181b961b993b8b6a7b7a46194b974a6749174b671b74174ba64a797b4b7a471a4b74174bab74174bab74174baa1b4b051b731) = box19941_23_gram367_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x926121306120321061b960b9b6a72196a6749074b0739062615265326391708164719271904181b961b993b8b6a7b7a46194b974a6749174b671b74174ba64a797b4b7a471a4b74174bab74174bab74174baa1b4b051b731 box19941_23_gram367_run0_eq (box19941_23_gram367_run32_eq)

def box19941_23_gram367 : Tree 12 := .close 44 0x926121306120321061b960b9b6a72196a6749074b0739062615265326391708164719271904181b961b993b8b6a7b7a46194b974a6749174b671b74174ba64a797b4b7a471a4b74174bab74174bab74174baa1b4b051b731
private theorem box19941_23_gram367_checked : box19941_23_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram363_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram367_run (by decide +kernel)

def box19941_23_gram363 : Tree 12 := .split 0 0x0 1 11 (94359057447178) box19941_23_gram364 box19941_23_gram367
private theorem box19941_23_gram363_checked : box19941_23_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram349_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram363_run box19941_23_gram363_left_eq box19941_23_gram363_right_eq box19941_23_gram364_checked box19941_23_gram367_checked

def box19941_23_gram349 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram350 box19941_23_gram363
private theorem box19941_23_gram349_checked : box19941_23_gram349.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram348_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram349_run box19941_23_gram349_left_eq box19941_23_gram349_right_eq box19941_23_gram350_checked box19941_23_gram363_checked

private def box19941_23_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram348_right.bind (run row19941Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box19941_23_gram368_run0 : Option (Grid 12) := box19941_23_gram368_run0Rows.map Grid.ofRows
private theorem box19941_23_gram368_run0_eq : (box19941_23_gram348_right.bind (run row19941Orientation.signs 1 0xb1a4)) = box19941_23_gram368_run0 := by decide +kernel

private theorem box19941_23_gram368_run : box19941_23_gram348_right.bind (run row19941Orientation.signs 1 0xb1a4) = box19941_23_gram368_run0 :=
  box19941_23_gram368_run0_eq

private def box19941_23_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram368_run0 0 0 1 11 (74499609263687) false).map Grid.toRows)
private def box19941_23_gram368_left : Option (Grid 12) := box19941_23_gram368_leftRows.map Grid.ofRows
private theorem box19941_23_gram368_left_eq : splitChild? row19941Orientation.signs box19941_23_gram368_run0 0 0 1 11 (74499609263687) false = box19941_23_gram368_left := by decide +kernel

private def box19941_23_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram368_run0 0 0 1 11 (74499609263687) true).map Grid.toRows)
private def box19941_23_gram368_right : Option (Grid 12) := box19941_23_gram368_rightRows.map Grid.ofRows
private theorem box19941_23_gram368_right_eq : splitChild? row19941Orientation.signs box19941_23_gram368_run0 0 0 1 11 (74499609263687) true = box19941_23_gram368_right := by decide +kernel

private def box19941_23_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram368_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_23_gram369_run0 : Option (Grid 12) := box19941_23_gram369_run0Rows.map Grid.ofRows
private theorem box19941_23_gram369_run0_eq : (box19941_23_gram368_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_23_gram369_run0 := by decide +kernel

private theorem box19941_23_gram369_run : box19941_23_gram368_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_23_gram369_run0 :=
  box19941_23_gram369_run0_eq

private def box19941_23_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram369_run0 0 0 4 11 (185448702706801) false).map Grid.toRows)
private def box19941_23_gram369_left : Option (Grid 12) := box19941_23_gram369_leftRows.map Grid.ofRows
private theorem box19941_23_gram369_left_eq : splitChild? row19941Orientation.signs box19941_23_gram369_run0 0 0 4 11 (185448702706801) false = box19941_23_gram369_left := by decide +kernel

private def box19941_23_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram369_run0 0 0 4 11 (185448702706801) true).map Grid.toRows)
private def box19941_23_gram369_right : Option (Grid 12) := box19941_23_gram369_rightRows.map Grid.ofRows
private theorem box19941_23_gram369_right_eq : splitChild? row19941Orientation.signs box19941_23_gram369_run0 0 0 4 11 (185448702706801) true = box19941_23_gram369_right := by decide +kernel

private def box19941_23_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram369_left.bind (run row19941Orientation.signs 2 0xa5b4a1b4))).map Grid.toRows)
private def box19941_23_gram370_run0 : Option (Grid 12) := box19941_23_gram370_run0Rows.map Grid.ofRows
private theorem box19941_23_gram370_run0_eq : (box19941_23_gram369_left.bind (run row19941Orientation.signs 2 0xa5b4a1b4)) = box19941_23_gram370_run0 := by decide +kernel

private theorem box19941_23_gram370_run : box19941_23_gram369_left.bind (run row19941Orientation.signs 2 0xa5b4a1b4) = box19941_23_gram370_run0 :=
  box19941_23_gram370_run0_eq

private def box19941_23_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram370_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram370_left : Option (Grid 12) := box19941_23_gram370_leftRows.map Grid.ofRows
private theorem box19941_23_gram370_left_eq : splitChild? row19941Orientation.signs box19941_23_gram370_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram370_left := by decide +kernel

private def box19941_23_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram370_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram370_right : Option (Grid 12) := box19941_23_gram370_rightRows.map Grid.ofRows
private theorem box19941_23_gram370_right_eq : splitChild? row19941Orientation.signs box19941_23_gram370_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram370_right := by decide +kernel

private theorem box19941_23_gram371_run : box19941_23_gram370_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram370_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram370_left

private def box19941_23_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram370_left 0 0 1 11 (53183679514488) false).map Grid.toRows)
private def box19941_23_gram371_left : Option (Grid 12) := box19941_23_gram371_leftRows.map Grid.ofRows
private theorem box19941_23_gram371_left_eq : splitChild? row19941Orientation.signs box19941_23_gram370_left 0 0 1 11 (53183679514488) false = box19941_23_gram371_left := by decide +kernel

private def box19941_23_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram370_left 0 0 1 11 (53183679514488) true).map Grid.toRows)
private def box19941_23_gram371_right : Option (Grid 12) := box19941_23_gram371_rightRows.map Grid.ofRows
private theorem box19941_23_gram371_right_eq : splitChild? row19941Orientation.signs box19941_23_gram370_left 0 0 1 11 (53183679514488) true = box19941_23_gram371_right := by decide +kernel

private def box19941_23_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram371_left.bind (run row19941Orientation.signs 19 0xb7a4b75474b3b7a1b31043b774b575b4a1b475a474b3b073a5b174b154b170b1b7a1b051b041))).map Grid.toRows)
private def box19941_23_gram372_run0 : Option (Grid 12) := box19941_23_gram372_run0Rows.map Grid.ofRows
private theorem box19941_23_gram372_run0_eq : (box19941_23_gram371_left.bind (run row19941Orientation.signs 19 0xb7a4b75474b3b7a1b31043b774b575b4a1b475a474b3b073a5b174b154b170b1b7a1b051b041)) = box19941_23_gram372_run0 := by decide +kernel

private theorem box19941_23_gram372_run : box19941_23_gram371_left.bind (run row19941Orientation.signs 19 0xb7a4b75474b3b7a1b31043b774b575b4a1b475a474b3b073a5b174b154b170b1b7a1b051b041) = box19941_23_gram372_run0 :=
  box19941_23_gram372_run0_eq

def box19941_23_gram372 : Tree 12 := .close 19 0xb7a4b75474b3b7a1b31043b774b575b4a1b475a474b3b073a5b174b154b170b1b7a1b051b041
private theorem box19941_23_gram372_checked : box19941_23_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram371_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram372_run (by decide +kernel)

private def box19941_23_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram371_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731))).map Grid.toRows)
private def box19941_23_gram373_run0 : Option (Grid 12) := box19941_23_gram373_run0Rows.map Grid.ofRows
private theorem box19941_23_gram373_run0_eq : (box19941_23_gram371_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731)) = box19941_23_gram373_run0 := by decide +kernel

private theorem box19941_23_gram373_run : box19941_23_gram371_right.bind (run row19941Orientation.signs 9 0x807487b370b3b7a174ba84b9a1b4b051b731) = box19941_23_gram373_run0 :=
  box19941_23_gram373_run0_eq

def box19941_23_gram373 : Tree 12 := .close 9 0x807487b370b3b7a174ba84b9a1b4b051b731
private theorem box19941_23_gram373_checked : box19941_23_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram371_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram373_run (by decide +kernel)

def box19941_23_gram371 : Tree 12 := .split 0 0x0 1 11 (53183679514488) box19941_23_gram372 box19941_23_gram373
private theorem box19941_23_gram371_checked : box19941_23_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram370_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram371_run box19941_23_gram371_left_eq box19941_23_gram371_right_eq box19941_23_gram372_checked box19941_23_gram373_checked

private def box19941_23_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram370_right.bind (run row19941Orientation.signs 8 0x304143b040b1b03143b8b083b052b231))).map Grid.toRows)
private def box19941_23_gram374_run0 : Option (Grid 12) := box19941_23_gram374_run0Rows.map Grid.ofRows
private theorem box19941_23_gram374_run0_eq : (box19941_23_gram370_right.bind (run row19941Orientation.signs 8 0x304143b040b1b03143b8b083b052b231)) = box19941_23_gram374_run0 := by decide +kernel

private theorem box19941_23_gram374_run : box19941_23_gram370_right.bind (run row19941Orientation.signs 8 0x304143b040b1b03143b8b083b052b231) = box19941_23_gram374_run0 :=
  box19941_23_gram374_run0_eq

def box19941_23_gram374 : Tree 12 := .close 8 0x304143b040b1b03143b8b083b052b231
private theorem box19941_23_gram374_checked : box19941_23_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram370_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram374_run (by decide +kernel)

def box19941_23_gram370 : Tree 12 := .split 2 0xa5b4a1b4 3 11 (-94359057447180) box19941_23_gram371 box19941_23_gram374
private theorem box19941_23_gram370_checked : box19941_23_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram369_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram370_run box19941_23_gram370_left_eq box19941_23_gram370_right_eq box19941_23_gram371_checked box19941_23_gram374_checked

private def box19941_23_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram369_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_23_gram375_run0 : Option (Grid 12) := box19941_23_gram375_run0Rows.map Grid.ofRows
private theorem box19941_23_gram375_run0_eq : (box19941_23_gram369_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_23_gram375_run0 := by decide +kernel

private theorem box19941_23_gram375_run : box19941_23_gram369_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_23_gram375_run0 :=
  box19941_23_gram375_run0_eq

def box19941_23_gram375 : Tree 12 := .close 1 0xb084
private theorem box19941_23_gram375_checked : box19941_23_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram369_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram375_run (by decide +kernel)

def box19941_23_gram369 : Tree 12 := .split 1 0x54b1 4 11 (185448702706801) box19941_23_gram370 box19941_23_gram375
private theorem box19941_23_gram369_checked : box19941_23_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram368_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram369_run box19941_23_gram369_left_eq box19941_23_gram369_right_eq box19941_23_gram370_checked box19941_23_gram375_checked

private theorem box19941_23_gram376_run : box19941_23_gram368_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram368_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram368_right

private def box19941_23_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram368_right 0 0 4 11 (185448702706801) false).map Grid.toRows)
private def box19941_23_gram376_left : Option (Grid 12) := box19941_23_gram376_leftRows.map Grid.ofRows
private theorem box19941_23_gram376_left_eq : splitChild? row19941Orientation.signs box19941_23_gram368_right 0 0 4 11 (185448702706801) false = box19941_23_gram376_left := by decide +kernel

private def box19941_23_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram368_right 0 0 4 11 (185448702706801) true).map Grid.toRows)
private def box19941_23_gram376_right : Option (Grid 12) := box19941_23_gram376_rightRows.map Grid.ofRows
private theorem box19941_23_gram376_right_eq : splitChild? row19941Orientation.signs box19941_23_gram368_right 0 0 4 11 (185448702706801) true = box19941_23_gram376_right := by decide +kernel

private def box19941_23_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram376_left.bind (run row19941Orientation.signs 2 0xa1b491b4))).map Grid.toRows)
private def box19941_23_gram377_run0 : Option (Grid 12) := box19941_23_gram377_run0Rows.map Grid.ofRows
private theorem box19941_23_gram377_run0_eq : (box19941_23_gram376_left.bind (run row19941Orientation.signs 2 0xa1b491b4)) = box19941_23_gram377_run0 := by decide +kernel

private theorem box19941_23_gram377_run : box19941_23_gram376_left.bind (run row19941Orientation.signs 2 0xa1b491b4) = box19941_23_gram377_run0 :=
  box19941_23_gram377_run0_eq

private def box19941_23_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram377_run0 0 0 3 11 (-94359057447180) false).map Grid.toRows)
private def box19941_23_gram377_left : Option (Grid 12) := box19941_23_gram377_leftRows.map Grid.ofRows
private theorem box19941_23_gram377_left_eq : splitChild? row19941Orientation.signs box19941_23_gram377_run0 0 0 3 11 (-94359057447180) false = box19941_23_gram377_left := by decide +kernel

private def box19941_23_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram377_run0 0 0 3 11 (-94359057447180) true).map Grid.toRows)
private def box19941_23_gram377_right : Option (Grid 12) := box19941_23_gram377_rightRows.map Grid.ofRows
private theorem box19941_23_gram377_right_eq : splitChild? row19941Orientation.signs box19941_23_gram377_run0 0 0 3 11 (-94359057447180) true = box19941_23_gram377_right := by decide +kernel

private def box19941_23_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram377_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731))).map Grid.toRows)
private def box19941_23_gram378_run0 : Option (Grid 12) := box19941_23_gram378_run0Rows.map Grid.ofRows
private theorem box19941_23_gram378_run0_eq : (box19941_23_gram377_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731)) = box19941_23_gram378_run0 := by decide +kernel

private theorem box19941_23_gram378_run : box19941_23_gram377_left.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731) = box19941_23_gram378_run0 :=
  box19941_23_gram378_run0_eq

def box19941_23_gram378 : Tree 12 := .close 6 0xb974b7a1b741974174bab731
private theorem box19941_23_gram378_checked : box19941_23_gram378.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram377_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram378_run (by decide +kernel)

private theorem box19941_23_gram379_run : box19941_23_gram377_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram377_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram377_right

private def box19941_23_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram377_right 0 0 1 11 (95815539012885) false).map Grid.toRows)
private def box19941_23_gram379_left : Option (Grid 12) := box19941_23_gram379_leftRows.map Grid.ofRows
private theorem box19941_23_gram379_left_eq : splitChild? row19941Orientation.signs box19941_23_gram377_right 0 0 1 11 (95815539012885) false = box19941_23_gram379_left := by decide +kernel

private def box19941_23_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram377_right 0 0 1 11 (95815539012885) true).map Grid.toRows)
private def box19941_23_gram379_right : Option (Grid 12) := box19941_23_gram379_rightRows.map Grid.ofRows
private theorem box19941_23_gram379_right_eq : splitChild? row19941Orientation.signs box19941_23_gram377_right 0 0 1 11 (95815539012885) true = box19941_23_gram379_right := by decide +kernel

private def box19941_23_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram379_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251))).map Grid.toRows)
private def box19941_23_gram380_run0 : Option (Grid 12) := box19941_23_gram380_run0Rows.map Grid.ofRows
private theorem box19941_23_gram380_run0_eq : (box19941_23_gram379_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251)) = box19941_23_gram380_run0 := by decide +kernel

private theorem box19941_23_gram380_run : box19941_23_gram379_left.bind (run row19941Orientation.signs 7 0xb2312130321021b5b25353b1b251) = box19941_23_gram380_run0 :=
  box19941_23_gram380_run0_eq

def box19941_23_gram380 : Tree 12 := .close 7 0xb2312130321021b5b25353b1b251
private theorem box19941_23_gram380_checked : box19941_23_gram380.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram379_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram380_run (by decide +kernel)

private def box19941_23_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram379_right.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731))).map Grid.toRows)
private def box19941_23_gram381_run0 : Option (Grid 12) := box19941_23_gram381_run0Rows.map Grid.ofRows
private theorem box19941_23_gram381_run0_eq : (box19941_23_gram379_right.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731)) = box19941_23_gram381_run0 := by decide +kernel

private theorem box19941_23_gram381_run : box19941_23_gram379_right.bind (run row19941Orientation.signs 6 0xb974b7a1b741974174bab731) = box19941_23_gram381_run0 :=
  box19941_23_gram381_run0_eq

def box19941_23_gram381 : Tree 12 := .close 6 0xb974b7a1b741974174bab731
private theorem box19941_23_gram381_checked : box19941_23_gram381.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram379_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram381_run (by decide +kernel)

def box19941_23_gram379 : Tree 12 := .split 0 0x0 1 11 (95815539012885) box19941_23_gram380 box19941_23_gram381
private theorem box19941_23_gram379_checked : box19941_23_gram379.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram377_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram379_run box19941_23_gram379_left_eq box19941_23_gram379_right_eq box19941_23_gram380_checked box19941_23_gram381_checked

def box19941_23_gram377 : Tree 12 := .split 2 0xa1b491b4 3 11 (-94359057447180) box19941_23_gram378 box19941_23_gram379
private theorem box19941_23_gram377_checked : box19941_23_gram377.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram376_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram377_run box19941_23_gram377_left_eq box19941_23_gram377_right_eq box19941_23_gram378_checked box19941_23_gram379_checked

private def box19941_23_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram376_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_23_gram382_run0 : Option (Grid 12) := box19941_23_gram382_run0Rows.map Grid.ofRows
private theorem box19941_23_gram382_run0_eq : (box19941_23_gram376_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_23_gram382_run0 := by decide +kernel

private theorem box19941_23_gram382_run : box19941_23_gram376_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_23_gram382_run0 :=
  box19941_23_gram382_run0_eq

def box19941_23_gram382 : Tree 12 := .close 1 0xb084
private theorem box19941_23_gram382_checked : box19941_23_gram382.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram376_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram382_run (by decide +kernel)

def box19941_23_gram376 : Tree 12 := .split 0 0x0 4 11 (185448702706801) box19941_23_gram377 box19941_23_gram382
private theorem box19941_23_gram376_checked : box19941_23_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram368_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram376_run box19941_23_gram376_left_eq box19941_23_gram376_right_eq box19941_23_gram377_checked box19941_23_gram382_checked

def box19941_23_gram368 : Tree 12 := .split 1 0xb1a4 1 11 (74499609263687) box19941_23_gram369 box19941_23_gram376
private theorem box19941_23_gram368_checked : box19941_23_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram368_run box19941_23_gram368_left_eq box19941_23_gram368_right_eq box19941_23_gram369_checked box19941_23_gram376_checked

def box19941_23_gram348 : Tree 12 := .split 0 0x0 4 11 (162676291391895) box19941_23_gram349 box19941_23_gram368
private theorem box19941_23_gram348_checked : box19941_23_gram348.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram347_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram348_run box19941_23_gram348_left_eq box19941_23_gram348_right_eq box19941_23_gram349_checked box19941_23_gram368_checked

private def box19941_23_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram347_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_23_gram383_run0 : Option (Grid 12) := box19941_23_gram383_run0Rows.map Grid.ofRows
private theorem box19941_23_gram383_run0_eq : (box19941_23_gram347_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_23_gram383_run0 := by decide +kernel

private theorem box19941_23_gram383_run : box19941_23_gram347_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_23_gram383_run0 :=
  box19941_23_gram383_run0_eq

private def box19941_23_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram383_run0 0 0 4 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram383_left : Option (Grid 12) := box19941_23_gram383_leftRows.map Grid.ofRows
private theorem box19941_23_gram383_left_eq : splitChild? row19941Orientation.signs box19941_23_gram383_run0 0 0 4 11 (162676291391895) false = box19941_23_gram383_left := by decide +kernel

private def box19941_23_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram383_run0 0 0 4 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram383_right : Option (Grid 12) := box19941_23_gram383_rightRows.map Grid.ofRows
private theorem box19941_23_gram383_right_eq : splitChild? row19941Orientation.signs box19941_23_gram383_run0 0 0 4 11 (162676291391895) true = box19941_23_gram383_right := by decide +kernel

private theorem box19941_23_gram384_run : box19941_23_gram383_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram383_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram383_left

private def box19941_23_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram383_left 0 0 1 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram384_left : Option (Grid 12) := box19941_23_gram384_leftRows.map Grid.ofRows
private theorem box19941_23_gram384_left_eq : splitChild? row19941Orientation.signs box19941_23_gram383_left 0 0 1 11 (71586646132273) false = box19941_23_gram384_left := by decide +kernel

private def box19941_23_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram383_left 0 0 1 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram384_right : Option (Grid 12) := box19941_23_gram384_rightRows.map Grid.ofRows
private theorem box19941_23_gram384_right_eq : splitChild? row19941Orientation.signs box19941_23_gram383_left 0 0 1 11 (71586646132273) true = box19941_23_gram384_right := by decide +kernel

private def box19941_23_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram384_left.bind (run row19941Orientation.signs 3 0xb253b352b231))).map Grid.toRows)
private def box19941_23_gram385_run0 : Option (Grid 12) := box19941_23_gram385_run0Rows.map Grid.ofRows
private theorem box19941_23_gram385_run0_eq : (box19941_23_gram384_left.bind (run row19941Orientation.signs 3 0xb253b352b231)) = box19941_23_gram385_run0 := by decide +kernel

private theorem box19941_23_gram385_run : box19941_23_gram384_left.bind (run row19941Orientation.signs 3 0xb253b352b231) = box19941_23_gram385_run0 :=
  box19941_23_gram385_run0_eq

def box19941_23_gram385 : Tree 12 := .close 3 0xb253b352b231
private theorem box19941_23_gram385_checked : box19941_23_gram385.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram384_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram385_run (by decide +kernel)

private def box19941_23_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram384_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251))).map Grid.toRows)
private def box19941_23_gram386_run0 : Option (Grid 12) := box19941_23_gram386_run0Rows.map Grid.ofRows
private theorem box19941_23_gram386_run0_eq : (box19941_23_gram384_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251)) = box19941_23_gram386_run0 := by decide +kernel

private theorem box19941_23_gram386_run : box19941_23_gram384_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251) = box19941_23_gram386_run0 :=
  box19941_23_gram386_run0_eq

def box19941_23_gram386 : Tree 12 := .close 7 0xb152b2312130321021b5b253b251
private theorem box19941_23_gram386_checked : box19941_23_gram386.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram384_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram386_run (by decide +kernel)

def box19941_23_gram384 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram385 box19941_23_gram386
private theorem box19941_23_gram384_checked : box19941_23_gram384.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram383_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram384_run box19941_23_gram384_left_eq box19941_23_gram384_right_eq box19941_23_gram385_checked box19941_23_gram386_checked

private def box19941_23_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram383_right.bind (run row19941Orientation.signs 2 0x423143b8))).map Grid.toRows)
private def box19941_23_gram387_run0 : Option (Grid 12) := box19941_23_gram387_run0Rows.map Grid.ofRows
private theorem box19941_23_gram387_run0_eq : (box19941_23_gram383_right.bind (run row19941Orientation.signs 2 0x423143b8)) = box19941_23_gram387_run0 := by decide +kernel

private theorem box19941_23_gram387_run : box19941_23_gram383_right.bind (run row19941Orientation.signs 2 0x423143b8) = box19941_23_gram387_run0 :=
  box19941_23_gram387_run0_eq

private def box19941_23_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram387_run0 0 0 1 11 (74499609263687) false).map Grid.toRows)
private def box19941_23_gram387_left : Option (Grid 12) := box19941_23_gram387_leftRows.map Grid.ofRows
private theorem box19941_23_gram387_left_eq : splitChild? row19941Orientation.signs box19941_23_gram387_run0 0 0 1 11 (74499609263687) false = box19941_23_gram387_left := by decide +kernel

private def box19941_23_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram387_run0 0 0 1 11 (74499609263687) true).map Grid.toRows)
private def box19941_23_gram387_right : Option (Grid 12) := box19941_23_gram387_rightRows.map Grid.ofRows
private theorem box19941_23_gram387_right_eq : splitChild? row19941Orientation.signs box19941_23_gram387_run0 0 0 1 11 (74499609263687) true = box19941_23_gram387_right := by decide +kernel

private def box19941_23_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram387_left.bind (run row19941Orientation.signs 4 0xb052b241b231b031))).map Grid.toRows)
private def box19941_23_gram388_run0 : Option (Grid 12) := box19941_23_gram388_run0Rows.map Grid.ofRows
private theorem box19941_23_gram388_run0_eq : (box19941_23_gram387_left.bind (run row19941Orientation.signs 4 0xb052b241b231b031)) = box19941_23_gram388_run0 := by decide +kernel

private theorem box19941_23_gram388_run : box19941_23_gram387_left.bind (run row19941Orientation.signs 4 0xb052b241b231b031) = box19941_23_gram388_run0 :=
  box19941_23_gram388_run0_eq

def box19941_23_gram388 : Tree 12 := .close 4 0xb052b241b231b031
private theorem box19941_23_gram388_checked : box19941_23_gram388.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram387_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram388_run (by decide +kernel)

private def box19941_23_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram387_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251))).map Grid.toRows)
private def box19941_23_gram389_run0 : Option (Grid 12) := box19941_23_gram389_run0Rows.map Grid.ofRows
private theorem box19941_23_gram389_run0_eq : (box19941_23_gram387_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251)) = box19941_23_gram389_run0 := by decide +kernel

private theorem box19941_23_gram389_run : box19941_23_gram387_right.bind (run row19941Orientation.signs 7 0xb152b2312130321021b5b253b251) = box19941_23_gram389_run0 :=
  box19941_23_gram389_run0_eq

def box19941_23_gram389 : Tree 12 := .close 7 0xb152b2312130321021b5b253b251
private theorem box19941_23_gram389_checked : box19941_23_gram389.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram387_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram389_run (by decide +kernel)

def box19941_23_gram387 : Tree 12 := .split 2 0x423143b8 1 11 (74499609263687) box19941_23_gram388 box19941_23_gram389
private theorem box19941_23_gram387_checked : box19941_23_gram387.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram383_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram387_run box19941_23_gram387_left_eq box19941_23_gram387_right_eq box19941_23_gram388_checked box19941_23_gram389_checked

def box19941_23_gram383 : Tree 12 := .split 1 0xb083 4 11 (162676291391895) box19941_23_gram384 box19941_23_gram387
private theorem box19941_23_gram383_checked : box19941_23_gram383.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram347_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram383_run box19941_23_gram383_left_eq box19941_23_gram383_right_eq box19941_23_gram384_checked box19941_23_gram387_checked

def box19941_23_gram347 : Tree 12 := .split 0 0x0 3 11 (-71586646132274) box19941_23_gram348 box19941_23_gram383
theorem box19941_23_gram347_checked : box19941_23_gram347.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram215_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram347_run box19941_23_gram347_left_eq box19941_23_gram347_right_eq box19941_23_gram348_checked box19941_23_gram383_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
