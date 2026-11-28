module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_17_gram275_run : box19941_17_gram274_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram274_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram274_left

private def box19941_17_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_left 0 0 3 11 (-80651802862803) false).map Grid.toRows)
private def box19941_17_gram275_left : Option (Grid 12) := box19941_17_gram275_leftRows.map Grid.ofRows
private theorem box19941_17_gram275_left_eq : splitChild? row19941Orientation.signs box19941_17_gram274_left 0 0 3 11 (-80651802862803) false = box19941_17_gram275_left := by decide +kernel

private def box19941_17_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram274_left 0 0 3 11 (-80651802862803) true).map Grid.toRows)
private def box19941_17_gram275_right : Option (Grid 12) := box19941_17_gram275_rightRows.map Grid.ofRows
private theorem box19941_17_gram275_right_eq : splitChild? row19941Orientation.signs box19941_17_gram274_left 0 0 3 11 (-80651802862803) true = box19941_17_gram275_right := by decide +kernel

private theorem box19941_17_gram276_run : box19941_17_gram275_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram275_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram275_left

private def box19941_17_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram275_left 0 0 4 11 (68858685215994) false).map Grid.toRows)
private def box19941_17_gram276_left : Option (Grid 12) := box19941_17_gram276_leftRows.map Grid.ofRows
private theorem box19941_17_gram276_left_eq : splitChild? row19941Orientation.signs box19941_17_gram275_left 0 0 4 11 (68858685215994) false = box19941_17_gram276_left := by decide +kernel

private def box19941_17_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram275_left 0 0 4 11 (68858685215994) true).map Grid.toRows)
private def box19941_17_gram276_right : Option (Grid 12) := box19941_17_gram276_rightRows.map Grid.ofRows
private theorem box19941_17_gram276_right_eq : splitChild? row19941Orientation.signs box19941_17_gram275_left 0 0 4 11 (68858685215994) true = box19941_17_gram276_right := by decide +kernel

private theorem box19941_17_gram277_run : box19941_17_gram276_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram276_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram276_left

private def box19941_17_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram276_left 0 0 1 11 (148338514581639) false).map Grid.toRows)
private def box19941_17_gram277_left : Option (Grid 12) := box19941_17_gram277_leftRows.map Grid.ofRows
private theorem box19941_17_gram277_left_eq : splitChild? row19941Orientation.signs box19941_17_gram276_left 0 0 1 11 (148338514581639) false = box19941_17_gram277_left := by decide +kernel

private def box19941_17_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram276_left 0 0 1 11 (148338514581639) true).map Grid.toRows)
private def box19941_17_gram277_right : Option (Grid 12) := box19941_17_gram277_rightRows.map Grid.ofRows
private theorem box19941_17_gram277_right_eq : splitChild? row19941Orientation.signs box19941_17_gram276_left 0 0 1 11 (148338514581639) true = box19941_17_gram277_right := by decide +kernel

private def box19941_17_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram277_left.bind (run row19941Orientation.signs 3 0x43b1b051b731))).map Grid.toRows)
private def box19941_17_gram278_run0 : Option (Grid 12) := box19941_17_gram278_run0Rows.map Grid.ofRows
private theorem box19941_17_gram278_run0_eq : (box19941_17_gram277_left.bind (run row19941Orientation.signs 3 0x43b1b051b731)) = box19941_17_gram278_run0 := by decide +kernel

private theorem box19941_17_gram278_run : box19941_17_gram277_left.bind (run row19941Orientation.signs 3 0x43b1b051b731) = box19941_17_gram278_run0 :=
  box19941_17_gram278_run0_eq

private def box19941_17_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram278_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram278_left : Option (Grid 12) := box19941_17_gram278_leftRows.map Grid.ofRows
private theorem box19941_17_gram278_left_eq : splitChild? row19941Orientation.signs box19941_17_gram278_run0 0 0 4 11 (45816331701842) false = box19941_17_gram278_left := by decide +kernel

private def box19941_17_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram278_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram278_right : Option (Grid 12) := box19941_17_gram278_rightRows.map Grid.ofRows
private theorem box19941_17_gram278_right_eq : splitChild? row19941Orientation.signs box19941_17_gram278_run0 0 0 4 11 (45816331701842) true = box19941_17_gram278_right := by decide +kernel

private def box19941_17_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram278_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4))).map Grid.toRows)
private def box19941_17_gram279_run0 : Option (Grid 12) := box19941_17_gram279_run0Rows.map Grid.ofRows
private theorem box19941_17_gram279_run0_eq : (box19941_17_gram278_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4)) = box19941_17_gram279_run0 := by decide +kernel

private theorem box19941_17_gram279_run : box19941_17_gram278_left.bind (run row19941Orientation.signs 4 0x10a7a1b5a531a1b4) = box19941_17_gram279_run0 :=
  box19941_17_gram279_run0_eq

def box19941_17_gram279 : Tree 12 := .close 4 0x10a7a1b5a531a1b4
private theorem box19941_17_gram279_checked : box19941_17_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram278_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram279_run (by decide +kernel)

private def box19941_17_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram278_right.bind (run row19941Orientation.signs 14 0x50b4b041403143bab34143bab341a34143baa2b5a5b4a1b454b1b341))).map Grid.toRows)
private def box19941_17_gram280_run0 : Option (Grid 12) := box19941_17_gram280_run0Rows.map Grid.ofRows
private theorem box19941_17_gram280_run0_eq : (box19941_17_gram278_right.bind (run row19941Orientation.signs 14 0x50b4b041403143bab34143bab341a34143baa2b5a5b4a1b454b1b341)) = box19941_17_gram280_run0 := by decide +kernel

private theorem box19941_17_gram280_run : box19941_17_gram278_right.bind (run row19941Orientation.signs 14 0x50b4b041403143bab34143bab341a34143baa2b5a5b4a1b454b1b341) = box19941_17_gram280_run0 :=
  box19941_17_gram280_run0_eq

private def box19941_17_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram280_run0 0 0 3 11 (-97888205289862) false).map Grid.toRows)
private def box19941_17_gram280_left : Option (Grid 12) := box19941_17_gram280_leftRows.map Grid.ofRows
private theorem box19941_17_gram280_left_eq : splitChild? row19941Orientation.signs box19941_17_gram280_run0 0 0 3 11 (-97888205289862) false = box19941_17_gram280_left := by decide +kernel

private def box19941_17_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram280_run0 0 0 3 11 (-97888205289862) true).map Grid.toRows)
private def box19941_17_gram280_right : Option (Grid 12) := box19941_17_gram280_rightRows.map Grid.ofRows
private theorem box19941_17_gram280_right_eq : splitChild? row19941Orientation.signs box19941_17_gram280_run0 0 0 3 11 (-97888205289862) true = box19941_17_gram280_right := by decide +kernel

private def box19941_17_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram280_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram281_run0 : Option (Grid 12) := box19941_17_gram281_run0Rows.map Grid.ofRows
private theorem box19941_17_gram281_run0_eq : (box19941_17_gram280_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram281_run0 := by decide +kernel

private theorem box19941_17_gram281_run : box19941_17_gram280_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram281_run0 :=
  box19941_17_gram281_run0_eq

def box19941_17_gram281 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram281_checked : box19941_17_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram280_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram281_run (by decide +kernel)

private def box19941_17_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram280_right.bind (run row19941Orientation.signs 21 0xa36263b060b4b632b62060b4b6a7a6326320605250b4a653a2536532b0414031632043baa5b3b2536052))).map Grid.toRows)
private def box19941_17_gram282_run0 : Option (Grid 12) := box19941_17_gram282_run0Rows.map Grid.ofRows
private theorem box19941_17_gram282_run0_eq : (box19941_17_gram280_right.bind (run row19941Orientation.signs 21 0xa36263b060b4b632b62060b4b6a7a6326320605250b4a653a2536532b0414031632043baa5b3b2536052)) = box19941_17_gram282_run0 := by decide +kernel

private theorem box19941_17_gram282_run : box19941_17_gram280_right.bind (run row19941Orientation.signs 21 0xa36263b060b4b632b62060b4b6a7a6326320605250b4a653a2536532b0414031632043baa5b3b2536052) = box19941_17_gram282_run0 :=
  box19941_17_gram282_run0_eq

def box19941_17_gram282 : Tree 12 := .close 21 0xa36263b060b4b632b62060b4b6a7a6326320605250b4a653a2536532b0414031632043baa5b3b2536052
private theorem box19941_17_gram282_checked : box19941_17_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram280_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram282_run (by decide +kernel)

def box19941_17_gram280 : Tree 12 := .split 14 0x50b4b041403143bab34143bab341a34143baa2b5a5b4a1b454b1b341 3 11 (-97888205289862) box19941_17_gram281 box19941_17_gram282
private theorem box19941_17_gram280_checked : box19941_17_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram278_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram280_run box19941_17_gram280_left_eq box19941_17_gram280_right_eq box19941_17_gram281_checked box19941_17_gram282_checked

def box19941_17_gram278 : Tree 12 := .split 3 0x43b1b051b731 4 11 (45816331701842) box19941_17_gram279 box19941_17_gram280
private theorem box19941_17_gram278_checked : box19941_17_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram277_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram278_run box19941_17_gram278_left_eq box19941_17_gram278_right_eq box19941_17_gram279_checked box19941_17_gram280_checked

private def box19941_17_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram277_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram283_run0 : Option (Grid 12) := box19941_17_gram283_run0Rows.map Grid.ofRows
private theorem box19941_17_gram283_run0_eq : (box19941_17_gram277_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram283_run0 := by decide +kernel

private theorem box19941_17_gram283_run : box19941_17_gram277_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram283_run0 :=
  box19941_17_gram283_run0_eq

def box19941_17_gram283 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram283_checked : box19941_17_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram277_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram283_run (by decide +kernel)

def box19941_17_gram277 : Tree 12 := .split 0 0x0 1 11 (148338514581639) box19941_17_gram278 box19941_17_gram283
private theorem box19941_17_gram277_checked : box19941_17_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram276_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram277_run box19941_17_gram277_left_eq box19941_17_gram277_right_eq box19941_17_gram278_checked box19941_17_gram283_checked

private theorem box19941_17_gram284_run : box19941_17_gram276_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram276_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram276_right

private def box19941_17_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram276_right 0 0 1 11 (146586598795985) false).map Grid.toRows)
private def box19941_17_gram284_left : Option (Grid 12) := box19941_17_gram284_leftRows.map Grid.ofRows
private theorem box19941_17_gram284_left_eq : splitChild? row19941Orientation.signs box19941_17_gram276_right 0 0 1 11 (146586598795985) false = box19941_17_gram284_left := by decide +kernel

private def box19941_17_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram276_right 0 0 1 11 (146586598795985) true).map Grid.toRows)
private def box19941_17_gram284_right : Option (Grid 12) := box19941_17_gram284_rightRows.map Grid.ofRows
private theorem box19941_17_gram284_right_eq : splitChild? row19941Orientation.signs box19941_17_gram276_right 0 0 1 11 (146586598795985) true = box19941_17_gram284_right := by decide +kernel

private def box19941_17_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram284_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
private def box19941_17_gram285_run0 : Option (Grid 12) := box19941_17_gram285_run0Rows.map Grid.ofRows
private theorem box19941_17_gram285_run0_eq : (box19941_17_gram284_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_17_gram285_run0 := by decide +kernel

private theorem box19941_17_gram285_run : box19941_17_gram284_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_17_gram285_run0 :=
  box19941_17_gram285_run0_eq

private def box19941_17_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram285_run0 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram285_left : Option (Grid 12) := box19941_17_gram285_leftRows.map Grid.ofRows
private theorem box19941_17_gram285_left_eq : splitChild? row19941Orientation.signs box19941_17_gram285_run0 0 0 4 11 (91901038730146) false = box19941_17_gram285_left := by decide +kernel

private def box19941_17_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram285_run0 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram285_right : Option (Grid 12) := box19941_17_gram285_rightRows.map Grid.ofRows
private theorem box19941_17_gram285_right_eq : splitChild? row19941Orientation.signs box19941_17_gram285_run0 0 0 4 11 (91901038730146) true = box19941_17_gram285_right := by decide +kernel

private def box19941_17_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram285_left.bind (run row19941Orientation.signs 2 0x435154b1))).map Grid.toRows)
private def box19941_17_gram286_run0 : Option (Grid 12) := box19941_17_gram286_run0Rows.map Grid.ofRows
private theorem box19941_17_gram286_run0_eq : (box19941_17_gram285_left.bind (run row19941Orientation.signs 2 0x435154b1)) = box19941_17_gram286_run0 := by decide +kernel

private theorem box19941_17_gram286_run : box19941_17_gram285_left.bind (run row19941Orientation.signs 2 0x435154b1) = box19941_17_gram286_run0 :=
  box19941_17_gram286_run0_eq

private def box19941_17_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram286_run0 0 0 1 11 (130764995520142) false).map Grid.toRows)
private def box19941_17_gram286_left : Option (Grid 12) := box19941_17_gram286_leftRows.map Grid.ofRows
private theorem box19941_17_gram286_left_eq : splitChild? row19941Orientation.signs box19941_17_gram286_run0 0 0 1 11 (130764995520142) false = box19941_17_gram286_left := by decide +kernel

private def box19941_17_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram286_run0 0 0 1 11 (130764995520142) true).map Grid.toRows)
private def box19941_17_gram286_right : Option (Grid 12) := box19941_17_gram286_rightRows.map Grid.ofRows
private theorem box19941_17_gram286_right_eq : splitChild? row19941Orientation.signs box19941_17_gram286_run0 0 0 1 11 (130764995520142) true = box19941_17_gram286_right := by decide +kernel

private def box19941_17_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram286_left.bind (run row19941Orientation.signs 25 0xa6536532632060526571a34150414031612043ba75b4a5b360524351b341a3415041403174ba43baa5b4a1b454b1b341b731))).map Grid.toRows)
private def box19941_17_gram287_run0 : Option (Grid 12) := box19941_17_gram287_run0Rows.map Grid.ofRows
private theorem box19941_17_gram287_run0_eq : (box19941_17_gram286_left.bind (run row19941Orientation.signs 25 0xa6536532632060526571a34150414031612043ba75b4a5b360524351b341a3415041403174ba43baa5b4a1b454b1b341b731)) = box19941_17_gram287_run0 := by decide +kernel

private theorem box19941_17_gram287_run : box19941_17_gram286_left.bind (run row19941Orientation.signs 25 0xa6536532632060526571a34150414031612043ba75b4a5b360524351b341a3415041403174ba43baa5b4a1b454b1b341b731) = box19941_17_gram287_run0 :=
  box19941_17_gram287_run0_eq

private def box19941_17_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram287_run0 0 0 4 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram287_left : Option (Grid 12) := box19941_17_gram287_leftRows.map Grid.ofRows
private theorem box19941_17_gram287_left_eq : splitChild? row19941Orientation.signs box19941_17_gram287_run0 0 0 4 11 (80379861973070) false = box19941_17_gram287_left := by decide +kernel

private def box19941_17_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram287_run0 0 0 4 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram287_right : Option (Grid 12) := box19941_17_gram287_rightRows.map Grid.ofRows
private theorem box19941_17_gram287_right_eq : splitChild? row19941Orientation.signs box19941_17_gram287_run0 0 0 4 11 (80379861973070) true = box19941_17_gram287_right := by decide +kernel

private def box19941_17_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram287_left.bind (run row19941Orientation.signs 9 0x5362635265a7a65365326375a5b475b454b1))).map Grid.toRows)
private def box19941_17_gram288_run0 : Option (Grid 12) := box19941_17_gram288_run0Rows.map Grid.ofRows
private theorem box19941_17_gram288_run0_eq : (box19941_17_gram287_left.bind (run row19941Orientation.signs 9 0x5362635265a7a65365326375a5b475b454b1)) = box19941_17_gram288_run0 := by decide +kernel

private theorem box19941_17_gram288_run : box19941_17_gram287_left.bind (run row19941Orientation.signs 9 0x5362635265a7a65365326375a5b475b454b1) = box19941_17_gram288_run0 :=
  box19941_17_gram288_run0_eq

def box19941_17_gram288 : Tree 12 := .close 9 0x5362635265a7a65365326375a5b475b454b1
private theorem box19941_17_gram288_checked : box19941_17_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram288_run (by decide +kernel)

private def box19941_17_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram287_right.bind (run row19941Orientation.signs 21 0x65326320321065a775b4a5b3a6532153536260525041403174ba43ba65a76375a5b475b4b75454b1b341))).map Grid.toRows)
private def box19941_17_gram289_run0 : Option (Grid 12) := box19941_17_gram289_run0Rows.map Grid.ofRows
private theorem box19941_17_gram289_run0_eq : (box19941_17_gram287_right.bind (run row19941Orientation.signs 21 0x65326320321065a775b4a5b3a6532153536260525041403174ba43ba65a76375a5b475b4b75454b1b341)) = box19941_17_gram289_run0 := by decide +kernel

private theorem box19941_17_gram289_run : box19941_17_gram287_right.bind (run row19941Orientation.signs 21 0x65326320321065a775b4a5b3a6532153536260525041403174ba43ba65a76375a5b475b4b75454b1b341) = box19941_17_gram289_run0 :=
  box19941_17_gram289_run0_eq

def box19941_17_gram289 : Tree 12 := .close 21 0x65326320321065a775b4a5b3a6532153536260525041403174ba43ba65a76375a5b475b4b75454b1b341
private theorem box19941_17_gram289_checked : box19941_17_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram289_run (by decide +kernel)

def box19941_17_gram287 : Tree 12 := .split 25 0xa6536532632060526571a34150414031612043ba75b4a5b360524351b341a3415041403174ba43baa5b4a1b454b1b341b731 4 11 (80379861973070) box19941_17_gram288 box19941_17_gram289
private theorem box19941_17_gram287_checked : box19941_17_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram286_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram287_run box19941_17_gram287_left_eq box19941_17_gram287_right_eq box19941_17_gram288_checked box19941_17_gram289_checked

private def box19941_17_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram286_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram290_run0 : Option (Grid 12) := box19941_17_gram290_run0Rows.map Grid.ofRows
private theorem box19941_17_gram290_run0_eq : (box19941_17_gram286_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram290_run0 := by decide +kernel

private theorem box19941_17_gram290_run : box19941_17_gram286_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram290_run0 :=
  box19941_17_gram290_run0_eq

def box19941_17_gram290 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram290_checked : box19941_17_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram286_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram290_run (by decide +kernel)

def box19941_17_gram286 : Tree 12 := .split 2 0x435154b1 1 11 (130764995520142) box19941_17_gram287 box19941_17_gram290
private theorem box19941_17_gram286_checked : box19941_17_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram285_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram286_run box19941_17_gram286_left_eq box19941_17_gram286_right_eq box19941_17_gram287_checked box19941_17_gram290_checked

private def box19941_17_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram285_right.bind (run row19941Orientation.signs 27 0x74bab6a7b74174baa67464b1b74174bab6a7a67464b1b671b74174bab6a7a674b74174bab073b741b34174ba70b44351b74174ba54b1))).map Grid.toRows)
private def box19941_17_gram291_run0 : Option (Grid 12) := box19941_17_gram291_run0Rows.map Grid.ofRows
private theorem box19941_17_gram291_run0_eq : (box19941_17_gram285_right.bind (run row19941Orientation.signs 27 0x74bab6a7b74174baa67464b1b74174bab6a7a67464b1b671b74174bab6a7a674b74174bab073b741b34174ba70b44351b74174ba54b1)) = box19941_17_gram291_run0 := by decide +kernel

private theorem box19941_17_gram291_run : box19941_17_gram285_right.bind (run row19941Orientation.signs 27 0x74bab6a7b74174baa67464b1b74174bab6a7a67464b1b671b74174bab6a7a674b74174bab073b741b34174ba70b44351b74174ba54b1) = box19941_17_gram291_run0 :=
  box19941_17_gram291_run0_eq

private def box19941_17_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram291_run0 0 0 1 11 (130764995520142) false).map Grid.toRows)
private def box19941_17_gram291_left : Option (Grid 12) := box19941_17_gram291_leftRows.map Grid.ofRows
private theorem box19941_17_gram291_left_eq : splitChild? row19941Orientation.signs box19941_17_gram291_run0 0 0 1 11 (130764995520142) false = box19941_17_gram291_left := by decide +kernel

private def box19941_17_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram291_run0 0 0 1 11 (130764995520142) true).map Grid.toRows)
private def box19941_17_gram291_right : Option (Grid 12) := box19941_17_gram291_rightRows.map Grid.ofRows
private theorem box19941_17_gram291_right_eq : splitChild? row19941Orientation.signs box19941_17_gram291_run0 0 0 1 11 (130764995520142) true = box19941_17_gram291_right := by decide +kernel

private def box19941_17_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram291_left.bind (run row19941Orientation.signs 25 0x105353626352653263b865a775b4b674a674a5b164b1b671b741612074ba71bab6a7a1b4a674605264b154b150b1b671b741))).map Grid.toRows)
private def box19941_17_gram292_run0 : Option (Grid 12) := box19941_17_gram292_run0Rows.map Grid.ofRows
private theorem box19941_17_gram292_run0_eq : (box19941_17_gram291_left.bind (run row19941Orientation.signs 25 0x105353626352653263b865a775b4b674a674a5b164b1b671b741612074ba71bab6a7a1b4a674605264b154b150b1b671b741)) = box19941_17_gram292_run0 := by decide +kernel

private theorem box19941_17_gram292_run : box19941_17_gram291_left.bind (run row19941Orientation.signs 25 0x105353626352653263b865a775b4b674a674a5b164b1b671b741612074ba71bab6a7a1b4a674605264b154b150b1b671b741) = box19941_17_gram292_run0 :=
  box19941_17_gram292_run0_eq

def box19941_17_gram292 : Tree 12 := .close 25 0x105353626352653263b865a775b4b674a674a5b164b1b671b741612074ba71bab6a7a1b4a674605264b154b150b1b671b741
private theorem box19941_17_gram292_checked : box19941_17_gram292.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram291_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram292_run (by decide +kernel)

private def box19941_17_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram291_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram293_run0 : Option (Grid 12) := box19941_17_gram293_run0Rows.map Grid.ofRows
private theorem box19941_17_gram293_run0_eq : (box19941_17_gram291_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram293_run0 := by decide +kernel

private theorem box19941_17_gram293_run : box19941_17_gram291_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram293_run0 :=
  box19941_17_gram293_run0_eq

def box19941_17_gram293 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram293_checked : box19941_17_gram293.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram291_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram293_run (by decide +kernel)

def box19941_17_gram291 : Tree 12 := .split 27 0x74bab6a7b74174baa67464b1b74174bab6a7a67464b1b671b74174bab6a7a674b74174bab073b741b34174ba70b44351b74174ba54b1 1 11 (130764995520142) box19941_17_gram292 box19941_17_gram293
private theorem box19941_17_gram291_checked : box19941_17_gram291.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram285_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram291_run box19941_17_gram291_left_eq box19941_17_gram291_right_eq box19941_17_gram292_checked box19941_17_gram293_checked

def box19941_17_gram285 : Tree 12 := .split 2 0xb051b731 4 11 (91901038730146) box19941_17_gram286 box19941_17_gram291
private theorem box19941_17_gram285_checked : box19941_17_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram284_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram285_run box19941_17_gram285_left_eq box19941_17_gram285_right_eq box19941_17_gram286_checked box19941_17_gram291_checked

private def box19941_17_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram284_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram294_run0 : Option (Grid 12) := box19941_17_gram294_run0Rows.map Grid.ofRows
private theorem box19941_17_gram294_run0_eq : (box19941_17_gram284_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram294_run0 := by decide +kernel

private theorem box19941_17_gram294_run : box19941_17_gram284_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram294_run0 :=
  box19941_17_gram294_run0_eq

def box19941_17_gram294 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram294_checked : box19941_17_gram294.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram294_run (by decide +kernel)

def box19941_17_gram284 : Tree 12 := .split 0 0x0 1 11 (146586598795985) box19941_17_gram285 box19941_17_gram294
private theorem box19941_17_gram284_checked : box19941_17_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram276_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram284_run box19941_17_gram284_left_eq box19941_17_gram284_right_eq box19941_17_gram285_checked box19941_17_gram294_checked

def box19941_17_gram276 : Tree 12 := .split 0 0x0 4 11 (68858685215994) box19941_17_gram277 box19941_17_gram284
private theorem box19941_17_gram276_checked : box19941_17_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram275_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram276_run box19941_17_gram276_left_eq box19941_17_gram276_right_eq box19941_17_gram277_checked box19941_17_gram284_checked

private def box19941_17_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram275_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_17_gram295_run0 : Option (Grid 12) := box19941_17_gram295_run0Rows.map Grid.ofRows
private theorem box19941_17_gram295_run0_eq : (box19941_17_gram275_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_17_gram295_run0 := by decide +kernel

private theorem box19941_17_gram295_run : box19941_17_gram275_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_17_gram295_run0 :=
  box19941_17_gram295_run0_eq

private def box19941_17_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram295_run0 0 0 1 11 (161028099272603) false).map Grid.toRows)
private def box19941_17_gram295_left : Option (Grid 12) := box19941_17_gram295_leftRows.map Grid.ofRows
private theorem box19941_17_gram295_left_eq : splitChild? row19941Orientation.signs box19941_17_gram295_run0 0 0 1 11 (161028099272603) false = box19941_17_gram295_left := by decide +kernel

private def box19941_17_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram295_run0 0 0 1 11 (161028099272603) true).map Grid.toRows)
private def box19941_17_gram295_right : Option (Grid 12) := box19941_17_gram295_rightRows.map Grid.ofRows
private theorem box19941_17_gram295_right_eq : splitChild? row19941Orientation.signs box19941_17_gram295_run0 0 0 1 11 (161028099272603) true = box19941_17_gram295_right := by decide +kernel

private def box19941_17_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram295_left.bind (run row19941Orientation.signs 3 0x708181b0b051))).map Grid.toRows)
private def box19941_17_gram296_run0 : Option (Grid 12) := box19941_17_gram296_run0Rows.map Grid.ofRows
private theorem box19941_17_gram296_run0_eq : (box19941_17_gram295_left.bind (run row19941Orientation.signs 3 0x708181b0b051)) = box19941_17_gram296_run0 := by decide +kernel

private theorem box19941_17_gram296_run : box19941_17_gram295_left.bind (run row19941Orientation.signs 3 0x708181b0b051) = box19941_17_gram296_run0 :=
  box19941_17_gram296_run0_eq

private def box19941_17_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram296_run0 0 0 4 11 (68858685215994) false).map Grid.toRows)
private def box19941_17_gram296_left : Option (Grid 12) := box19941_17_gram296_leftRows.map Grid.ofRows
private theorem box19941_17_gram296_left_eq : splitChild? row19941Orientation.signs box19941_17_gram296_run0 0 0 4 11 (68858685215994) false = box19941_17_gram296_left := by decide +kernel

private def box19941_17_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram296_run0 0 0 4 11 (68858685215994) true).map Grid.toRows)
private def box19941_17_gram296_right : Option (Grid 12) := box19941_17_gram296_rightRows.map Grid.ofRows
private theorem box19941_17_gram296_right_eq : splitChild? row19941Orientation.signs box19941_17_gram296_run0 0 0 4 11 (68858685215994) true = box19941_17_gram296_right := by decide +kernel

private def box19941_17_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram296_left.bind (run row19941Orientation.signs 32 0x3062635260525041403154ba43ba65a775b4b754b354a5b3b7a3a6536532a351632054bab4a574a5a5b4a5b36052a53250b4b35454b3a2b3a2437541a341b04174314231403143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_17_gram297_run0 : Option (Grid 12) := box19941_17_gram297_run0Rows.map Grid.ofRows
private theorem box19941_17_gram297_run0_eq : (box19941_17_gram296_left.bind (run row19941Orientation.signs 32 0x3062635260525041403154ba43ba65a775b4b754b354a5b3b7a3a6536532a351632054bab4a574a5a5b4a5b36052a53250b4b35454b3a2b3a2437541a341b04174314231403143ba43b5a1b454b1)) = box19941_17_gram297_run0 := by decide +kernel

private def box19941_17_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram297_run0.bind (run row19941Orientation.signs 7 0x3062635260525041403154ba43ba))).map Grid.toRows)
private def box19941_17_gram297_run32 : Option (Grid 12) := box19941_17_gram297_run32Rows.map Grid.ofRows
private theorem box19941_17_gram297_run32_eq : (box19941_17_gram297_run0.bind (run row19941Orientation.signs 7 0x3062635260525041403154ba43ba)) = box19941_17_gram297_run32 := by decide +kernel

private theorem box19941_17_gram297_run : box19941_17_gram296_left.bind (run row19941Orientation.signs 39 0x3062635260525041403154ba43ba65a775b4b754b354a5b3b7a3a6536532a351632054bab4a574a5a5b4a5b36052a53250b4b35454b3a2b3a2437541a341b04174314231403143ba43b5a1b454b1) = box19941_17_gram297_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x3062635260525041403154ba43ba65a775b4b754b354a5b3b7a3a6536532a351632054bab4a574a5a5b4a5b36052a53250b4b35454b3a2b3a2437541a341b04174314231403143ba43b5a1b454b1 box19941_17_gram297_run0_eq (box19941_17_gram297_run32_eq)

def box19941_17_gram297 : Tree 12 := .close 39 0x3062635260525041403154ba43ba65a775b4b754b354a5b3b7a3a6536532a351632054bab4a574a5a5b4a5b36052a53250b4b35454b3a2b3a2437541a341b04174314231403143ba43b5a1b454b1
private theorem box19941_17_gram297_checked : box19941_17_gram297.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram296_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram297_run (by decide +kernel)

private def box19941_17_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram296_right.bind (run row19941Orientation.signs 1 0xa2b5))).map Grid.toRows)
private def box19941_17_gram298_run0 : Option (Grid 12) := box19941_17_gram298_run0Rows.map Grid.ofRows
private theorem box19941_17_gram298_run0_eq : (box19941_17_gram296_right.bind (run row19941Orientation.signs 1 0xa2b5)) = box19941_17_gram298_run0 := by decide +kernel

private theorem box19941_17_gram298_run : box19941_17_gram296_right.bind (run row19941Orientation.signs 1 0xa2b5) = box19941_17_gram298_run0 :=
  box19941_17_gram298_run0_eq

private def box19941_17_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram298_run0 0 0 3 11 (-51712890525247) false).map Grid.toRows)
private def box19941_17_gram298_left : Option (Grid 12) := box19941_17_gram298_leftRows.map Grid.ofRows
private theorem box19941_17_gram298_left_eq : splitChild? row19941Orientation.signs box19941_17_gram298_run0 0 0 3 11 (-51712890525247) false = box19941_17_gram298_left := by decide +kernel

private def box19941_17_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram298_run0 0 0 3 11 (-51712890525247) true).map Grid.toRows)
private def box19941_17_gram298_right : Option (Grid 12) := box19941_17_gram298_rightRows.map Grid.ofRows
private theorem box19941_17_gram298_right_eq : splitChild? row19941Orientation.signs box19941_17_gram298_run0 0 0 3 11 (-51712890525247) true = box19941_17_gram298_right := by decide +kernel

private def box19941_17_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram298_left.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_17_gram299_run0 : Option (Grid 12) := box19941_17_gram299_run0Rows.map Grid.ofRows
private theorem box19941_17_gram299_run0_eq : (box19941_17_gram298_left.bind (run row19941Orientation.signs 1 0xb253)) = box19941_17_gram299_run0 := by decide +kernel

private theorem box19941_17_gram299_run : box19941_17_gram298_left.bind (run row19941Orientation.signs 1 0xb253) = box19941_17_gram299_run0 :=
  box19941_17_gram299_run0_eq

private def box19941_17_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram299_run0 0 0 4 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram299_left : Option (Grid 12) := box19941_17_gram299_leftRows.map Grid.ofRows
private theorem box19941_17_gram299_left_eq : splitChild? row19941Orientation.signs box19941_17_gram299_run0 0 0 4 11 (91901038730146) false = box19941_17_gram299_left := by decide +kernel

private def box19941_17_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram299_run0 0 0 4 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram299_right : Option (Grid 12) := box19941_17_gram299_rightRows.map Grid.ofRows
private theorem box19941_17_gram299_right_eq : splitChild? row19941Orientation.signs box19941_17_gram299_run0 0 0 4 11 (91901038730146) true = box19941_17_gram299_right := by decide +kernel

private def box19941_17_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram299_left.bind (run row19941Orientation.signs 11 0xa351a5b37541a3414031743043ba43b5a5b4a1b454b1))).map Grid.toRows)
private def box19941_17_gram300_run0 : Option (Grid 12) := box19941_17_gram300_run0Rows.map Grid.ofRows
private theorem box19941_17_gram300_run0_eq : (box19941_17_gram299_left.bind (run row19941Orientation.signs 11 0xa351a5b37541a3414031743043ba43b5a5b4a1b454b1)) = box19941_17_gram300_run0 := by decide +kernel

private theorem box19941_17_gram300_run : box19941_17_gram299_left.bind (run row19941Orientation.signs 11 0xa351a5b37541a3414031743043ba43b5a5b4a1b454b1) = box19941_17_gram300_run0 :=
  box19941_17_gram300_run0_eq

private def box19941_17_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram300_run0 0 0 1 11 (137985745758451) false).map Grid.toRows)
private def box19941_17_gram300_left : Option (Grid 12) := box19941_17_gram300_leftRows.map Grid.ofRows
private theorem box19941_17_gram300_left_eq : splitChild? row19941Orientation.signs box19941_17_gram300_run0 0 0 1 11 (137985745758451) false = box19941_17_gram300_left := by decide +kernel

private def box19941_17_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram300_run0 0 0 1 11 (137985745758451) true).map Grid.toRows)
private def box19941_17_gram300_right : Option (Grid 12) := box19941_17_gram300_rightRows.map Grid.ofRows
private theorem box19941_17_gram300_right_eq : splitChild? row19941Orientation.signs box19941_17_gram300_run0 0 0 1 11 (137985745758451) true = box19941_17_gram300_right := by decide +kernel

private def box19941_17_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram300_left.bind (run row19941Orientation.signs 32 0x536263526320321065a721b575b4b754a653b25360526532504140316320321021b574a575b4b754b253605243515041403143b02130321021b574a554b1b051))).map Grid.toRows)
private def box19941_17_gram301_run0 : Option (Grid 12) := box19941_17_gram301_run0Rows.map Grid.ofRows
private theorem box19941_17_gram301_run0_eq : (box19941_17_gram300_left.bind (run row19941Orientation.signs 32 0x536263526320321065a721b575b4b754a653b25360526532504140316320321021b574a575b4b754b253605243515041403143b02130321021b574a554b1b051)) = box19941_17_gram301_run0 := by decide +kernel

private theorem box19941_17_gram301_run : box19941_17_gram300_left.bind (run row19941Orientation.signs 32 0x536263526320321065a721b575b4b754a653b25360526532504140316320321021b574a575b4b754b253605243515041403143b02130321021b574a554b1b051) = box19941_17_gram301_run0 :=
  box19941_17_gram301_run0_eq

def box19941_17_gram301 : Tree 12 := .close 32 0x536263526320321065a721b575b4b754a653b25360526532504140316320321021b574a575b4b754b253605243515041403143b02130321021b574a554b1b051
private theorem box19941_17_gram301_checked : box19941_17_gram301.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram300_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram301_run (by decide +kernel)

private def box19941_17_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram300_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351b3414031632043ba74a5a5b4a1b4a5b3605254b150b1b051b341b041))).map Grid.toRows)
private def box19941_17_gram302_run0 : Option (Grid 12) := box19941_17_gram302_run0Rows.map Grid.ofRows
private theorem box19941_17_gram302_run0_eq : (box19941_17_gram300_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351b3414031632043ba74a5a5b4a1b4a5b3605254b150b1b051b341b041)) = box19941_17_gram302_run0 := by decide +kernel

private theorem box19941_17_gram302_run : box19941_17_gram300_right.bind (run row19941Orientation.signs 26 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351b3414031632043ba74a5a5b4a1b4a5b3605254b150b1b051b341b041) = box19941_17_gram302_run0 :=
  box19941_17_gram302_run0_eq

def box19941_17_gram302 : Tree 12 := .close 26 0x30626352605265a775b450b4b754a5b3b7a3a6536532a351b3414031632043ba74a5a5b4a1b4a5b3605254b150b1b051b341b041
private theorem box19941_17_gram302_checked : box19941_17_gram302.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram300_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram302_run (by decide +kernel)

def box19941_17_gram300 : Tree 12 := .split 11 0xa351a5b37541a3414031743043ba43b5a5b4a1b454b1 1 11 (137985745758451) box19941_17_gram301 box19941_17_gram302
private theorem box19941_17_gram300_checked : box19941_17_gram300.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram299_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram300_run box19941_17_gram300_left_eq box19941_17_gram300_right_eq box19941_17_gram301_checked box19941_17_gram302_checked

private def box19941_17_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram299_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1))).map Grid.toRows)
private def box19941_17_gram303_run0 : Option (Grid 12) := box19941_17_gram303_run0Rows.map Grid.ofRows
private theorem box19941_17_gram303_run0_eq : (box19941_17_gram299_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1)) = box19941_17_gram303_run0 := by decide +kernel

private theorem box19941_17_gram303_run : box19941_17_gram299_right.bind (run row19941Orientation.signs 4 0x435143baa5b454b1) = box19941_17_gram303_run0 :=
  box19941_17_gram303_run0_eq

private def box19941_17_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram303_run0 0 0 1 11 (137985745758451) false).map Grid.toRows)
private def box19941_17_gram303_left : Option (Grid 12) := box19941_17_gram303_leftRows.map Grid.ofRows
private theorem box19941_17_gram303_left_eq : splitChild? row19941Orientation.signs box19941_17_gram303_run0 0 0 1 11 (137985745758451) false = box19941_17_gram303_left := by decide +kernel

private def box19941_17_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram303_run0 0 0 1 11 (137985745758451) true).map Grid.toRows)
private def box19941_17_gram303_right : Option (Grid 12) := box19941_17_gram303_rightRows.map Grid.ofRows
private theorem box19941_17_gram303_right_eq : splitChild? row19941Orientation.signs box19941_17_gram303_run0 0 0 1 11 (137985745758451) true = box19941_17_gram303_right := by decide +kernel

private def box19941_17_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram303_left.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b487b3a5b3b683b253615360526032b741502121306320321074bab7302130321021b570b4b754a354b2537541403143b081b0321074ba21b5a1b454b1b051b721))).map Grid.toRows)
private def box19941_17_gram304_run0 : Option (Grid 12) := box19941_17_gram304_run0Rows.map Grid.ofRows
private theorem box19941_17_gram304_run0_eq : (box19941_17_gram303_left.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b487b3a5b3b683b253615360526032b741502121306320321074bab7302130321021b570b4b754a354b2537541403143b081b0321074ba21b5a1b454b1b051b721)) = box19941_17_gram304_run0 := by decide +kernel

private def box19941_17_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram304_run0.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b4))).map Grid.toRows)
private def box19941_17_gram304_run32 : Option (Grid 12) := box19941_17_gram304_run32Rows.map Grid.ofRows
private theorem box19941_17_gram304_run32_eq : (box19941_17_gram304_run0.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b4)) = box19941_17_gram304_run32 := by decide +kernel

private def box19941_17_gram304_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram304_run32.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b74161203210))).map Grid.toRows)
private def box19941_17_gram304_run64 : Option (Grid 12) := box19941_17_gram304_run64Rows.map Grid.ofRows
private theorem box19941_17_gram304_run64_eq : (box19941_17_gram304_run32.bind (run row19941Orientation.signs 32 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b74161203210)) = box19941_17_gram304_run64 := by decide +kernel

private def box19941_17_gram304_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram304_run64.bind (run row19941Orientation.signs 2 0x21baa276))).map Grid.toRows)
private def box19941_17_gram304_run96 : Option (Grid 12) := box19941_17_gram304_run96Rows.map Grid.ofRows
private theorem box19941_17_gram304_run96_eq : (box19941_17_gram304_run64.bind (run row19941Orientation.signs 2 0x21baa276)) = box19941_17_gram304_run96 := by decide +kernel

private theorem box19941_17_gram304_run : box19941_17_gram303_left.bind (run row19941Orientation.signs 98 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b487b3a5b3b683b253615360526032b741502121306320321074bab7302130321021b570b4b754a354b2537541403143b081b0321074ba21b5a1b454b1b051b721) = box19941_17_gram304_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b487b3a5b3b683b253615360526032b741502121306320321074bab7302130321021b570b4b754a354b2537541403143b081b0321074ba21b5a1b454b1b051b721 box19941_17_gram304_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b4 box19941_17_gram304_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b74161203210 box19941_17_gram304_run64_eq (box19941_17_gram304_run96_eq)))

def box19941_17_gram304 : Tree 12 := .close 98 0x21baa2767294a2b392b39783a653b25372535362653242b163912130321074ba93b865a7429621b575b4b974a674917487b3a5b392b39783b25364b1b671b7416120321074ba93b8b6a721b5a375937575b495a491a4b974a974a674957487b3a5b3b25361536052603264b19781b671b7415021213063206120321074ba21b5a37575b487b3a5b3b683b253615360526032b741502121306320321074bab7302130321021b570b4b754a354b2537541403143b081b0321074ba21b5a1b454b1b051b721
private theorem box19941_17_gram304_checked : box19941_17_gram304.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram303_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram304_run (by decide +kernel)

private def box19941_17_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram303_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653263816571612074baa354a5b36153605263814351a3415041403143b043baa1b481b354b1b051b341b041b731))).map Grid.toRows)
private def box19941_17_gram305_run0 : Option (Grid 12) := box19941_17_gram305_run0Rows.map Grid.ofRows
private theorem box19941_17_gram305_run0_eq : (box19941_17_gram303_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653263816571612074baa354a5b36153605263814351a3415041403143b043baa1b481b354b1b051b341b041b731)) = box19941_17_gram305_run0 := by decide +kernel

private theorem box19941_17_gram305_run : box19941_17_gram303_right.bind (run row19941Orientation.signs 29 0x5362635265a775b4a5b3a653653263816571612074baa354a5b36153605263814351a3415041403143b043baa1b481b354b1b051b341b041b731) = box19941_17_gram305_run0 :=
  box19941_17_gram305_run0_eq

def box19941_17_gram305 : Tree 12 := .close 29 0x5362635265a775b4a5b3a653653263816571612074baa354a5b36153605263814351a3415041403143b043baa1b481b354b1b051b341b041b731
private theorem box19941_17_gram305_checked : box19941_17_gram305.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram303_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram305_run (by decide +kernel)

def box19941_17_gram303 : Tree 12 := .split 4 0x435143baa5b454b1 1 11 (137985745758451) box19941_17_gram304 box19941_17_gram305
private theorem box19941_17_gram303_checked : box19941_17_gram303.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram299_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram303_run box19941_17_gram303_left_eq box19941_17_gram303_right_eq box19941_17_gram304_checked box19941_17_gram305_checked

def box19941_17_gram299 : Tree 12 := .split 1 0xb253 4 11 (91901038730146) box19941_17_gram300 box19941_17_gram303
private theorem box19941_17_gram299_checked : box19941_17_gram299.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram298_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram299_run box19941_17_gram299_left_eq box19941_17_gram299_right_eq box19941_17_gram300_checked box19941_17_gram303_checked

private def box19941_17_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram298_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253))).map Grid.toRows)
private def box19941_17_gram306_run0 : Option (Grid 12) := box19941_17_gram306_run0Rows.map Grid.ofRows
private theorem box19941_17_gram306_run0_eq : (box19941_17_gram298_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253)) = box19941_17_gram306_run0 := by decide +kernel

private theorem box19941_17_gram306_run : box19941_17_gram298_right.bind (run row19941Orientation.signs 9 0x632063b260b2b67132b0b730b683b083b253) = box19941_17_gram306_run0 :=
  box19941_17_gram306_run0_eq

def box19941_17_gram306 : Tree 12 := .close 9 0x632063b260b2b67132b0b730b683b083b253
private theorem box19941_17_gram306_checked : box19941_17_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram298_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram306_run (by decide +kernel)

def box19941_17_gram298 : Tree 12 := .split 1 0xa2b5 3 11 (-51712890525247) box19941_17_gram299 box19941_17_gram306
private theorem box19941_17_gram298_checked : box19941_17_gram298.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram296_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram298_run box19941_17_gram298_left_eq box19941_17_gram298_right_eq box19941_17_gram299_checked box19941_17_gram306_checked

def box19941_17_gram296 : Tree 12 := .split 3 0x708181b0b051 4 11 (68858685215994) box19941_17_gram297 box19941_17_gram298
private theorem box19941_17_gram296_checked : box19941_17_gram296.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram295_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram296_run box19941_17_gram296_left_eq box19941_17_gram296_right_eq box19941_17_gram297_checked box19941_17_gram298_checked

private def box19941_17_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram295_right.bind (run row19941Orientation.signs 16 0x6153a5326320a2b3a34143ba43b5a2b5a5b4a1b4b25354b1b451b351b051b731))).map Grid.toRows)
private def box19941_17_gram307_run0 : Option (Grid 12) := box19941_17_gram307_run0Rows.map Grid.ofRows
private theorem box19941_17_gram307_run0_eq : (box19941_17_gram295_right.bind (run row19941Orientation.signs 16 0x6153a5326320a2b3a34143ba43b5a2b5a5b4a1b4b25354b1b451b351b051b731)) = box19941_17_gram307_run0 := by decide +kernel

private theorem box19941_17_gram307_run : box19941_17_gram295_right.bind (run row19941Orientation.signs 16 0x6153a5326320a2b3a34143ba43b5a2b5a5b4a1b4b25354b1b451b351b051b731) = box19941_17_gram307_run0 :=
  box19941_17_gram307_run0_eq

private def box19941_17_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram307_run0 0 0 4 11 (87550331154659) false).map Grid.toRows)
private def box19941_17_gram307_left : Option (Grid 12) := box19941_17_gram307_leftRows.map Grid.ofRows
private theorem box19941_17_gram307_left_eq : splitChild? row19941Orientation.signs box19941_17_gram307_run0 0 0 4 11 (87550331154659) false = box19941_17_gram307_left := by decide +kernel

private def box19941_17_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram307_run0 0 0 4 11 (87550331154659) true).map Grid.toRows)
private def box19941_17_gram307_right : Option (Grid 12) := box19941_17_gram307_rightRows.map Grid.ofRows
private theorem box19941_17_gram307_right_eq : splitChild? row19941Orientation.signs box19941_17_gram307_run0 0 0 4 11 (87550331154659) true = box19941_17_gram307_right := by decide +kernel

private def box19941_17_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram307_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4))).map Grid.toRows)
private def box19941_17_gram308_run0 : Option (Grid 12) := box19941_17_gram308_run0Rows.map Grid.ofRows
private theorem box19941_17_gram308_run0_eq : (box19941_17_gram307_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4)) = box19941_17_gram308_run0 := by decide +kernel

private theorem box19941_17_gram308_run : box19941_17_gram307_left.bind (run row19941Orientation.signs 6 0xa5b3b341a341a53143baa1b4) = box19941_17_gram308_run0 :=
  box19941_17_gram308_run0_eq

def box19941_17_gram308 : Tree 12 := .close 6 0xa5b3b341a341a53143baa1b4
private theorem box19941_17_gram308_checked : box19941_17_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram307_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram308_run (by decide +kernel)

private def box19941_17_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram307_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b450b475a4a5b3b7a3a65365326381b081a351b34174ba43baa1b4a5b381b3b341))).map Grid.toRows)
private def box19941_17_gram309_run0 : Option (Grid 12) := box19941_17_gram309_run0Rows.map Grid.ofRows
private theorem box19941_17_gram309_run0_eq : (box19941_17_gram307_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b450b475a4a5b3b7a3a65365326381b081a351b34174ba43baa1b4a5b381b3b341)) = box19941_17_gram309_run0 := by decide +kernel

private theorem box19941_17_gram309_run : box19941_17_gram307_right.bind (run row19941Orientation.signs 21 0x30626352605265a775b450b475a4a5b3b7a3a65365326381b081a351b34174ba43baa1b4a5b381b3b341) = box19941_17_gram309_run0 :=
  box19941_17_gram309_run0_eq

def box19941_17_gram309 : Tree 12 := .close 21 0x30626352605265a775b450b475a4a5b3b7a3a65365326381b081a351b34174ba43baa1b4a5b381b3b341
private theorem box19941_17_gram309_checked : box19941_17_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram307_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram309_run (by decide +kernel)

def box19941_17_gram307 : Tree 12 := .split 16 0x6153a5326320a2b3a34143ba43b5a2b5a5b4a1b4b25354b1b451b351b051b731 4 11 (87550331154659) box19941_17_gram308 box19941_17_gram309
private theorem box19941_17_gram307_checked : box19941_17_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram295_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram307_run box19941_17_gram307_left_eq box19941_17_gram307_right_eq box19941_17_gram308_checked box19941_17_gram309_checked

def box19941_17_gram295 : Tree 12 := .split 2 0xb083b253 1 11 (161028099272603) box19941_17_gram296 box19941_17_gram307
private theorem box19941_17_gram295_checked : box19941_17_gram295.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram275_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram295_run box19941_17_gram295_left_eq box19941_17_gram295_right_eq box19941_17_gram296_checked box19941_17_gram307_checked

def box19941_17_gram275 : Tree 12 := .split 0 0x0 3 11 (-80651802862803) box19941_17_gram276 box19941_17_gram295
theorem box19941_17_gram275_checked : box19941_17_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram275_run box19941_17_gram275_left_eq box19941_17_gram275_right_eq box19941_17_gram276_checked box19941_17_gram295_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
