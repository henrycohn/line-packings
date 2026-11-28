module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12313_4_start : Option (Grid 12) := box12313_4_startRows.map Grid.ofRows
private theorem box12313_4_start_eq : (some (angleStart row12313Pattern row12313Cuts (205265626766245, 205635062673177))) = box12313_4_start := by decide +kernel

private def box12313_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_start.bind (run row12313Orientation.signs 4 0x3210213032102130))).map Grid.toRows)
private def box12313_4_gram0_run0 : Option (Grid 12) := box12313_4_gram0_run0Rows.map Grid.ofRows
private theorem box12313_4_gram0_run0_eq : (box12313_4_start.bind (run row12313Orientation.signs 4 0x3210213032102130)) = box12313_4_gram0_run0 := by decide +kernel

private theorem box12313_4_gram0_run : box12313_4_start.bind (run row12313Orientation.signs 4 0x3210213032102130) = box12313_4_gram0_run0 :=
  box12313_4_gram0_run0_eq

private def box12313_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram0_run0 0 0 6 11 (-111770001300544) false).map Grid.toRows)
private def box12313_4_gram0_left : Option (Grid 12) := box12313_4_gram0_leftRows.map Grid.ofRows
private theorem box12313_4_gram0_left_eq : splitChild? row12313Orientation.signs box12313_4_gram0_run0 0 0 6 11 (-111770001300544) false = box12313_4_gram0_left := by decide +kernel

private def box12313_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram0_run0 0 0 6 11 (-111770001300544) true).map Grid.toRows)
private def box12313_4_gram0_right : Option (Grid 12) := box12313_4_gram0_rightRows.map Grid.ofRows
private theorem box12313_4_gram0_right_eq : splitChild? row12313Orientation.signs box12313_4_gram0_run0 0 0 6 11 (-111770001300544) true = box12313_4_gram0_right := by decide +kernel

private def box12313_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b682b6b386))).map Grid.toRows)
private def box12313_4_gram1_run0 : Option (Grid 12) := box12313_4_gram1_run0Rows.map Grid.ofRows
private theorem box12313_4_gram1_run0_eq : (box12313_4_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b682b6b386)) = box12313_4_gram1_run0 := by decide +kernel

private theorem box12313_4_gram1_run : box12313_4_gram0_left.bind (run row12313Orientation.signs 4 0x64ba85b682b6b386) = box12313_4_gram1_run0 :=
  box12313_4_gram1_run0_eq

private def box12313_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram1_run0 0 0 9 11 (-81782999132097) false).map Grid.toRows)
private def box12313_4_gram1_left : Option (Grid 12) := box12313_4_gram1_leftRows.map Grid.ofRows
private theorem box12313_4_gram1_left_eq : splitChild? row12313Orientation.signs box12313_4_gram1_run0 0 0 9 11 (-81782999132097) false = box12313_4_gram1_left := by decide +kernel

private def box12313_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram1_run0 0 0 9 11 (-81782999132097) true).map Grid.toRows)
private def box12313_4_gram1_right : Option (Grid 12) := box12313_4_gram1_rightRows.map Grid.ofRows
private theorem box12313_4_gram1_right_eq : splitChild? row12313Orientation.signs box12313_4_gram1_run0 0 0 9 11 (-81782999132097) true = box12313_4_gram1_right := by decide +kernel

private def box12313_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram1_left.bind (run row12313Orientation.signs 19 0xa17661a4618381a2a1422130a7b9a197a7b6429632868295a9646173a7b964b963b7b69792b6))).map Grid.toRows)
private def box12313_4_gram2_run0 : Option (Grid 12) := box12313_4_gram2_run0Rows.map Grid.ofRows
private theorem box12313_4_gram2_run0_eq : (box12313_4_gram1_left.bind (run row12313Orientation.signs 19 0xa17661a4618381a2a1422130a7b9a197a7b6429632868295a9646173a7b964b963b7b69792b6)) = box12313_4_gram2_run0 := by decide +kernel

private theorem box12313_4_gram2_run : box12313_4_gram1_left.bind (run row12313Orientation.signs 19 0xa17661a4618381a2a1422130a7b9a197a7b6429632868295a9646173a7b964b963b7b69792b6) = box12313_4_gram2_run0 :=
  box12313_4_gram2_run0_eq

def box12313_4_gram2 : Tree 12 := .close 19 0xa17661a4618381a2a1422130a7b9a197a7b6429632868295a9646173a7b964b963b7b69792b6
private theorem box12313_4_gram2_checked : box12313_4_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram2_run (by decide +kernel)

private def box12313_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram1_right.bind (run row12313Orientation.signs 30 0x92b64296b68251424251213051203210328650868295608251422130321092b642963286b6828295213092b63286b68263b78295926565b885b964b9))).map Grid.toRows)
private def box12313_4_gram3_run0 : Option (Grid 12) := box12313_4_gram3_run0Rows.map Grid.ofRows
private theorem box12313_4_gram3_run0_eq : (box12313_4_gram1_right.bind (run row12313Orientation.signs 30 0x92b64296b68251424251213051203210328650868295608251422130321092b642963286b6828295213092b63286b68263b78295926565b885b964b9)) = box12313_4_gram3_run0 := by decide +kernel

private theorem box12313_4_gram3_run : box12313_4_gram1_right.bind (run row12313Orientation.signs 30 0x92b64296b68251424251213051203210328650868295608251422130321092b642963286b6828295213092b63286b68263b78295926565b885b964b9) = box12313_4_gram3_run0 :=
  box12313_4_gram3_run0_eq

private def box12313_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram3_run0 0 0 9 11 (-49843969530004) false).map Grid.toRows)
private def box12313_4_gram3_left : Option (Grid 12) := box12313_4_gram3_leftRows.map Grid.ofRows
private theorem box12313_4_gram3_left_eq : splitChild? row12313Orientation.signs box12313_4_gram3_run0 0 0 9 11 (-49843969530004) false = box12313_4_gram3_left := by decide +kernel

private def box12313_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram3_run0 0 0 9 11 (-49843969530004) true).map Grid.toRows)
private def box12313_4_gram3_right : Option (Grid 12) := box12313_4_gram3_rightRows.map Grid.ofRows
private theorem box12313_4_gram3_right_eq : splitChild? row12313Orientation.signs box12313_4_gram3_run0 0 0 9 11 (-49843969530004) true = box12313_4_gram3_right := by decide +kernel

private def box12313_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram3_left.bind (run row12313Orientation.signs 30 0x51745142425121305120321074a642963286508682955142425121305120321085b965b974b964b9a7b692b632865086829560825142425121303210))).map Grid.toRows)
private def box12313_4_gram4_run0 : Option (Grid 12) := box12313_4_gram4_run0Rows.map Grid.ofRows
private theorem box12313_4_gram4_run0_eq : (box12313_4_gram3_left.bind (run row12313Orientation.signs 30 0x51745142425121305120321074a642963286508682955142425121305120321085b965b974b964b9a7b692b632865086829560825142425121303210)) = box12313_4_gram4_run0 := by decide +kernel

private theorem box12313_4_gram4_run : box12313_4_gram3_left.bind (run row12313Orientation.signs 30 0x51745142425121305120321074a642963286508682955142425121305120321085b965b974b964b9a7b692b632865086829560825142425121303210) = box12313_4_gram4_run0 :=
  box12313_4_gram4_run0_eq

def box12313_4_gram4 : Tree 12 := .close 30 0x51745142425121305120321074a642963286508682955142425121305120321085b965b974b964b9a7b692b632865086829560825142425121303210
private theorem box12313_4_gram4_checked : box12313_4_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram4_run (by decide +kernel)

private def box12313_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram3_right.bind (run row12313Orientation.signs 1 0xb895))).map Grid.toRows)
private def box12313_4_gram5_run0 : Option (Grid 12) := box12313_4_gram5_run0Rows.map Grid.ofRows
private theorem box12313_4_gram5_run0_eq : (box12313_4_gram3_right.bind (run row12313Orientation.signs 1 0xb895)) = box12313_4_gram5_run0 := by decide +kernel

private theorem box12313_4_gram5_run : box12313_4_gram3_right.bind (run row12313Orientation.signs 1 0xb895) = box12313_4_gram5_run0 :=
  box12313_4_gram5_run0_eq

def box12313_4_gram5 : Tree 12 := .close 1 0xb895
private theorem box12313_4_gram5_checked : box12313_4_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram5_run (by decide +kernel)

def box12313_4_gram3 : Tree 12 := .split 30 0x92b64296b68251424251213051203210328650868295608251422130321092b642963286b6828295213092b63286b68263b78295926565b885b964b9 9 11 (-49843969530004) box12313_4_gram4 box12313_4_gram5
private theorem box12313_4_gram3_checked : box12313_4_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram3_run box12313_4_gram3_left_eq box12313_4_gram3_right_eq box12313_4_gram4_checked box12313_4_gram5_checked

def box12313_4_gram1 : Tree 12 := .split 4 0x64ba85b682b6b386 9 11 (-81782999132097) box12313_4_gram2 box12313_4_gram3
private theorem box12313_4_gram1_checked : box12313_4_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_4_gram1_run box12313_4_gram1_left_eq box12313_4_gram1_right_eq box12313_4_gram2_checked box12313_4_gram3_checked

private theorem box12313_4_gram6_run : box12313_4_gram0_right.bind (run row12313Orientation.signs 0 0x0) = box12313_4_gram0_right :=
  run_from_zero row12313Orientation.signs 0 box12313_4_gram0_right

private def box12313_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram0_right 0 0 9 11 (-111770001300544) false).map Grid.toRows)
private def box12313_4_gram6_left : Option (Grid 12) := box12313_4_gram6_leftRows.map Grid.ofRows
private theorem box12313_4_gram6_left_eq : splitChild? row12313Orientation.signs box12313_4_gram0_right 0 0 9 11 (-111770001300544) false = box12313_4_gram6_left := by decide +kernel

private def box12313_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram0_right 0 0 9 11 (-111770001300544) true).map Grid.toRows)
private def box12313_4_gram6_right : Option (Grid 12) := box12313_4_gram6_rightRows.map Grid.ofRows
private theorem box12313_4_gram6_right_eq : splitChild? row12313Orientation.signs box12313_4_gram0_right 0 0 9 11 (-111770001300544) true = box12313_4_gram6_right := by decide +kernel

private def box12313_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5))).map Grid.toRows)
private def box12313_4_gram7_run0 : Option (Grid 12) := box12313_4_gram7_run0Rows.map Grid.ofRows
private theorem box12313_4_gram7_run0_eq : (box12313_4_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5)) = box12313_4_gram7_run0 := by decide +kernel

private theorem box12313_4_gram7_run : box12313_4_gram6_left.bind (run row12313Orientation.signs 3 0xb398b39792b5) = box12313_4_gram7_run0 :=
  box12313_4_gram7_run0_eq

private def box12313_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram7_run0 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12313_4_gram7_left : Option (Grid 12) := box12313_4_gram7_leftRows.map Grid.ofRows
private theorem box12313_4_gram7_left_eq : splitChild? row12313Orientation.signs box12313_4_gram7_run0 0 0 6 11 (-64837470614227) false = box12313_4_gram7_left := by decide +kernel

private def box12313_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram7_run0 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12313_4_gram7_right : Option (Grid 12) := box12313_4_gram7_rightRows.map Grid.ofRows
private theorem box12313_4_gram7_right_eq : splitChild? row12313Orientation.signs box12313_4_gram7_run0 0 0 6 11 (-64837470614227) true = box12313_4_gram7_right := by decide +kernel

private def box12313_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram7_left.bind (run row12313Orientation.signs 22 0x51949174517451422130321074b932a993b8b974213032a9a39774a6429664b993b8a3b7a9b6a7b692b6b986))).map Grid.toRows)
private def box12313_4_gram8_run0 : Option (Grid 12) := box12313_4_gram8_run0Rows.map Grid.ofRows
private theorem box12313_4_gram8_run0_eq : (box12313_4_gram7_left.bind (run row12313Orientation.signs 22 0x51949174517451422130321074b932a993b8b974213032a9a39774a6429664b993b8a3b7a9b6a7b692b6b986)) = box12313_4_gram8_run0 := by decide +kernel

private theorem box12313_4_gram8_run : box12313_4_gram7_left.bind (run row12313Orientation.signs 22 0x51949174517451422130321074b932a993b8b974213032a9a39774a6429664b993b8a3b7a9b6a7b692b6b986) = box12313_4_gram8_run0 :=
  box12313_4_gram8_run0_eq

def box12313_4_gram8 : Tree 12 := .close 22 0x51949174517451422130321074b932a993b8b974213032a9a39774a6429664b993b8a3b7a9b6a7b692b6b986
private theorem box12313_4_gram8_checked : box12313_4_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram8_run (by decide +kernel)

private def box12313_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram7_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6))).map Grid.toRows)
private def box12313_4_gram9_run0 : Option (Grid 12) := box12313_4_gram9_run0Rows.map Grid.ofRows
private theorem box12313_4_gram9_run0_eq : (box12313_4_gram7_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6)) = box12313_4_gram9_run0 := by decide +kernel

private theorem box12313_4_gram9_run : box12313_4_gram7_right.bind (run row12313Orientation.signs 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6) = box12313_4_gram9_run0 :=
  box12313_4_gram9_run0_eq

def box12313_4_gram9 : Tree 12 := .close 12 0x312032a882b682b5b29592a393b8a9b7a3b7b9a7b6a7a7b6
private theorem box12313_4_gram9_checked : box12313_4_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram9_run (by decide +kernel)

def box12313_4_gram7 : Tree 12 := .split 3 0xb398b39792b5 6 11 (-64837470614227) box12313_4_gram8 box12313_4_gram9
private theorem box12313_4_gram7_checked : box12313_4_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box12313_4_gram7_run box12313_4_gram7_left_eq box12313_4_gram7_right_eq box12313_4_gram8_checked box12313_4_gram9_checked

private theorem box12313_4_gram10_run : box12313_4_gram6_right.bind (run row12313Orientation.signs 0 0x0) = box12313_4_gram6_right :=
  run_from_zero row12313Orientation.signs 0 box12313_4_gram6_right

private def box12313_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram6_right 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12313_4_gram10_left : Option (Grid 12) := box12313_4_gram10_leftRows.map Grid.ofRows
private theorem box12313_4_gram10_left_eq : splitChild? row12313Orientation.signs box12313_4_gram6_right 0 0 6 11 (-64837470614227) false = box12313_4_gram10_left := by decide +kernel

private def box12313_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram6_right 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12313_4_gram10_right : Option (Grid 12) := box12313_4_gram10_rightRows.map Grid.ofRows
private theorem box12313_4_gram10_right_eq : splitChild? row12313Orientation.signs box12313_4_gram6_right 0 0 6 11 (-64837470614227) true = box12313_4_gram10_right := by decide +kernel

private def box12313_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386))).map Grid.toRows)
private def box12313_4_gram11_run0 : Option (Grid 12) := box12313_4_gram11_run0Rows.map Grid.ofRows
private theorem box12313_4_gram11_run0_eq : (box12313_4_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386)) = box12313_4_gram11_run0 := by decide +kernel

private theorem box12313_4_gram11_run : box12313_4_gram10_left.bind (run row12313Orientation.signs 2 0xa7b6b386) = box12313_4_gram11_run0 :=
  box12313_4_gram11_run0_eq

private def box12313_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram11_run0 0 0 9 11 (-64837470614227) false).map Grid.toRows)
private def box12313_4_gram11_left : Option (Grid 12) := box12313_4_gram11_leftRows.map Grid.ofRows
private theorem box12313_4_gram11_left_eq : splitChild? row12313Orientation.signs box12313_4_gram11_run0 0 0 9 11 (-64837470614227) false = box12313_4_gram11_left := by decide +kernel

private def box12313_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram11_run0 0 0 9 11 (-64837470614227) true).map Grid.toRows)
private def box12313_4_gram11_right : Option (Grid 12) := box12313_4_gram11_rightRows.map Grid.ofRows
private theorem box12313_4_gram11_right_eq : splitChild? row12313Orientation.signs box12313_4_gram11_run0 0 0 9 11 (-64837470614227) true = box12313_4_gram11_right := by decide +kernel

private theorem box12313_4_gram12_run : box12313_4_gram11_left.bind (run row12313Orientation.signs 0 0x0) = box12313_4_gram11_left :=
  run_from_zero row12313Orientation.signs 0 box12313_4_gram11_left

private def box12313_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram11_left 0 0 6 11 (-88303735957386) false).map Grid.toRows)
private def box12313_4_gram12_left : Option (Grid 12) := box12313_4_gram12_leftRows.map Grid.ofRows
private theorem box12313_4_gram12_left_eq : splitChild? row12313Orientation.signs box12313_4_gram11_left 0 0 6 11 (-88303735957386) false = box12313_4_gram12_left := by decide +kernel

private def box12313_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram11_left 0 0 6 11 (-88303735957386) true).map Grid.toRows)
private def box12313_4_gram12_right : Option (Grid 12) := box12313_4_gram12_rightRows.map Grid.ofRows
private theorem box12313_4_gram12_right_eq : splitChild? row12313Orientation.signs box12313_4_gram11_left 0 0 6 11 (-88303735957386) true = box12313_4_gram12_right := by decide +kernel

private def box12313_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram12_left.bind (run row12313Orientation.signs 7 0xb29593b863b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_4_gram13_run0 : Option (Grid 12) := box12313_4_gram13_run0Rows.map Grid.ofRows
private theorem box12313_4_gram13_run0_eq : (box12313_4_gram12_left.bind (run row12313Orientation.signs 7 0xb29593b863b7a7b692b682b6b386)) = box12313_4_gram13_run0 := by decide +kernel

private theorem box12313_4_gram13_run : box12313_4_gram12_left.bind (run row12313Orientation.signs 7 0xb29593b863b7a7b692b682b6b386) = box12313_4_gram13_run0 :=
  box12313_4_gram13_run0_eq

private def box12313_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram13_run0 0 0 9 11 (-88303735957386) false).map Grid.toRows)
private def box12313_4_gram13_left : Option (Grid 12) := box12313_4_gram13_leftRows.map Grid.ofRows
private theorem box12313_4_gram13_left_eq : splitChild? row12313Orientation.signs box12313_4_gram13_run0 0 0 9 11 (-88303735957386) false = box12313_4_gram13_left := by decide +kernel

private def box12313_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram13_run0 0 0 9 11 (-88303735957386) true).map Grid.toRows)
private def box12313_4_gram13_right : Option (Grid 12) := box12313_4_gram13_rightRows.map Grid.ofRows
private theorem box12313_4_gram13_right_eq : splitChild? row12313Orientation.signs box12313_4_gram13_run0 0 0 9 11 (-88303735957386) true = box12313_4_gram13_right := by decide +kernel

private def box12313_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram13_left.bind (run row12313Orientation.signs 22 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b974b964b9a197a9b692b6))).map Grid.toRows)
private def box12313_4_gram14_run0 : Option (Grid 12) := box12313_4_gram14_run0Rows.map Grid.ofRows
private theorem box12313_4_gram14_run0_eq : (box12313_4_gram13_left.bind (run row12313Orientation.signs 22 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b974b964b9a197a9b692b6)) = box12313_4_gram14_run0 := by decide +kernel

private theorem box12313_4_gram14_run : box12313_4_gram13_left.bind (run row12313Orientation.signs 22 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b974b964b9a197a9b692b6) = box12313_4_gram14_run0 :=
  box12313_4_gram14_run0_eq

def box12313_4_gram14 : Tree 12 := .close 22 0x519491745174514274512130321051a25142213032b8a2b674a64296b295829585b974b964b9a197a9b692b6
private theorem box12313_4_gram14_checked : box12313_4_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram14_run (by decide +kernel)

private def box12313_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram13_right.bind (run row12313Orientation.signs 14 0x403143104031431040314310403143104031437553b874a685b964b9))).map Grid.toRows)
private def box12313_4_gram15_run0 : Option (Grid 12) := box12313_4_gram15_run0Rows.map Grid.ofRows
private theorem box12313_4_gram15_run0_eq : (box12313_4_gram13_right.bind (run row12313Orientation.signs 14 0x403143104031431040314310403143104031437553b874a685b964b9)) = box12313_4_gram15_run0 := by decide +kernel

private theorem box12313_4_gram15_run : box12313_4_gram13_right.bind (run row12313Orientation.signs 14 0x403143104031431040314310403143104031437553b874a685b964b9) = box12313_4_gram15_run0 :=
  box12313_4_gram15_run0_eq

private def box12313_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram15_run0 0 0 9 11 (-76570603285807) false).map Grid.toRows)
private def box12313_4_gram15_left : Option (Grid 12) := box12313_4_gram15_leftRows.map Grid.ofRows
private theorem box12313_4_gram15_left_eq : splitChild? row12313Orientation.signs box12313_4_gram15_run0 0 0 9 11 (-76570603285807) false = box12313_4_gram15_left := by decide +kernel

private def box12313_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram15_run0 0 0 9 11 (-76570603285807) true).map Grid.toRows)
private def box12313_4_gram15_right : Option (Grid 12) := box12313_4_gram15_rightRows.map Grid.ofRows
private theorem box12313_4_gram15_right_eq : splitChild? row12313Orientation.signs box12313_4_gram15_run0 0 0 9 11 (-76570603285807) true = box12313_4_gram15_right := by decide +kernel

private def box12313_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram15_left.bind (run row12313Orientation.signs 18 0xa082a042a280a07670546054a04250424031437553b874a64296829585b965b964b992b6))).map Grid.toRows)
private def box12313_4_gram16_run0 : Option (Grid 12) := box12313_4_gram16_run0Rows.map Grid.ofRows
private theorem box12313_4_gram16_run0_eq : (box12313_4_gram15_left.bind (run row12313Orientation.signs 18 0xa082a042a280a07670546054a04250424031437553b874a64296829585b965b964b992b6)) = box12313_4_gram16_run0 := by decide +kernel

private theorem box12313_4_gram16_run : box12313_4_gram15_left.bind (run row12313Orientation.signs 18 0xa082a042a280a07670546054a04250424031437553b874a64296829585b965b964b992b6) = box12313_4_gram16_run0 :=
  box12313_4_gram16_run0_eq

def box12313_4_gram16 : Tree 12 := .close 18 0xa082a042a280a07670546054a04250424031437553b874a64296829585b965b964b992b6
private theorem box12313_4_gram16_checked : box12313_4_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram16_run (by decide +kernel)

private def box12313_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram15_right.bind (run row12313Orientation.signs 26 0x32412130321032a84375a3942130431053b832b8a3b7a9b674a64296b386a28682954031431086b985b964b9a9b797b640314310))).map Grid.toRows)
private def box12313_4_gram17_run0 : Option (Grid 12) := box12313_4_gram17_run0Rows.map Grid.ofRows
private theorem box12313_4_gram17_run0_eq : (box12313_4_gram15_right.bind (run row12313Orientation.signs 26 0x32412130321032a84375a3942130431053b832b8a3b7a9b674a64296b386a28682954031431086b985b964b9a9b797b640314310)) = box12313_4_gram17_run0 := by decide +kernel

private theorem box12313_4_gram17_run : box12313_4_gram15_right.bind (run row12313Orientation.signs 26 0x32412130321032a84375a3942130431053b832b8a3b7a9b674a64296b386a28682954031431086b985b964b9a9b797b640314310) = box12313_4_gram17_run0 :=
  box12313_4_gram17_run0_eq

def box12313_4_gram17 : Tree 12 := .close 26 0x32412130321032a84375a3942130431053b832b8a3b7a9b674a64296b386a28682954031431086b985b964b9a9b797b640314310
private theorem box12313_4_gram17_checked : box12313_4_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram17_run (by decide +kernel)

def box12313_4_gram15 : Tree 12 := .split 14 0x403143104031431040314310403143104031437553b874a685b964b9 9 11 (-76570603285807) box12313_4_gram16 box12313_4_gram17
private theorem box12313_4_gram15_checked : box12313_4_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram15_run box12313_4_gram15_left_eq box12313_4_gram15_right_eq box12313_4_gram16_checked box12313_4_gram17_checked

def box12313_4_gram13 : Tree 12 := .split 7 0xb29593b863b7a7b692b682b6b386 9 11 (-88303735957386) box12313_4_gram14 box12313_4_gram15
private theorem box12313_4_gram13_checked : box12313_4_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box12313_4_gram13_run box12313_4_gram13_left_eq box12313_4_gram13_right_eq box12313_4_gram14_checked box12313_4_gram15_checked

private def box12313_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6))).map Grid.toRows)
private def box12313_4_gram18_run0 : Option (Grid 12) := box12313_4_gram18_run0Rows.map Grid.ofRows
private theorem box12313_4_gram18_run0_eq : (box12313_4_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6)) = box12313_4_gram18_run0 := by decide +kernel

private theorem box12313_4_gram18_run : box12313_4_gram12_right.bind (run row12313Orientation.signs 2 0xa7b692b6) = box12313_4_gram18_run0 :=
  box12313_4_gram18_run0_eq

private def box12313_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram18_run0 0 0 9 11 (-88303735957386) false).map Grid.toRows)
private def box12313_4_gram18_left : Option (Grid 12) := box12313_4_gram18_leftRows.map Grid.ofRows
private theorem box12313_4_gram18_left_eq : splitChild? row12313Orientation.signs box12313_4_gram18_run0 0 0 9 11 (-88303735957386) false = box12313_4_gram18_left := by decide +kernel

private def box12313_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram18_run0 0 0 9 11 (-88303735957386) true).map Grid.toRows)
private def box12313_4_gram18_right : Option (Grid 12) := box12313_4_gram18_rightRows.map Grid.ofRows
private theorem box12313_4_gram18_right_eq : splitChild? row12313Orientation.signs box12313_4_gram18_run0 0 0 9 11 (-88303735957386) true = box12313_4_gram18_right := by decide +kernel

private def box12313_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram18_left.bind (run row12313Orientation.signs 32 0xb6212130b12061203210b086b29561a4b1a2b0a2b182a182a08260828162a142a0212130612092b832a861a482a3a321a182a1422130321082a321303210213032a84296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_4_gram19_run0 : Option (Grid 12) := box12313_4_gram19_run0Rows.map Grid.ofRows
private theorem box12313_4_gram19_run0_eq : (box12313_4_gram18_left.bind (run row12313Orientation.signs 32 0xb6212130b12061203210b086b29561a4b1a2b0a2b182a182a08260828162a142a0212130612092b832a861a482a3a321a182a1422130321082a321303210213032a84296b295829585b964b9a3b7b39792b6)) = box12313_4_gram19_run0 := by decide +kernel

private def box12313_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram19_run0.bind (run row12313Orientation.signs 9 0xb6212130b12061203210b086b29561a4b1a2))).map Grid.toRows)
private def box12313_4_gram19_run32 : Option (Grid 12) := box12313_4_gram19_run32Rows.map Grid.ofRows
private theorem box12313_4_gram19_run32_eq : (box12313_4_gram19_run0.bind (run row12313Orientation.signs 9 0xb6212130b12061203210b086b29561a4b1a2)) = box12313_4_gram19_run32 := by decide +kernel

private theorem box12313_4_gram19_run : box12313_4_gram18_left.bind (run row12313Orientation.signs 41 0xb6212130b12061203210b086b29561a4b1a2b0a2b182a182a08260828162a142a0212130612092b832a861a482a3a321a182a1422130321082a321303210213032a84296b295829585b964b9a3b7b39792b6) = box12313_4_gram19_run32 :=
  run_from_eq row12313Orientation.signs 32 9 0xb6212130b12061203210b086b29561a4b1a2b0a2b182a182a08260828162a142a0212130612092b832a861a482a3a321a182a1422130321082a321303210213032a84296b295829585b964b9a3b7b39792b6 box12313_4_gram19_run0_eq (box12313_4_gram19_run32_eq)

def box12313_4_gram19 : Tree 12 := .close 41 0xb6212130b12061203210b086b29561a4b1a2b0a2b182a182a08260828162a142a0212130612092b832a861a482a3a321a182a1422130321082a321303210213032a84296b295829585b964b9a3b7b39792b6
private theorem box12313_4_gram19_checked : box12313_4_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram19_run (by decide +kernel)

private def box12313_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram18_right.bind (run row12313Orientation.signs 5 0x53b8829585b9a9b797b6))).map Grid.toRows)
private def box12313_4_gram20_run0 : Option (Grid 12) := box12313_4_gram20_run0Rows.map Grid.ofRows
private theorem box12313_4_gram20_run0_eq : (box12313_4_gram18_right.bind (run row12313Orientation.signs 5 0x53b8829585b9a9b797b6)) = box12313_4_gram20_run0 := by decide +kernel

private theorem box12313_4_gram20_run : box12313_4_gram18_right.bind (run row12313Orientation.signs 5 0x53b8829585b9a9b797b6) = box12313_4_gram20_run0 :=
  box12313_4_gram20_run0_eq

private def box12313_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram20_run0 0 0 6 11 (-76570603285807) false).map Grid.toRows)
private def box12313_4_gram20_left : Option (Grid 12) := box12313_4_gram20_leftRows.map Grid.ofRows
private theorem box12313_4_gram20_left_eq : splitChild? row12313Orientation.signs box12313_4_gram20_run0 0 0 6 11 (-76570603285807) false = box12313_4_gram20_left := by decide +kernel

private def box12313_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram20_run0 0 0 6 11 (-76570603285807) true).map Grid.toRows)
private def box12313_4_gram20_right : Option (Grid 12) := box12313_4_gram20_rightRows.map Grid.ofRows
private theorem box12313_4_gram20_right_eq : splitChild? row12313Orientation.signs box12313_4_gram20_run0 0 0 6 11 (-76570603285807) true = box12313_4_gram20_right := by decide +kernel

private def box12313_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram20_left.bind (run row12313Orientation.signs 32 0x321021b932a8b19792b6a296b29582959175b1a491a45194514292712130321032a8a197a8b6429642a58295729591a4213086b9a5b964b964a932a8a3b7a197a9b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_4_gram21_run0 : Option (Grid 12) := box12313_4_gram21_run0Rows.map Grid.ofRows
private theorem box12313_4_gram21_run0_eq : (box12313_4_gram20_left.bind (run row12313Orientation.signs 32 0x321021b932a8b19792b6a296b29582959175b1a491a45194514292712130321032a8a197a8b6429642a58295729591a4213086b9a5b964b964a932a8a3b7a197a9b6a7b697b692b672b6b386)) = box12313_4_gram21_run0 := by decide +kernel

private def box12313_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram21_run0.bind (run row12313Orientation.signs 6 0x321021b932a8b19792b6a296))).map Grid.toRows)
private def box12313_4_gram21_run32 : Option (Grid 12) := box12313_4_gram21_run32Rows.map Grid.ofRows
private theorem box12313_4_gram21_run32_eq : (box12313_4_gram21_run0.bind (run row12313Orientation.signs 6 0x321021b932a8b19792b6a296)) = box12313_4_gram21_run32 := by decide +kernel

private theorem box12313_4_gram21_run : box12313_4_gram20_left.bind (run row12313Orientation.signs 38 0x321021b932a8b19792b6a296b29582959175b1a491a45194514292712130321032a8a197a8b6429642a58295729591a4213086b9a5b964b964a932a8a3b7a197a9b6a7b697b692b672b6b386) = box12313_4_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 6 0x321021b932a8b19792b6a296b29582959175b1a491a45194514292712130321032a8a197a8b6429642a58295729591a4213086b9a5b964b964a932a8a3b7a197a9b6a7b697b692b672b6b386 box12313_4_gram21_run0_eq (box12313_4_gram21_run32_eq)

def box12313_4_gram21 : Tree 12 := .close 38 0x321021b932a8b19792b6a296b29582959175b1a491a45194514292712130321032a8a197a8b6429642a58295729591a4213086b9a5b964b964a932a8a3b7a197a9b6a7b697b692b672b6b386
private theorem box12313_4_gram21_checked : box12313_4_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram21_run (by decide +kernel)

private def box12313_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram20_right.bind (run row12313Orientation.signs 32 0x54212130321032a85197a37591a451a4536251422130321053a832a863b7a19797a6a596429642a58295926591a4213065b964a965b832a8a3b7a597a9b6a7b692b6))).map Grid.toRows)
private def box12313_4_gram22_run0 : Option (Grid 12) := box12313_4_gram22_run0Rows.map Grid.ofRows
private theorem box12313_4_gram22_run0_eq : (box12313_4_gram20_right.bind (run row12313Orientation.signs 32 0x54212130321032a85197a37591a451a4536251422130321053a832a863b7a19797a6a596429642a58295926591a4213065b964a965b832a8a3b7a597a9b6a7b692b6)) = box12313_4_gram22_run0 := by decide +kernel

private def box12313_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram22_run0.bind (run row12313Orientation.signs 1 0x5421))).map Grid.toRows)
private def box12313_4_gram22_run32 : Option (Grid 12) := box12313_4_gram22_run32Rows.map Grid.ofRows
private theorem box12313_4_gram22_run32_eq : (box12313_4_gram22_run0.bind (run row12313Orientation.signs 1 0x5421)) = box12313_4_gram22_run32 := by decide +kernel

private theorem box12313_4_gram22_run : box12313_4_gram20_right.bind (run row12313Orientation.signs 33 0x54212130321032a85197a37591a451a4536251422130321053a832a863b7a19797a6a596429642a58295926591a4213065b964a965b832a8a3b7a597a9b6a7b692b6) = box12313_4_gram22_run32 :=
  run_from_eq row12313Orientation.signs 32 1 0x54212130321032a85197a37591a451a4536251422130321053a832a863b7a19797a6a596429642a58295926591a4213065b964a965b832a8a3b7a597a9b6a7b692b6 box12313_4_gram22_run0_eq (box12313_4_gram22_run32_eq)

def box12313_4_gram22 : Tree 12 := .close 33 0x54212130321032a85197a37591a451a4536251422130321053a832a863b7a19797a6a596429642a58295926591a4213065b964a965b832a8a3b7a597a9b6a7b692b6
private theorem box12313_4_gram22_checked : box12313_4_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram22_run (by decide +kernel)

def box12313_4_gram20 : Tree 12 := .split 5 0x53b8829585b9a9b797b6 6 11 (-76570603285807) box12313_4_gram21 box12313_4_gram22
private theorem box12313_4_gram20_checked : box12313_4_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram20_run box12313_4_gram20_left_eq box12313_4_gram20_right_eq box12313_4_gram21_checked box12313_4_gram22_checked

def box12313_4_gram18 : Tree 12 := .split 2 0xa7b692b6 9 11 (-88303735957386) box12313_4_gram19 box12313_4_gram20
private theorem box12313_4_gram18_checked : box12313_4_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram18_run box12313_4_gram18_left_eq box12313_4_gram18_right_eq box12313_4_gram19_checked box12313_4_gram20_checked

def box12313_4_gram12 : Tree 12 := .split 0 0x0 6 11 (-88303735957386) box12313_4_gram13 box12313_4_gram18
private theorem box12313_4_gram12_checked : box12313_4_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12313_4_gram12_run box12313_4_gram12_left_eq box12313_4_gram12_right_eq box12313_4_gram13_checked box12313_4_gram18_checked

private def box12313_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram11_right.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b98543756082403185b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7))).map Grid.toRows)
private def box12313_4_gram23_run0 : Option (Grid 12) := box12313_4_gram23_run0Rows.map Grid.ofRows
private theorem box12313_4_gram23_run0_eq : (box12313_4_gram11_right.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b98543756082403185b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7)) = box12313_4_gram23_run0 := by decide +kernel

private def box12313_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram23_run0.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b985))).map Grid.toRows)
private def box12313_4_gram23_run32 : Option (Grid 12) := box12313_4_gram23_run32Rows.map Grid.ofRows
private theorem box12313_4_gram23_run32_eq : (box12313_4_gram23_run0.bind (run row12313Orientation.signs 32 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b985)) = box12313_4_gram23_run32 := by decide +kernel

private def box12313_4_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram23_run32.bind (run row12313Orientation.signs 13 0x43104096437590a4605440a260829052a0425042403142a06480))).map Grid.toRows)
private def box12313_4_gram23_run64 : Option (Grid 12) := box12313_4_gram23_run64Rows.map Grid.ofRows
private theorem box12313_4_gram23_run64_eq : (box12313_4_gram23_run32.bind (run row12313Orientation.signs 13 0x43104096437590a4605440a260829052a0425042403142a06480)) = box12313_4_gram23_run64 := by decide +kernel

private theorem box12313_4_gram23_run : box12313_4_gram11_right.bind (run row12313Orientation.signs 77 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b98543756082403185b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7) = box12313_4_gram23_run64 :=
  run_from_eq row12313Orientation.signs 32 45 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b98543756082403185b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7 box12313_4_gram23_run0_eq (run_from_eq row12313Orientation.signs 32 13 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b985 box12313_4_gram23_run32_eq (box12313_4_gram23_run64_eq))

def box12313_4_gram23 : Tree 12 := .close 77 0x43104096437590a4605440a260829052a0425042403142a064808460431086b965b984a674a642964375608240316480431053b8b387a9b684a674a6a08650868295b985926540316480431087b986b985b965b984b9a076b98543756082403185b965b853b8b38774a68295b9854375926587b986b985b965b964b965b853b8b38774a6b98587b986b985b964b9b98585b98795b98585b9a9b7
private theorem box12313_4_gram23_checked : box12313_4_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram23_run (by decide +kernel)

def box12313_4_gram11 : Tree 12 := .split 2 0xa7b6b386 9 11 (-64837470614227) box12313_4_gram12 box12313_4_gram23
private theorem box12313_4_gram11_checked : box12313_4_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_4_gram11_run box12313_4_gram11_left_eq box12313_4_gram11_right_eq box12313_4_gram12_checked box12313_4_gram23_checked

private def box12313_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram10_right.bind (run row12313Orientation.signs 10 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12313_4_gram24_run0 : Option (Grid 12) := box12313_4_gram24_run0Rows.map Grid.ofRows
private theorem box12313_4_gram24_run0_eq : (box12313_4_gram10_right.bind (run row12313Orientation.signs 10 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12313_4_gram24_run0 := by decide +kernel

private theorem box12313_4_gram24_run : box12313_4_gram10_right.bind (run row12313Orientation.signs 10 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12313_4_gram24_run0 :=
  box12313_4_gram24_run0_eq

private def box12313_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram24_run0 0 0 9 11 (-64837470614227) false).map Grid.toRows)
private def box12313_4_gram24_left : Option (Grid 12) := box12313_4_gram24_leftRows.map Grid.ofRows
private theorem box12313_4_gram24_left_eq : splitChild? row12313Orientation.signs box12313_4_gram24_run0 0 0 9 11 (-64837470614227) false = box12313_4_gram24_left := by decide +kernel

private def box12313_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_4_gram24_run0 0 0 9 11 (-64837470614227) true).map Grid.toRows)
private def box12313_4_gram24_right : Option (Grid 12) := box12313_4_gram24_rightRows.map Grid.ofRows
private theorem box12313_4_gram24_right_eq : splitChild? row12313Orientation.signs box12313_4_gram24_run0 0 0 9 11 (-64837470614227) true = box12313_4_gram24_right := by decide +kernel

private def box12313_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram24_left.bind (run row12313Orientation.signs 32 0x321032a8219792b682b672b697a6a296b295729591a492712130321032a8a3b7a197a9b6a7b672b697a6b386729591a42130321032a8a3b7b6a7a197a9b6a7b697b6b3868295213085b9a9b7b6a7a7b697b692b6))).map Grid.toRows)
private def box12313_4_gram25_run0 : Option (Grid 12) := box12313_4_gram25_run0Rows.map Grid.ofRows
private theorem box12313_4_gram25_run0_eq : (box12313_4_gram24_left.bind (run row12313Orientation.signs 32 0x321032a8219792b682b672b697a6a296b295729591a492712130321032a8a3b7a197a9b6a7b672b697a6b386729591a42130321032a8a3b7b6a7a197a9b6a7b697b6b3868295213085b9a9b7b6a7a7b697b692b6)) = box12313_4_gram25_run0 := by decide +kernel

private def box12313_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram25_run0.bind (run row12313Orientation.signs 10 0x321032a8219792b682b672b697a6a296b2957295))).map Grid.toRows)
private def box12313_4_gram25_run32 : Option (Grid 12) := box12313_4_gram25_run32Rows.map Grid.ofRows
private theorem box12313_4_gram25_run32_eq : (box12313_4_gram25_run0.bind (run row12313Orientation.signs 10 0x321032a8219792b682b672b697a6a296b2957295)) = box12313_4_gram25_run32 := by decide +kernel

private theorem box12313_4_gram25_run : box12313_4_gram24_left.bind (run row12313Orientation.signs 42 0x321032a8219792b682b672b697a6a296b295729591a492712130321032a8a3b7a197a9b6a7b672b697a6b386729591a42130321032a8a3b7b6a7a197a9b6a7b697b6b3868295213085b9a9b7b6a7a7b697b692b6) = box12313_4_gram25_run32 :=
  run_from_eq row12313Orientation.signs 32 10 0x321032a8219792b682b672b697a6a296b295729591a492712130321032a8a3b7a197a9b6a7b672b697a6b386729591a42130321032a8a3b7b6a7a197a9b6a7b697b6b3868295213085b9a9b7b6a7a7b697b692b6 box12313_4_gram25_run0_eq (box12313_4_gram25_run32_eq)

def box12313_4_gram25 : Tree 12 := .close 42 0x321032a8219792b682b672b697a6a296b295729591a492712130321032a8a3b7a197a9b6a7b672b697a6b386729591a42130321032a8a3b7b6a7a197a9b6a7b697b6b3868295213085b9a9b7b6a7a7b697b692b6
private theorem box12313_4_gram25_checked : box12313_4_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_4_gram25_run (by decide +kernel)

private def box12313_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_4_gram24_right.bind (run row12313Orientation.signs 23 0x219772b697a67296926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98591a485b9a9b797b692b5b2a5))).map Grid.toRows)
private def box12313_4_gram26_run0 : Option (Grid 12) := box12313_4_gram26_run0Rows.map Grid.ofRows
private theorem box12313_4_gram26_run0_eq : (box12313_4_gram24_right.bind (run row12313Orientation.signs 23 0x219772b697a67296926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98591a485b9a9b797b692b5b2a5)) = box12313_4_gram26_run0 := by decide +kernel

private theorem box12313_4_gram26_run : box12313_4_gram24_right.bind (run row12313Orientation.signs 23 0x219772b697a67296926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98591a485b9a9b797b692b5b2a5) = box12313_4_gram26_run0 :=
  box12313_4_gram26_run0_eq

def box12313_4_gram26 : Tree 12 := .close 23 0x219772b697a67296926591a4213065b965b832a8a3b7a197a9b697b6b3868295b98591a485b9a9b797b692b5b2a5
private theorem box12313_4_gram26_checked : box12313_4_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_4_gram26_run (by decide +kernel)

def box12313_4_gram24 : Tree 12 := .split 10 0xb6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6 9 11 (-64837470614227) box12313_4_gram25 box12313_4_gram26
private theorem box12313_4_gram24_checked : box12313_4_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram24_run box12313_4_gram24_left_eq box12313_4_gram24_right_eq box12313_4_gram25_checked box12313_4_gram26_checked

def box12313_4_gram10 : Tree 12 := .split 0 0x0 6 11 (-64837470614227) box12313_4_gram11 box12313_4_gram24
private theorem box12313_4_gram10_checked : box12313_4_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram10_run box12313_4_gram10_left_eq box12313_4_gram10_right_eq box12313_4_gram11_checked box12313_4_gram24_checked

def box12313_4_gram6 : Tree 12 := .split 0 0x0 9 11 (-111770001300544) box12313_4_gram7 box12313_4_gram10
private theorem box12313_4_gram6_checked : box12313_4_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_4_gram6_run box12313_4_gram6_left_eq box12313_4_gram6_right_eq box12313_4_gram7_checked box12313_4_gram10_checked

def box12313_4_gram0 : Tree 12 := .split 4 0x3210213032102130 6 11 (-111770001300544) box12313_4_gram1 box12313_4_gram6
private theorem box12313_4_gram0_checked : box12313_4_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_4_start = true :=
  Tree.checkToFrom_split_eq box12313_4_gram0_run box12313_4_gram0_left_eq box12313_4_gram0_right_eq box12313_4_gram1_checked box12313_4_gram6_checked

def box12313_4 : CoherenceTree 12 := .box box12313_4_gram0

theorem box12313_4_checked : box12313_4.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12313_4_gram0)
    box12313_4_start_eq box12313_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
