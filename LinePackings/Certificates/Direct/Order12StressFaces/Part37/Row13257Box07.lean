module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box13257_7_start : Option (Grid 12) := box13257_7_startRows.map Grid.ofRows
private theorem box13257_7_start_eq : (some (angleStart row13257Pattern row13257Cuts (206743370393976, 207112806300908))) = box13257_7_start := by decide +kernel

private def box13257_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674))).map Grid.toRows)
private def box13257_7_gram0_run0 : Option (Grid 12) := box13257_7_gram0_run0Rows.map Grid.ofRows
private theorem box13257_7_gram0_run0_eq : (box13257_7_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674)) = box13257_7_gram0_run0 := by decide +kernel

private theorem box13257_7_gram0_run : box13257_7_start.bind (run row13257Orientation.signs 6 0x84a9a8b986a597b461a4b674) = box13257_7_gram0_run0 :=
  box13257_7_gram0_run0_eq

private def box13257_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram0_run0 0 0 3 4 (114671920349500) false).map Grid.toRows)
private def box13257_7_gram0_left : Option (Grid 12) := box13257_7_gram0_leftRows.map Grid.ofRows
private theorem box13257_7_gram0_left_eq : splitChild? row13257Orientation.signs box13257_7_gram0_run0 0 0 3 4 (114671920349500) false = box13257_7_gram0_left := by decide +kernel

private def box13257_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram0_run0 0 0 3 4 (114671920349500) true).map Grid.toRows)
private def box13257_7_gram0_right : Option (Grid 12) := box13257_7_gram0_rightRows.map Grid.ofRows
private theorem box13257_7_gram0_right_eq : splitChild? row13257Orientation.signs box13257_7_gram0_run0 0 0 3 4 (114671920349500) true = box13257_7_gram0_right := by decide +kernel

private theorem box13257_7_gram1_run : box13257_7_gram0_left.bind (run row13257Orientation.signs 0 0x0) = box13257_7_gram0_left :=
  run_from_zero row13257Orientation.signs 0 box13257_7_gram0_left

private def box13257_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram0_left 0 0 3 9 (114671920349500) false).map Grid.toRows)
private def box13257_7_gram1_left : Option (Grid 12) := box13257_7_gram1_leftRows.map Grid.ofRows
private theorem box13257_7_gram1_left_eq : splitChild? row13257Orientation.signs box13257_7_gram0_left 0 0 3 9 (114671920349500) false = box13257_7_gram1_left := by decide +kernel

private def box13257_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram0_left 0 0 3 9 (114671920349500) true).map Grid.toRows)
private def box13257_7_gram1_right : Option (Grid 12) := box13257_7_gram1_rightRows.map Grid.ofRows
private theorem box13257_7_gram1_right_eq : splitChild? row13257Orientation.signs box13257_7_gram0_left 0 0 3 9 (114671920349500) true = box13257_7_gram1_right := by decide +kernel

private theorem box13257_7_gram2_run : box13257_7_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_7_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_7_gram1_left

private def box13257_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram1_left 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box13257_7_gram2_left : Option (Grid 12) := box13257_7_gram2_leftRows.map Grid.ofRows
private theorem box13257_7_gram2_left_eq : splitChild? row13257Orientation.signs box13257_7_gram1_left 0 0 3 4 (68451477373796) false = box13257_7_gram2_left := by decide +kernel

private def box13257_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram1_left 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box13257_7_gram2_right : Option (Grid 12) := box13257_7_gram2_rightRows.map Grid.ofRows
private theorem box13257_7_gram2_right_eq : splitChild? row13257Orientation.signs box13257_7_gram1_left 0 0 3 4 (68451477373796) true = box13257_7_gram2_right := by decide +kernel

private def box13257_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374))).map Grid.toRows)
private def box13257_7_gram3_run0 : Option (Grid 12) := box13257_7_gram3_run0Rows.map Grid.ofRows
private theorem box13257_7_gram3_run0_eq : (box13257_7_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374)) = box13257_7_gram3_run0 := by decide +kernel

private theorem box13257_7_gram3_run : box13257_7_gram2_left.bind (run row13257Orientation.signs 9 0x61b4b694b194917461749764617396436374) = box13257_7_gram3_run0 :=
  box13257_7_gram3_run0_eq

def box13257_7_gram3 : Tree 12 := .close 9 0x61b4b694b194917461749764617396436374
private theorem box13257_7_gram3_checked : box13257_7_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box13257_7_gram3_run (by decide +kernel)

private def box13257_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram2_right.bind (run row13257Orientation.signs 7 0x84a9a89484909043904191434031))).map Grid.toRows)
private def box13257_7_gram4_run0 : Option (Grid 12) := box13257_7_gram4_run0Rows.map Grid.ofRows
private theorem box13257_7_gram4_run0_eq : (box13257_7_gram2_right.bind (run row13257Orientation.signs 7 0x84a9a89484909043904191434031)) = box13257_7_gram4_run0 := by decide +kernel

private theorem box13257_7_gram4_run : box13257_7_gram2_right.bind (run row13257Orientation.signs 7 0x84a9a89484909043904191434031) = box13257_7_gram4_run0 :=
  box13257_7_gram4_run0_eq

private def box13257_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram4_run0 0 0 3 9 (68451477373796) false).map Grid.toRows)
private def box13257_7_gram4_left : Option (Grid 12) := box13257_7_gram4_leftRows.map Grid.ofRows
private theorem box13257_7_gram4_left_eq : splitChild? row13257Orientation.signs box13257_7_gram4_run0 0 0 3 9 (68451477373796) false = box13257_7_gram4_left := by decide +kernel

private def box13257_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram4_run0 0 0 3 9 (68451477373796) true).map Grid.toRows)
private def box13257_7_gram4_right : Option (Grid 12) := box13257_7_gram4_rightRows.map Grid.ofRows
private theorem box13257_7_gram4_right_eq : splitChild? row13257Orientation.signs box13257_7_gram4_run0 0 0 3 9 (68451477373796) true = box13257_7_gram4_right := by decide +kernel

private def box13257_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram4_left.bind (run row13257Orientation.signs 11 0x3198918797a48174876481438740864084a9a8948493))).map Grid.toRows)
private def box13257_7_gram5_run0 : Option (Grid 12) := box13257_7_gram5_run0Rows.map Grid.ofRows
private theorem box13257_7_gram5_run0_eq : (box13257_7_gram4_left.bind (run row13257Orientation.signs 11 0x3198918797a48174876481438740864084a9a8948493)) = box13257_7_gram5_run0 := by decide +kernel

private theorem box13257_7_gram5_run : box13257_7_gram4_left.bind (run row13257Orientation.signs 11 0x3198918797a48174876481438740864084a9a8948493) = box13257_7_gram5_run0 :=
  box13257_7_gram5_run0_eq

def box13257_7_gram5 : Tree 12 := .close 11 0x3198918797a48174876481438740864084a9a8948493
private theorem box13257_7_gram5_checked : box13257_7_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box13257_7_gram5_run (by decide +kernel)

private def box13257_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram4_right.bind (run row13257Orientation.signs 32 0x80648673403184608740863043766374806486737063634060848673634084a9a894608486738740634063ba84a9a3b7b397a894a794b394a3946084867497838740))).map Grid.toRows)
private def box13257_7_gram6_run0 : Option (Grid 12) := box13257_7_gram6_run0Rows.map Grid.ofRows
private theorem box13257_7_gram6_run0_eq : (box13257_7_gram4_right.bind (run row13257Orientation.signs 32 0x80648673403184608740863043766374806486737063634060848673634084a9a894608486738740634063ba84a9a3b7b397a894a794b394a3946084867497838740)) = box13257_7_gram6_run0 := by decide +kernel

private def box13257_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram6_run0.bind (run row13257Orientation.signs 1 0x8064))).map Grid.toRows)
private def box13257_7_gram6_run32 : Option (Grid 12) := box13257_7_gram6_run32Rows.map Grid.ofRows
private theorem box13257_7_gram6_run32_eq : (box13257_7_gram6_run0.bind (run row13257Orientation.signs 1 0x8064)) = box13257_7_gram6_run32 := by decide +kernel

private theorem box13257_7_gram6_run : box13257_7_gram4_right.bind (run row13257Orientation.signs 33 0x80648673403184608740863043766374806486737063634060848673634084a9a894608486738740634063ba84a9a3b7b397a894a794b394a3946084867497838740) = box13257_7_gram6_run32 :=
  run_from_eq row13257Orientation.signs 32 1 0x80648673403184608740863043766374806486737063634060848673634084a9a894608486738740634063ba84a9a3b7b397a894a794b394a3946084867497838740 box13257_7_gram6_run0_eq (box13257_7_gram6_run32_eq)

def box13257_7_gram6 : Tree 12 := .close 33 0x80648673403184608740863043766374806486737063634060848673634084a9a894608486738740634063ba84a9a3b7b397a894a794b394a3946084867497838740
private theorem box13257_7_gram6_checked : box13257_7_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box13257_7_gram6_run (by decide +kernel)

def box13257_7_gram4 : Tree 12 := .split 7 0x84a9a89484909043904191434031 3 9 (68451477373796) box13257_7_gram5 box13257_7_gram6
private theorem box13257_7_gram4_checked : box13257_7_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_7_gram4_run box13257_7_gram4_left_eq box13257_7_gram4_right_eq box13257_7_gram5_checked box13257_7_gram6_checked

def box13257_7_gram2 : Tree 12 := .split 0 0x0 3 4 (68451477373796) box13257_7_gram3 box13257_7_gram4
private theorem box13257_7_gram2_checked : box13257_7_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_7_gram2_run box13257_7_gram2_left_eq box13257_7_gram2_right_eq box13257_7_gram3_checked box13257_7_gram4_checked

private theorem box13257_7_gram7_run : box13257_7_gram1_right.bind (run row13257Orientation.signs 0 0x0) = box13257_7_gram1_right :=
  run_from_zero row13257Orientation.signs 0 box13257_7_gram1_right

private def box13257_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram1_right 0 0 3 4 (68451477373796) false).map Grid.toRows)
private def box13257_7_gram7_left : Option (Grid 12) := box13257_7_gram7_leftRows.map Grid.ofRows
private theorem box13257_7_gram7_left_eq : splitChild? row13257Orientation.signs box13257_7_gram1_right 0 0 3 4 (68451477373796) false = box13257_7_gram7_left := by decide +kernel

private def box13257_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram1_right 0 0 3 4 (68451477373796) true).map Grid.toRows)
private def box13257_7_gram7_right : Option (Grid 12) := box13257_7_gram7_rightRows.map Grid.ofRows
private theorem box13257_7_gram7_right_eq : splitChild? row13257Orientation.signs box13257_7_gram1_right 0 0 3 4 (68451477373796) true = box13257_7_gram7_right := by decide +kernel

private def box13257_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_7_gram8_run0 : Option (Grid 12) := box13257_7_gram8_run0Rows.map Grid.ofRows
private theorem box13257_7_gram8_run0_eq : (box13257_7_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_7_gram8_run0 := by decide +kernel

private theorem box13257_7_gram8_run : box13257_7_gram7_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_7_gram8_run0 :=
  box13257_7_gram8_run0_eq

def box13257_7_gram8 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_7_gram8_checked : box13257_7_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box13257_7_gram8_run (by decide +kernel)

private def box13257_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram7_right.bind (run row13257Orientation.signs 4 0x8740a04190414031))).map Grid.toRows)
private def box13257_7_gram9_run0 : Option (Grid 12) := box13257_7_gram9_run0Rows.map Grid.ofRows
private theorem box13257_7_gram9_run0_eq : (box13257_7_gram7_right.bind (run row13257Orientation.signs 4 0x8740a04190414031)) = box13257_7_gram9_run0 := by decide +kernel

private theorem box13257_7_gram9_run : box13257_7_gram7_right.bind (run row13257Orientation.signs 4 0x8740a04190414031) = box13257_7_gram9_run0 :=
  box13257_7_gram9_run0_eq

private def box13257_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram9_run0 0 0 3 9 (160892363325204) false).map Grid.toRows)
private def box13257_7_gram9_left : Option (Grid 12) := box13257_7_gram9_leftRows.map Grid.ofRows
private theorem box13257_7_gram9_left_eq : splitChild? row13257Orientation.signs box13257_7_gram9_run0 0 0 3 9 (160892363325204) false = box13257_7_gram9_left := by decide +kernel

private def box13257_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_7_gram9_run0 0 0 3 9 (160892363325204) true).map Grid.toRows)
private def box13257_7_gram9_right : Option (Grid 12) := box13257_7_gram9_rightRows.map Grid.ofRows
private theorem box13257_7_gram9_right_eq : splitChild? row13257Orientation.signs box13257_7_gram9_run0 0 0 3 9 (160892363325204) true = box13257_7_gram9_right := by decide +kernel

private def box13257_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram9_left.bind (run row13257Orientation.signs 18 0x4073704370a6a076a794a094708460848674876497839041874086409174849397839043))).map Grid.toRows)
private def box13257_7_gram10_run0 : Option (Grid 12) := box13257_7_gram10_run0Rows.map Grid.ofRows
private theorem box13257_7_gram10_run0_eq : (box13257_7_gram9_left.bind (run row13257Orientation.signs 18 0x4073704370a6a076a794a094708460848674876497839041874086409174849397839043)) = box13257_7_gram10_run0 := by decide +kernel

private theorem box13257_7_gram10_run : box13257_7_gram9_left.bind (run row13257Orientation.signs 18 0x4073704370a6a076a794a094708460848674876497839041874086409174849397839043) = box13257_7_gram10_run0 :=
  box13257_7_gram10_run0_eq

def box13257_7_gram10 : Tree 12 := .close 18 0x4073704370a6a076a794a094708460848674876497839041874086409174849397839043
private theorem box13257_7_gram10_checked : box13257_7_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box13257_7_gram10_run (by decide +kernel)

private def box13257_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram9_right.bind (run row13257Orientation.signs 18 0x71b4b1947194917497837483918381738471874070848764849086408493819391439043))).map Grid.toRows)
private def box13257_7_gram11_run0 : Option (Grid 12) := box13257_7_gram11_run0Rows.map Grid.ofRows
private theorem box13257_7_gram11_run0_eq : (box13257_7_gram9_right.bind (run row13257Orientation.signs 18 0x71b4b1947194917497837483918381738471874070848764849086408493819391439043)) = box13257_7_gram11_run0 := by decide +kernel

private theorem box13257_7_gram11_run : box13257_7_gram9_right.bind (run row13257Orientation.signs 18 0x71b4b1947194917497837483918381738471874070848764849086408493819391439043) = box13257_7_gram11_run0 :=
  box13257_7_gram11_run0_eq

def box13257_7_gram11 : Tree 12 := .close 18 0x71b4b1947194917497837483918381738471874070848764849086408493819391439043
private theorem box13257_7_gram11_checked : box13257_7_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box13257_7_gram11_run (by decide +kernel)

def box13257_7_gram9 : Tree 12 := .split 4 0x8740a04190414031 3 9 (160892363325204) box13257_7_gram10 box13257_7_gram11
private theorem box13257_7_gram9_checked : box13257_7_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box13257_7_gram9_run box13257_7_gram9_left_eq box13257_7_gram9_right_eq box13257_7_gram10_checked box13257_7_gram11_checked

def box13257_7_gram7 : Tree 12 := .split 0 0x0 3 4 (68451477373796) box13257_7_gram8 box13257_7_gram9
private theorem box13257_7_gram7_checked : box13257_7_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13257_7_gram7_run box13257_7_gram7_left_eq box13257_7_gram7_right_eq box13257_7_gram8_checked box13257_7_gram9_checked

def box13257_7_gram1 : Tree 12 := .split 0 0x0 3 9 (114671920349500) box13257_7_gram2 box13257_7_gram7
private theorem box13257_7_gram1_checked : box13257_7_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_7_gram1_run box13257_7_gram1_left_eq box13257_7_gram1_right_eq box13257_7_gram2_checked box13257_7_gram7_checked

private def box13257_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_7_gram0_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_7_gram12_run0 : Option (Grid 12) := box13257_7_gram12_run0Rows.map Grid.ofRows
private theorem box13257_7_gram12_run0_eq : (box13257_7_gram0_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_7_gram12_run0 := by decide +kernel

private theorem box13257_7_gram12_run : box13257_7_gram0_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_7_gram12_run0 :=
  box13257_7_gram12_run0_eq

def box13257_7_gram12 : Tree 12 := .close 1 0x3041
private theorem box13257_7_gram12_checked : box13257_7_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box13257_7_gram12_run (by decide +kernel)

def box13257_7_gram0 : Tree 12 := .split 6 0x84a9a8b986a597b461a4b674 3 4 (114671920349500) box13257_7_gram1 box13257_7_gram12
private theorem box13257_7_gram0_checked : box13257_7_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_7_start = true :=
  Tree.checkToFrom_split_eq box13257_7_gram0_run box13257_7_gram0_left_eq box13257_7_gram0_right_eq box13257_7_gram1_checked box13257_7_gram12_checked

def box13257_7 : CoherenceTree 12 := .box box13257_7_gram0

theorem box13257_7_checked : box13257_7.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box13257_7_gram0)
    box13257_7_start_eq box13257_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
