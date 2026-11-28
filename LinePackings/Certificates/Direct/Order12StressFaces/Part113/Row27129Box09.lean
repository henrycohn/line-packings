module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27129_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27129Pattern row27129Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27129_9_start : Option (Grid 12) := box27129_9_startRows.map Grid.ofRows
private theorem box27129_9_start_eq : (some (angleStart row27129Pattern row27129Cuts (207112806300908, 207482242207841))) = box27129_9_start := by decide +kernel

private def box27129_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_start.bind (run row27129Orientation.signs 14 0x3210213032102130321061b56495b19554a350a3a153a04390419031))).map Grid.toRows)
private def box27129_9_gram0_run0 : Option (Grid 12) := box27129_9_gram0_run0Rows.map Grid.ofRows
private theorem box27129_9_gram0_run0_eq : (box27129_9_start.bind (run row27129Orientation.signs 14 0x3210213032102130321061b56495b19554a350a3a153a04390419031)) = box27129_9_gram0_run0 := by decide +kernel

private theorem box27129_9_gram0_run : box27129_9_start.bind (run row27129Orientation.signs 14 0x3210213032102130321061b56495b19554a350a3a153a04390419031) = box27129_9_gram0_run0 :=
  box27129_9_gram0_run0_eq

private def box27129_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram0_run0 0 0 0 6 (115399824534877) false).map Grid.toRows)
private def box27129_9_gram0_left : Option (Grid 12) := box27129_9_gram0_leftRows.map Grid.ofRows
private theorem box27129_9_gram0_left_eq : splitChild? row27129Orientation.signs box27129_9_gram0_run0 0 0 0 6 (115399824534877) false = box27129_9_gram0_left := by decide +kernel

private def box27129_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram0_run0 0 0 0 6 (115399824534877) true).map Grid.toRows)
private def box27129_9_gram0_right : Option (Grid 12) := box27129_9_gram0_rightRows.map Grid.ofRows
private theorem box27129_9_gram0_right_eq : splitChild? row27129Orientation.signs box27129_9_gram0_run0 0 0 0 6 (115399824534877) true = box27129_9_gram0_right := by decide +kernel

private theorem box27129_9_gram1_run : box27129_9_gram0_left.bind (run row27129Orientation.signs 0 0x0) = box27129_9_gram0_left :=
  run_from_zero row27129Orientation.signs 0 box27129_9_gram0_left

private def box27129_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram0_left 0 0 4 6 (-125335299288938) false).map Grid.toRows)
private def box27129_9_gram1_left : Option (Grid 12) := box27129_9_gram1_leftRows.map Grid.ofRows
private theorem box27129_9_gram1_left_eq : splitChild? row27129Orientation.signs box27129_9_gram0_left 0 0 4 6 (-125335299288938) false = box27129_9_gram1_left := by decide +kernel

private def box27129_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram0_left 0 0 4 6 (-125335299288938) true).map Grid.toRows)
private def box27129_9_gram1_right : Option (Grid 12) := box27129_9_gram1_rightRows.map Grid.ofRows
private theorem box27129_9_gram1_right_eq : splitChild? row27129Orientation.signs box27129_9_gram0_left 0 0 4 6 (-125335299288938) true = box27129_9_gram1_right := by decide +kernel

private def box27129_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram1_left.bind (run row27129Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box27129_9_gram2_run0 : Option (Grid 12) := box27129_9_gram2_run0Rows.map Grid.ofRows
private theorem box27129_9_gram2_run0_eq : (box27129_9_gram1_left.bind (run row27129Orientation.signs 1 0x61a4)) = box27129_9_gram2_run0 := by decide +kernel

private theorem box27129_9_gram2_run : box27129_9_gram1_left.bind (run row27129Orientation.signs 1 0x61a4) = box27129_9_gram2_run0 :=
  box27129_9_gram2_run0_eq

private def box27129_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram2_run0 0 0 0 6 (69358615698395) false).map Grid.toRows)
private def box27129_9_gram2_left : Option (Grid 12) := box27129_9_gram2_leftRows.map Grid.ofRows
private theorem box27129_9_gram2_left_eq : splitChild? row27129Orientation.signs box27129_9_gram2_run0 0 0 0 6 (69358615698395) false = box27129_9_gram2_left := by decide +kernel

private def box27129_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram2_run0 0 0 0 6 (69358615698395) true).map Grid.toRows)
private def box27129_9_gram2_right : Option (Grid 12) := box27129_9_gram2_rightRows.map Grid.ofRows
private theorem box27129_9_gram2_right_eq : splitChild? row27129Orientation.signs box27129_9_gram2_run0 0 0 0 6 (69358615698395) true = box27129_9_gram2_right := by decide +kernel

private def box27129_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram2_left.bind (run row27129Orientation.signs 7 0xa09660a4a09660a4a09690616190))).map Grid.toRows)
private def box27129_9_gram3_run0 : Option (Grid 12) := box27129_9_gram3_run0Rows.map Grid.ofRows
private theorem box27129_9_gram3_run0_eq : (box27129_9_gram2_left.bind (run row27129Orientation.signs 7 0xa09660a4a09660a4a09690616190)) = box27129_9_gram3_run0 := by decide +kernel

private theorem box27129_9_gram3_run : box27129_9_gram2_left.bind (run row27129Orientation.signs 7 0xa09660a4a09660a4a09690616190) = box27129_9_gram3_run0 :=
  box27129_9_gram3_run0_eq

private def box27129_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram3_run0 0 0 4 6 (-166408770748390) false).map Grid.toRows)
private def box27129_9_gram3_left : Option (Grid 12) := box27129_9_gram3_leftRows.map Grid.ofRows
private theorem box27129_9_gram3_left_eq : splitChild? row27129Orientation.signs box27129_9_gram3_run0 0 0 4 6 (-166408770748390) false = box27129_9_gram3_left := by decide +kernel

private def box27129_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram3_run0 0 0 4 6 (-166408770748390) true).map Grid.toRows)
private def box27129_9_gram3_right : Option (Grid 12) := box27129_9_gram3_rightRows.map Grid.ofRows
private theorem box27129_9_gram3_right_eq : splitChild? row27129Orientation.signs box27129_9_gram3_run0 0 0 4 6 (-166408770748390) true = box27129_9_gram3_right := by decide +kernel

private def box27129_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram3_left.bind (run row27129Orientation.signs 2 0x60a4a064))).map Grid.toRows)
private def box27129_9_gram4_run0 : Option (Grid 12) := box27129_9_gram4_run0Rows.map Grid.ofRows
private theorem box27129_9_gram4_run0_eq : (box27129_9_gram3_left.bind (run row27129Orientation.signs 2 0x60a4a064)) = box27129_9_gram4_run0 := by decide +kernel

private theorem box27129_9_gram4_run : box27129_9_gram3_left.bind (run row27129Orientation.signs 2 0x60a4a064) = box27129_9_gram4_run0 :=
  box27129_9_gram4_run0_eq

def box27129_9_gram4 : Tree 12 := .close 2 0x60a4a064
private theorem box27129_9_gram4_checked : box27129_9_gram4.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram4_run (by decide +kernel)

private def box27129_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram3_right.bind (run row27129Orientation.signs 4 0x6054504164a05460))).map Grid.toRows)
private def box27129_9_gram5_run0 : Option (Grid 12) := box27129_9_gram5_run0Rows.map Grid.ofRows
private theorem box27129_9_gram5_run0_eq : (box27129_9_gram3_right.bind (run row27129Orientation.signs 4 0x6054504164a05460)) = box27129_9_gram5_run0 := by decide +kernel

private theorem box27129_9_gram5_run : box27129_9_gram3_right.bind (run row27129Orientation.signs 4 0x6054504164a05460) = box27129_9_gram5_run0 :=
  box27129_9_gram5_run0_eq

def box27129_9_gram5 : Tree 12 := .close 4 0x6054504164a05460
private theorem box27129_9_gram5_checked : box27129_9_gram5.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram5_run (by decide +kernel)

def box27129_9_gram3 : Tree 12 := .split 7 0xa09660a4a09660a4a09690616190 4 6 (-166408770748390) box27129_9_gram4 box27129_9_gram5
private theorem box27129_9_gram3_checked : box27129_9_gram3.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram3_run box27129_9_gram3_left_eq box27129_9_gram3_right_eq box27129_9_gram4_checked box27129_9_gram5_checked

private theorem box27129_9_gram6_run : box27129_9_gram2_right.bind (run row27129Orientation.signs 0 0x0) = box27129_9_gram2_right :=
  run_from_zero row27129Orientation.signs 0 box27129_9_gram2_right

private def box27129_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram2_right 0 0 4 6 (-166408770748390) false).map Grid.toRows)
private def box27129_9_gram6_left : Option (Grid 12) := box27129_9_gram6_leftRows.map Grid.ofRows
private theorem box27129_9_gram6_left_eq : splitChild? row27129Orientation.signs box27129_9_gram2_right 0 0 4 6 (-166408770748390) false = box27129_9_gram6_left := by decide +kernel

private def box27129_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram2_right 0 0 4 6 (-166408770748390) true).map Grid.toRows)
private def box27129_9_gram6_right : Option (Grid 12) := box27129_9_gram6_rightRows.map Grid.ofRows
private theorem box27129_9_gram6_right_eq : splitChild? row27129Orientation.signs box27129_9_gram2_right 0 0 4 6 (-166408770748390) true = box27129_9_gram6_right := by decide +kernel

private def box27129_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram6_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_9_gram7_run0 : Option (Grid 12) := box27129_9_gram7_run0Rows.map Grid.ofRows
private theorem box27129_9_gram7_run0_eq : (box27129_9_gram6_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_9_gram7_run0 := by decide +kernel

private theorem box27129_9_gram7_run : box27129_9_gram6_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_9_gram7_run0 :=
  box27129_9_gram7_run0_eq

private def box27129_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram7_run0 0 0 0 6 (92379220116636) false).map Grid.toRows)
private def box27129_9_gram7_left : Option (Grid 12) := box27129_9_gram7_leftRows.map Grid.ofRows
private theorem box27129_9_gram7_left_eq : splitChild? row27129Orientation.signs box27129_9_gram7_run0 0 0 0 6 (92379220116636) false = box27129_9_gram7_left := by decide +kernel

private def box27129_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram7_run0 0 0 0 6 (92379220116636) true).map Grid.toRows)
private def box27129_9_gram7_right : Option (Grid 12) := box27129_9_gram7_rightRows.map Grid.ofRows
private theorem box27129_9_gram7_right_eq : splitChild? row27129Orientation.signs box27129_9_gram7_run0 0 0 0 6 (92379220116636) true = box27129_9_gram7_right := by decide +kernel

private def box27129_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064))).map Grid.toRows)
private def box27129_9_gram8_run0 : Option (Grid 12) := box27129_9_gram8_run0Rows.map Grid.ofRows
private theorem box27129_9_gram8_run0_eq : (box27129_9_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064)) = box27129_9_gram8_run0 := by decide +kernel

private theorem box27129_9_gram8_run : box27129_9_gram7_left.bind (run row27129Orientation.signs 4 0x40a6a096a0649064) = box27129_9_gram8_run0 :=
  box27129_9_gram8_run0_eq

def box27129_9_gram8 : Tree 12 := .close 4 0x40a6a096a0649064
private theorem box27129_9_gram8_checked : box27129_9_gram8.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram8_run (by decide +kernel)

private def box27129_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120))).map Grid.toRows)
private def box27129_9_gram9_run0 : Option (Grid 12) := box27129_9_gram9_run0Rows.map Grid.ofRows
private theorem box27129_9_gram9_run0_eq : (box27129_9_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120)) = box27129_9_gram9_run0 := by decide +kernel

private theorem box27129_9_gram9_run : box27129_9_gram7_right.bind (run row27129Orientation.signs 3 0x906161406120) = box27129_9_gram9_run0 :=
  box27129_9_gram9_run0_eq

private def box27129_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram9_run0 0 0 4 6 (-186945506478116) false).map Grid.toRows)
private def box27129_9_gram9_left : Option (Grid 12) := box27129_9_gram9_leftRows.map Grid.ofRows
private theorem box27129_9_gram9_left_eq : splitChild? row27129Orientation.signs box27129_9_gram9_run0 0 0 4 6 (-186945506478116) false = box27129_9_gram9_left := by decide +kernel

private def box27129_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram9_run0 0 0 4 6 (-186945506478116) true).map Grid.toRows)
private def box27129_9_gram9_right : Option (Grid 12) := box27129_9_gram9_rightRows.map Grid.ofRows
private theorem box27129_9_gram9_right_eq : splitChild? row27129Orientation.signs box27129_9_gram9_run0 0 0 4 6 (-186945506478116) true = box27129_9_gram9_right := by decide +kernel

private def box27129_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964))).map Grid.toRows)
private def box27129_9_gram10_run0 : Option (Grid 12) := box27129_9_gram10_run0Rows.map Grid.ofRows
private theorem box27129_9_gram10_run0_eq : (box27129_9_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964)) = box27129_9_gram10_run0 := by decide +kernel

private theorem box27129_9_gram10_run : box27129_9_gram9_left.bind (run row27129Orientation.signs 3 0x639493a4a964) = box27129_9_gram10_run0 :=
  box27129_9_gram10_run0_eq

private def box27129_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram10_run0 0 0 0 6 (103889522325756) false).map Grid.toRows)
private def box27129_9_gram10_left : Option (Grid 12) := box27129_9_gram10_leftRows.map Grid.ofRows
private theorem box27129_9_gram10_left_eq : splitChild? row27129Orientation.signs box27129_9_gram10_run0 0 0 0 6 (103889522325756) false = box27129_9_gram10_left := by decide +kernel

private def box27129_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram10_run0 0 0 0 6 (103889522325756) true).map Grid.toRows)
private def box27129_9_gram10_right : Option (Grid 12) := box27129_9_gram10_rightRows.map Grid.ofRows
private theorem box27129_9_gram10_right_eq : splitChild? row27129Orientation.signs box27129_9_gram10_run0 0 0 0 6 (103889522325756) true = box27129_9_gram10_right := by decide +kernel

private def box27129_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310))).map Grid.toRows)
private def box27129_9_gram11_run0 : Option (Grid 12) := box27129_9_gram11_run0Rows.map Grid.ofRows
private theorem box27129_9_gram11_run0_eq : (box27129_9_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310)) = box27129_9_gram11_run0 := by decide +kernel

private theorem box27129_9_gram11_run : box27129_9_gram10_left.bind (run row27129Orientation.signs 3 0x316061406310) = box27129_9_gram11_run0 :=
  box27129_9_gram11_run0_eq

def box27129_9_gram11 : Tree 12 := .close 3 0x316061406310
private theorem box27129_9_gram11_checked : box27129_9_gram11.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram11_run (by decide +kernel)

private def box27129_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120))).map Grid.toRows)
private def box27129_9_gram12_run0 : Option (Grid 12) := box27129_9_gram12_run0Rows.map Grid.ofRows
private theorem box27129_9_gram12_run0_eq : (box27129_9_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120)) = box27129_9_gram12_run0 := by decide +kernel

private theorem box27129_9_gram12_run : box27129_9_gram10_right.bind (run row27129Orientation.signs 9 0xa064a053a062a29192615061216061406120) = box27129_9_gram12_run0 :=
  box27129_9_gram12_run0_eq

def box27129_9_gram12 : Tree 12 := .close 9 0xa064a053a062a29192615061216061406120
private theorem box27129_9_gram12_checked : box27129_9_gram12.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram12_run (by decide +kernel)

def box27129_9_gram10 : Tree 12 := .split 3 0x639493a4a964 0 6 (103889522325756) box27129_9_gram11 box27129_9_gram12
private theorem box27129_9_gram10_checked : box27129_9_gram10.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram10_run box27129_9_gram10_left_eq box27129_9_gram10_right_eq box27129_9_gram11_checked box27129_9_gram12_checked

private def box27129_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram9_right.bind (run row27129Orientation.signs 2 0x60949064))).map Grid.toRows)
private def box27129_9_gram13_run0 : Option (Grid 12) := box27129_9_gram13_run0Rows.map Grid.ofRows
private theorem box27129_9_gram13_run0_eq : (box27129_9_gram9_right.bind (run row27129Orientation.signs 2 0x60949064)) = box27129_9_gram13_run0 := by decide +kernel

private theorem box27129_9_gram13_run : box27129_9_gram9_right.bind (run row27129Orientation.signs 2 0x60949064) = box27129_9_gram13_run0 :=
  box27129_9_gram13_run0_eq

def box27129_9_gram13 : Tree 12 := .close 2 0x60949064
private theorem box27129_9_gram13_checked : box27129_9_gram13.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram13_run (by decide +kernel)

def box27129_9_gram9 : Tree 12 := .split 3 0x906161406120 4 6 (-186945506478116) box27129_9_gram10 box27129_9_gram13
private theorem box27129_9_gram9_checked : box27129_9_gram9.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27129_9_gram9_run box27129_9_gram9_left_eq box27129_9_gram9_right_eq box27129_9_gram10_checked box27129_9_gram13_checked

def box27129_9_gram7 : Tree 12 := .split 1 0xa964 0 6 (92379220116636) box27129_9_gram8 box27129_9_gram9
private theorem box27129_9_gram7_checked : box27129_9_gram7.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram7_run box27129_9_gram7_left_eq box27129_9_gram7_right_eq box27129_9_gram8_checked box27129_9_gram9_checked

private def box27129_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064))).map Grid.toRows)
private def box27129_9_gram14_run0 : Option (Grid 12) := box27129_9_gram14_run0Rows.map Grid.ofRows
private theorem box27129_9_gram14_run0_eq : (box27129_9_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064)) = box27129_9_gram14_run0 := by decide +kernel

private theorem box27129_9_gram14_run : box27129_9_gram6_right.bind (run row27129Orientation.signs 4 0xa096a964a0649064) = box27129_9_gram14_run0 :=
  box27129_9_gram14_run0_eq

def box27129_9_gram14 : Tree 12 := .close 4 0xa096a964a0649064
private theorem box27129_9_gram14_checked : box27129_9_gram14.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram14_run (by decide +kernel)

def box27129_9_gram6 : Tree 12 := .split 0 0x0 4 6 (-166408770748390) box27129_9_gram7 box27129_9_gram14
private theorem box27129_9_gram6_checked : box27129_9_gram6.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box27129_9_gram6_run box27129_9_gram6_left_eq box27129_9_gram6_right_eq box27129_9_gram7_checked box27129_9_gram14_checked

def box27129_9_gram2 : Tree 12 := .split 1 0x61a4 0 6 (69358615698395) box27129_9_gram3 box27129_9_gram6
private theorem box27129_9_gram2_checked : box27129_9_gram2.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram2_run box27129_9_gram2_left_eq box27129_9_gram2_right_eq box27129_9_gram3_checked box27129_9_gram6_checked

private def box27129_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram1_right.bind (run row27129Orientation.signs 9 0x40655064504164a054105496a096a9645064))).map Grid.toRows)
private def box27129_9_gram15_run0 : Option (Grid 12) := box27129_9_gram15_run0Rows.map Grid.ofRows
private theorem box27129_9_gram15_run0_eq : (box27129_9_gram1_right.bind (run row27129Orientation.signs 9 0x40655064504164a054105496a096a9645064)) = box27129_9_gram15_run0 := by decide +kernel

private theorem box27129_9_gram15_run : box27129_9_gram1_right.bind (run row27129Orientation.signs 9 0x40655064504164a054105496a096a9645064) = box27129_9_gram15_run0 :=
  box27129_9_gram15_run0_eq

def box27129_9_gram15 : Tree 12 := .close 9 0x40655064504164a054105496a096a9645064
private theorem box27129_9_gram15_checked : box27129_9_gram15.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram15_run (by decide +kernel)

def box27129_9_gram1 : Tree 12 := .split 0 0x0 4 6 (-125335299288938) box27129_9_gram2 box27129_9_gram15
private theorem box27129_9_gram1_checked : box27129_9_gram1.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram1_run box27129_9_gram1_left_eq box27129_9_gram1_right_eq box27129_9_gram2_checked box27129_9_gram15_checked

private def box27129_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram0_right.bind (run row27129Orientation.signs 7 0x6195956161959561619595616120))).map Grid.toRows)
private def box27129_9_gram16_run0 : Option (Grid 12) := box27129_9_gram16_run0Rows.map Grid.ofRows
private theorem box27129_9_gram16_run0_eq : (box27129_9_gram0_right.bind (run row27129Orientation.signs 7 0x6195956161959561619595616120)) = box27129_9_gram16_run0 := by decide +kernel

private theorem box27129_9_gram16_run : box27129_9_gram0_right.bind (run row27129Orientation.signs 7 0x6195956161959561619595616120) = box27129_9_gram16_run0 :=
  box27129_9_gram16_run0_eq

private def box27129_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram16_run0 0 0 4 6 (-125335299288938) false).map Grid.toRows)
private def box27129_9_gram16_left : Option (Grid 12) := box27129_9_gram16_leftRows.map Grid.ofRows
private theorem box27129_9_gram16_left_eq : splitChild? row27129Orientation.signs box27129_9_gram16_run0 0 0 4 6 (-125335299288938) false = box27129_9_gram16_left := by decide +kernel

private def box27129_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram16_run0 0 0 4 6 (-125335299288938) true).map Grid.toRows)
private def box27129_9_gram16_right : Option (Grid 12) := box27129_9_gram16_rightRows.map Grid.ofRows
private theorem box27129_9_gram16_right_eq : splitChild? row27129Orientation.signs box27129_9_gram16_run0 0 0 4 6 (-125335299288938) true = box27129_9_gram16_right := by decide +kernel

private def box27129_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram16_left.bind (run row27129Orientation.signs 4 0x6195956161959561))).map Grid.toRows)
private def box27129_9_gram17_run0 : Option (Grid 12) := box27129_9_gram17_run0Rows.map Grid.ofRows
private theorem box27129_9_gram17_run0_eq : (box27129_9_gram16_left.bind (run row27129Orientation.signs 4 0x6195956161959561)) = box27129_9_gram17_run0 := by decide +kernel

private theorem box27129_9_gram17_run : box27129_9_gram16_left.bind (run row27129Orientation.signs 4 0x6195956161959561) = box27129_9_gram17_run0 :=
  box27129_9_gram17_run0_eq

private def box27129_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram17_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27129_9_gram17_left : Option (Grid 12) := box27129_9_gram17_leftRows.map Grid.ofRows
private theorem box27129_9_gram17_left_eq : splitChild? row27129Orientation.signs box27129_9_gram17_run0 0 0 0 6 (161441033371359) false = box27129_9_gram17_left := by decide +kernel

private def box27129_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram17_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27129_9_gram17_right : Option (Grid 12) := box27129_9_gram17_rightRows.map Grid.ofRows
private theorem box27129_9_gram17_right_eq : splitChild? row27129Orientation.signs box27129_9_gram17_run0 0 0 0 6 (161441033371359) true = box27129_9_gram17_right := by decide +kernel

private def box27129_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram17_left.bind (run row27129Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27129_9_gram18_run0 : Option (Grid 12) := box27129_9_gram18_run0Rows.map Grid.ofRows
private theorem box27129_9_gram18_run0_eq : (box27129_9_gram17_left.bind (run row27129Orientation.signs 1 0x7062)) = box27129_9_gram18_run0 := by decide +kernel

private theorem box27129_9_gram18_run : box27129_9_gram17_left.bind (run row27129Orientation.signs 1 0x7062) = box27129_9_gram18_run0 :=
  box27129_9_gram18_run0_eq

private def box27129_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram18_run0 0 0 4 6 (-166408770748390) false).map Grid.toRows)
private def box27129_9_gram18_left : Option (Grid 12) := box27129_9_gram18_leftRows.map Grid.ofRows
private theorem box27129_9_gram18_left_eq : splitChild? row27129Orientation.signs box27129_9_gram18_run0 0 0 4 6 (-166408770748390) false = box27129_9_gram18_left := by decide +kernel

private def box27129_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram18_run0 0 0 4 6 (-166408770748390) true).map Grid.toRows)
private def box27129_9_gram18_right : Option (Grid 12) := box27129_9_gram18_rightRows.map Grid.ofRows
private theorem box27129_9_gram18_right_eq : splitChild? row27129Orientation.signs box27129_9_gram18_run0 0 0 4 6 (-166408770748390) true = box27129_9_gram18_right := by decide +kernel

private def box27129_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram18_left.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_9_gram19_run0 : Option (Grid 12) := box27129_9_gram19_run0Rows.map Grid.ofRows
private theorem box27129_9_gram19_run0_eq : (box27129_9_gram18_left.bind (run row27129Orientation.signs 1 0xa964)) = box27129_9_gram19_run0 := by decide +kernel

private theorem box27129_9_gram19_run : box27129_9_gram18_left.bind (run row27129Orientation.signs 1 0xa964) = box27129_9_gram19_run0 :=
  box27129_9_gram19_run0_eq

private def box27129_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram19_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27129_9_gram19_left : Option (Grid 12) := box27129_9_gram19_leftRows.map Grid.ofRows
private theorem box27129_9_gram19_left_eq : splitChild? row27129Orientation.signs box27129_9_gram19_run0 0 0 0 6 (138420428953118) false = box27129_9_gram19_left := by decide +kernel

private def box27129_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram19_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27129_9_gram19_right : Option (Grid 12) := box27129_9_gram19_rightRows.map Grid.ofRows
private theorem box27129_9_gram19_right_eq : splitChild? row27129Orientation.signs box27129_9_gram19_run0 0 0 0 6 (138420428953118) true = box27129_9_gram19_right := by decide +kernel

private def box27129_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram19_left.bind (run row27129Orientation.signs 32 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a561a43294a25375427042926152614231932154a0a1402140a1305210321042a650a3a0624231a29021903210a062a2964296a053546192619061506121606140))).map Grid.toRows)
private def box27129_9_gram20_run0 : Option (Grid 12) := box27129_9_gram20_run0Rows.map Grid.ofRows
private theorem box27129_9_gram20_run0_eq : (box27129_9_gram19_left.bind (run row27129Orientation.signs 32 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a561a43294a25375427042926152614231932154a0a1402140a1305210321042a650a3a0624231a29021903210a062a2964296a053546192619061506121606140)) = box27129_9_gram20_run0 := by decide +kernel

private def box27129_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram20_run0.bind (run row27129Orientation.signs 18 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a5))).map Grid.toRows)
private def box27129_9_gram20_run32 : Option (Grid 12) := box27129_9_gram20_run32Rows.map Grid.ofRows
private theorem box27129_9_gram20_run32_eq : (box27129_9_gram20_run0.bind (run row27129Orientation.signs 18 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a5)) = box27129_9_gram20_run32 := by decide +kernel

private theorem box27129_9_gram20_run : box27129_9_gram19_left.bind (run row27129Orientation.signs 50 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a561a43294a25375427042926152614231932154a0a1402140a1305210321042a650a3a0624231a29021903210a062a2964296a053546192619061506121606140) = box27129_9_gram20_run32 :=
  run_from_eq row27129Orientation.signs 32 18 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a561a43294a25375427042926152614231932154a0a1402140a1305210321042a650a3a0624231a29021903210a062a2964296a053546192619061506121606140 box27129_9_gram20_run0_eq (box27129_9_gram20_run32_eq)

def box27129_9_gram20 : Tree 12 := .close 50 0x8172715275428132829182719261526165213240714021404230321052a742a671a570a561a43294a25375427042926152614231932154a0a1402140a1305210321042a650a3a0624231a29021903210a062a2964296a053546192619061506121606140
private theorem box27129_9_gram20_checked : box27129_9_gram20.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram20_run (by decide +kernel)

private def box27129_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram19_right.bind (run row27129Orientation.signs 32 0xa75275425261652154a0a2402140423052a742a632a66394a0624231a2907540934093106310321042a6a053a06290627062a2915461926190615061216061406120))).map Grid.toRows)
private def box27129_9_gram21_run0 : Option (Grid 12) := box27129_9_gram21_run0Rows.map Grid.ofRows
private theorem box27129_9_gram21_run0_eq : (box27129_9_gram19_right.bind (run row27129Orientation.signs 32 0xa75275425261652154a0a2402140423052a742a632a66394a0624231a2907540934093106310321042a6a053a06290627062a2915461926190615061216061406120)) = box27129_9_gram21_run0 := by decide +kernel

private def box27129_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram21_run0.bind (run row27129Orientation.signs 1 0xa752))).map Grid.toRows)
private def box27129_9_gram21_run32 : Option (Grid 12) := box27129_9_gram21_run32Rows.map Grid.ofRows
private theorem box27129_9_gram21_run32_eq : (box27129_9_gram21_run0.bind (run row27129Orientation.signs 1 0xa752)) = box27129_9_gram21_run32 := by decide +kernel

private theorem box27129_9_gram21_run : box27129_9_gram19_right.bind (run row27129Orientation.signs 33 0xa75275425261652154a0a2402140423052a742a632a66394a0624231a2907540934093106310321042a6a053a06290627062a2915461926190615061216061406120) = box27129_9_gram21_run32 :=
  run_from_eq row27129Orientation.signs 32 1 0xa75275425261652154a0a2402140423052a742a632a66394a0624231a2907540934093106310321042a6a053a06290627062a2915461926190615061216061406120 box27129_9_gram21_run0_eq (box27129_9_gram21_run32_eq)

def box27129_9_gram21 : Tree 12 := .close 33 0xa75275425261652154a0a2402140423052a742a632a66394a0624231a2907540934093106310321042a6a053a06290627062a2915461926190615061216061406120
private theorem box27129_9_gram21_checked : box27129_9_gram21.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram21_run (by decide +kernel)

def box27129_9_gram19 : Tree 12 := .split 1 0xa964 0 6 (138420428953118) box27129_9_gram20 box27129_9_gram21
private theorem box27129_9_gram19_checked : box27129_9_gram19.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram19_run box27129_9_gram19_left_eq box27129_9_gram19_right_eq box27129_9_gram20_checked box27129_9_gram21_checked

private def box27129_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram18_right.bind (run row27129Orientation.signs 1 0xa964))).map Grid.toRows)
private def box27129_9_gram22_run0 : Option (Grid 12) := box27129_9_gram22_run0Rows.map Grid.ofRows
private theorem box27129_9_gram22_run0_eq : (box27129_9_gram18_right.bind (run row27129Orientation.signs 1 0xa964)) = box27129_9_gram22_run0 := by decide +kernel

private theorem box27129_9_gram22_run : box27129_9_gram18_right.bind (run row27129Orientation.signs 1 0xa964) = box27129_9_gram22_run0 :=
  box27129_9_gram22_run0_eq

private def box27129_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram22_run0 0 0 0 6 (138420428953118) false).map Grid.toRows)
private def box27129_9_gram22_left : Option (Grid 12) := box27129_9_gram22_leftRows.map Grid.ofRows
private theorem box27129_9_gram22_left_eq : splitChild? row27129Orientation.signs box27129_9_gram22_run0 0 0 0 6 (138420428953118) false = box27129_9_gram22_left := by decide +kernel

private def box27129_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram22_run0 0 0 0 6 (138420428953118) true).map Grid.toRows)
private def box27129_9_gram22_right : Option (Grid 12) := box27129_9_gram22_rightRows.map Grid.ofRows
private theorem box27129_9_gram22_right_eq : splitChild? row27129Orientation.signs box27129_9_gram22_run0 0 0 0 6 (138420428953118) true = box27129_9_gram22_right := by decide +kernel

private def box27129_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram22_left.bind (run row27129Orientation.signs 10 0x649090a6a064a053504154605061619090616140))).map Grid.toRows)
private def box27129_9_gram23_run0 : Option (Grid 12) := box27129_9_gram23_run0Rows.map Grid.ofRows
private theorem box27129_9_gram23_run0_eq : (box27129_9_gram22_left.bind (run row27129Orientation.signs 10 0x649090a6a064a053504154605061619090616140)) = box27129_9_gram23_run0 := by decide +kernel

private theorem box27129_9_gram23_run : box27129_9_gram22_left.bind (run row27129Orientation.signs 10 0x649090a6a064a053504154605061619090616140) = box27129_9_gram23_run0 :=
  box27129_9_gram23_run0_eq

def box27129_9_gram23 : Tree 12 := .close 10 0x649090a6a064a053504154605061619090616140
private theorem box27129_9_gram23_checked : box27129_9_gram23.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram23_run (by decide +kernel)

private def box27129_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram22_right.bind (run row27129Orientation.signs 18 0x3240423042a632a66394a294423193216310321042966195956192614260216061406120))).map Grid.toRows)
private def box27129_9_gram24_run0 : Option (Grid 12) := box27129_9_gram24_run0Rows.map Grid.ofRows
private theorem box27129_9_gram24_run0_eq : (box27129_9_gram22_right.bind (run row27129Orientation.signs 18 0x3240423042a632a66394a294423193216310321042966195956192614260216061406120)) = box27129_9_gram24_run0 := by decide +kernel

private theorem box27129_9_gram24_run : box27129_9_gram22_right.bind (run row27129Orientation.signs 18 0x3240423042a632a66394a294423193216310321042966195956192614260216061406120) = box27129_9_gram24_run0 :=
  box27129_9_gram24_run0_eq

def box27129_9_gram24 : Tree 12 := .close 18 0x3240423042a632a66394a294423193216310321042966195956192614260216061406120
private theorem box27129_9_gram24_checked : box27129_9_gram24.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram24_run (by decide +kernel)

def box27129_9_gram22 : Tree 12 := .split 1 0xa964 0 6 (138420428953118) box27129_9_gram23 box27129_9_gram24
private theorem box27129_9_gram22_checked : box27129_9_gram22.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box27129_9_gram22_run box27129_9_gram22_left_eq box27129_9_gram22_right_eq box27129_9_gram23_checked box27129_9_gram24_checked

def box27129_9_gram18 : Tree 12 := .split 1 0x7062 4 6 (-166408770748390) box27129_9_gram19 box27129_9_gram22
private theorem box27129_9_gram18_checked : box27129_9_gram18.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram18_run box27129_9_gram18_left_eq box27129_9_gram18_right_eq box27129_9_gram19_checked box27129_9_gram22_checked

private def box27129_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram17_right.bind (run row27129Orientation.signs 14 0x92102196916290629261906121606120219661959561926121606120))).map Grid.toRows)
private def box27129_9_gram25_run0 : Option (Grid 12) := box27129_9_gram25_run0Rows.map Grid.ofRows
private theorem box27129_9_gram25_run0_eq : (box27129_9_gram17_right.bind (run row27129Orientation.signs 14 0x92102196916290629261906121606120219661959561926121606120)) = box27129_9_gram25_run0 := by decide +kernel

private theorem box27129_9_gram25_run : box27129_9_gram17_right.bind (run row27129Orientation.signs 14 0x92102196916290629261906121606120219661959561926121606120) = box27129_9_gram25_run0 :=
  box27129_9_gram25_run0_eq

def box27129_9_gram25 : Tree 12 := .close 14 0x92102196916290629261906121606120219661959561926121606120
private theorem box27129_9_gram25_checked : box27129_9_gram25.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram25_run (by decide +kernel)

def box27129_9_gram17 : Tree 12 := .split 4 0x6195956161959561 0 6 (161441033371359) box27129_9_gram18 box27129_9_gram25
private theorem box27129_9_gram17_checked : box27129_9_gram17.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27129_9_gram17_run box27129_9_gram17_left_eq box27129_9_gram17_right_eq box27129_9_gram18_checked box27129_9_gram25_checked

private def box27129_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram16_right.bind (run row27129Orientation.signs 11 0x5210619570629561504197a65496619576a4a9649561))).map Grid.toRows)
private def box27129_9_gram26_run0 : Option (Grid 12) := box27129_9_gram26_run0Rows.map Grid.ofRows
private theorem box27129_9_gram26_run0_eq : (box27129_9_gram16_right.bind (run row27129Orientation.signs 11 0x5210619570629561504197a65496619576a4a9649561)) = box27129_9_gram26_run0 := by decide +kernel

private theorem box27129_9_gram26_run : box27129_9_gram16_right.bind (run row27129Orientation.signs 11 0x5210619570629561504197a65496619576a4a9649561) = box27129_9_gram26_run0 :=
  box27129_9_gram26_run0_eq

private def box27129_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram26_run0 0 0 0 6 (161441033371359) false).map Grid.toRows)
private def box27129_9_gram26_left : Option (Grid 12) := box27129_9_gram26_leftRows.map Grid.ofRows
private theorem box27129_9_gram26_left_eq : splitChild? row27129Orientation.signs box27129_9_gram26_run0 0 0 0 6 (161441033371359) false = box27129_9_gram26_left := by decide +kernel

private def box27129_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27129Orientation.signs box27129_9_gram26_run0 0 0 0 6 (161441033371359) true).map Grid.toRows)
private def box27129_9_gram26_right : Option (Grid 12) := box27129_9_gram26_rightRows.map Grid.ofRows
private theorem box27129_9_gram26_right_eq : splitChild? row27129Orientation.signs box27129_9_gram26_run0 0 0 0 6 (161441033371359) true = box27129_9_gram26_right := by decide +kernel

private def box27129_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram26_left.bind (run row27129Orientation.signs 25 0x604364726372607274627642423164706370427032702170746076407340714071307620732060a7a0969074976470627640))).map Grid.toRows)
private def box27129_9_gram27_run0 : Option (Grid 12) := box27129_9_gram27_run0Rows.map Grid.ofRows
private theorem box27129_9_gram27_run0_eq : (box27129_9_gram26_left.bind (run row27129Orientation.signs 25 0x604364726372607274627642423164706370427032702170746076407340714071307620732060a7a0969074976470627640)) = box27129_9_gram27_run0 := by decide +kernel

private theorem box27129_9_gram27_run : box27129_9_gram26_left.bind (run row27129Orientation.signs 25 0x604364726372607274627642423164706370427032702170746076407340714071307620732060a7a0969074976470627640) = box27129_9_gram27_run0 :=
  box27129_9_gram27_run0_eq

def box27129_9_gram27 : Tree 12 := .close 25 0x604364726372607274627642423164706370427032702170746076407340714071307620732060a7a0969074976470627640
private theorem box27129_9_gram27_checked : box27129_9_gram27.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27129_9_gram27_run (by decide +kernel)

private def box27129_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27129_9_gram26_right.bind (run row27129Orientation.signs 10 0x9162216061202196619592659561526121606120))).map Grid.toRows)
private def box27129_9_gram28_run0 : Option (Grid 12) := box27129_9_gram28_run0Rows.map Grid.ofRows
private theorem box27129_9_gram28_run0_eq : (box27129_9_gram26_right.bind (run row27129Orientation.signs 10 0x9162216061202196619592659561526121606120)) = box27129_9_gram28_run0 := by decide +kernel

private theorem box27129_9_gram28_run : box27129_9_gram26_right.bind (run row27129Orientation.signs 10 0x9162216061202196619592659561526121606120) = box27129_9_gram28_run0 :=
  box27129_9_gram28_run0_eq

def box27129_9_gram28 : Tree 12 := .close 10 0x9162216061202196619592659561526121606120
private theorem box27129_9_gram28_checked : box27129_9_gram28.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27129_9_gram28_run (by decide +kernel)

def box27129_9_gram26 : Tree 12 := .split 11 0x5210619570629561504197a65496619576a4a9649561 0 6 (161441033371359) box27129_9_gram27 box27129_9_gram28
private theorem box27129_9_gram26_checked : box27129_9_gram26.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box27129_9_gram26_run box27129_9_gram26_left_eq box27129_9_gram26_right_eq box27129_9_gram27_checked box27129_9_gram28_checked

def box27129_9_gram16 : Tree 12 := .split 7 0x6195956161959561619595616120 4 6 (-125335299288938) box27129_9_gram17 box27129_9_gram26
private theorem box27129_9_gram16_checked : box27129_9_gram16.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27129_9_gram16_run box27129_9_gram16_left_eq box27129_9_gram16_right_eq box27129_9_gram17_checked box27129_9_gram26_checked

def box27129_9_gram0 : Tree 12 := .split 14 0x3210213032102130321061b56495b19554a350a3a153a04390419031 0 6 (115399824534877) box27129_9_gram1 box27129_9_gram16
private theorem box27129_9_gram0_checked : box27129_9_gram0.checkToFrom row27129Orientation.signs (fun _ => false) box27129_9_start = true :=
  Tree.checkToFrom_split_eq box27129_9_gram0_run box27129_9_gram0_left_eq box27129_9_gram0_right_eq box27129_9_gram1_checked box27129_9_gram16_checked

def box27129_9 : CoherenceTree 12 := .box box27129_9_gram0

theorem box27129_9_checked : box27129_9.withAngles row27129Pattern row27129Orientation.signs row27129Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27129Pattern) (s := row27129Orientation.signs) (cuts := row27129Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27129_9_gram0)
    box27129_9_start_eq box27129_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
