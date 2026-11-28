module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11355_5_start : Option (Grid 12) := box11355_5_startRows.map Grid.ofRows
private theorem box11355_5_start_eq : (some (angleStart row11355Pattern row11355Cuts (205635062673177, 206004498580110))) = box11355_5_start := by decide +kernel

private def box11355_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361))).map Grid.toRows)
private def box11355_5_gram0_run0 : Option (Grid 12) := box11355_5_gram0_run0Rows.map Grid.ofRows
private theorem box11355_5_gram0_run0_eq : (box11355_5_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361)) = box11355_5_gram0_run0 := by decide +kernel

private theorem box11355_5_gram0_run : box11355_5_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361) = box11355_5_gram0_run0 :=
  box11355_5_gram0_run0_eq

private def box11355_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram0_run0 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11355_5_gram0_left : Option (Grid 12) := box11355_5_gram0_leftRows.map Grid.ofRows
private theorem box11355_5_gram0_left_eq : splitChild? row11355Orientation.signs box11355_5_gram0_run0 0 0 3 4 (101186307127954) false = box11355_5_gram0_left := by decide +kernel

private def box11355_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram0_run0 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11355_5_gram0_right : Option (Grid 12) := box11355_5_gram0_rightRows.map Grid.ofRows
private theorem box11355_5_gram0_right_eq : splitChild? row11355Orientation.signs box11355_5_gram0_run0 0 0 3 4 (101186307127954) true = box11355_5_gram0_right := by decide +kernel

private def box11355_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341))).map Grid.toRows)
private def box11355_5_gram1_run0 : Option (Grid 12) := box11355_5_gram1_run0Rows.map Grid.ofRows
private theorem box11355_5_gram1_run0_eq : (box11355_5_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341)) = box11355_5_gram1_run0 := by decide +kernel

private theorem box11355_5_gram1_run : box11355_5_gram0_left.bind (run row11355Orientation.signs 2 0xb3766341) = box11355_5_gram1_run0 :=
  box11355_5_gram1_run0_eq

private def box11355_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram1_run0 0 0 3 10 (-96504662743533) false).map Grid.toRows)
private def box11355_5_gram1_left : Option (Grid 12) := box11355_5_gram1_leftRows.map Grid.ofRows
private theorem box11355_5_gram1_left_eq : splitChild? row11355Orientation.signs box11355_5_gram1_run0 0 0 3 10 (-96504662743533) false = box11355_5_gram1_left := by decide +kernel

private def box11355_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram1_run0 0 0 3 10 (-96504662743533) true).map Grid.toRows)
private def box11355_5_gram1_right : Option (Grid 12) := box11355_5_gram1_rightRows.map Grid.ofRows
private theorem box11355_5_gram1_right_eq : splitChild? row11355Orientation.signs box11355_5_gram1_run0 0 0 3 10 (-96504662743533) true = box11355_5_gram1_right := by decide +kernel

private def box11355_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7))).map Grid.toRows)
private def box11355_5_gram2_run0 : Option (Grid 12) := box11355_5_gram2_run0Rows.map Grid.ofRows
private theorem box11355_5_gram2_run0_eq : (box11355_5_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7)) = box11355_5_gram2_run0 := by decide +kernel

private theorem box11355_5_gram2_run : box11355_5_gram1_left.bind (run row11355Orientation.signs 3 0xa87387b3b3a7) = box11355_5_gram2_run0 :=
  box11355_5_gram2_run0_eq

private def box11355_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram2_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11355_5_gram2_left : Option (Grid 12) := box11355_5_gram2_leftRows.map Grid.ofRows
private theorem box11355_5_gram2_left_eq : splitChild? row11355Orientation.signs box11355_5_gram2_run0 0 0 3 4 (60084930682820) false = box11355_5_gram2_left := by decide +kernel

private def box11355_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram2_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11355_5_gram2_right : Option (Grid 12) := box11355_5_gram2_rightRows.map Grid.ofRows
private theorem box11355_5_gram2_right_eq : splitChild? row11355Orientation.signs box11355_5_gram2_run0 0 0 3 4 (60084930682820) true = box11355_5_gram2_right := by decide +kernel

private theorem box11355_5_gram3_run : box11355_5_gram2_left.bind (run row11355Orientation.signs 0 0x0) = box11355_5_gram2_left :=
  run_from_zero row11355Orientation.signs 0 box11355_5_gram2_left

private def box11355_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram2_left 0 0 3 10 (-135265216996456) false).map Grid.toRows)
private def box11355_5_gram3_left : Option (Grid 12) := box11355_5_gram3_leftRows.map Grid.ofRows
private theorem box11355_5_gram3_left_eq : splitChild? row11355Orientation.signs box11355_5_gram2_left 0 0 3 10 (-135265216996456) false = box11355_5_gram3_left := by decide +kernel

private def box11355_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram2_left 0 0 3 10 (-135265216996456) true).map Grid.toRows)
private def box11355_5_gram3_right : Option (Grid 12) := box11355_5_gram3_rightRows.map Grid.ofRows
private theorem box11355_5_gram3_right_eq : splitChild? row11355Orientation.signs box11355_5_gram2_left 0 0 3 10 (-135265216996456) true = box11355_5_gram3_right := by decide +kernel

private def box11355_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram3_left.bind (run row11355Orientation.signs 12 0xa197978397a193b663b4a1b4b6a487b3ba73b3a763a7ba73))).map Grid.toRows)
private def box11355_5_gram4_run0 : Option (Grid 12) := box11355_5_gram4_run0Rows.map Grid.ofRows
private theorem box11355_5_gram4_run0_eq : (box11355_5_gram3_left.bind (run row11355Orientation.signs 12 0xa197978397a193b663b4a1b4b6a487b3ba73b3a763a7ba73)) = box11355_5_gram4_run0 := by decide +kernel

private theorem box11355_5_gram4_run : box11355_5_gram3_left.bind (run row11355Orientation.signs 12 0xa197978397a193b663b4a1b4b6a487b3ba73b3a763a7ba73) = box11355_5_gram4_run0 :=
  box11355_5_gram4_run0_eq

def box11355_5_gram4 : Tree 12 := .close 12 0xa197978397a193b663b4a1b4b6a487b3ba73b3a763a7ba73
private theorem box11355_5_gram4_checked : box11355_5_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_5_gram4_run (by decide +kernel)

private def box11355_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram3_right.bind (run row11355Orientation.signs 2 0xa873b3a7))).map Grid.toRows)
private def box11355_5_gram5_run0 : Option (Grid 12) := box11355_5_gram5_run0Rows.map Grid.ofRows
private theorem box11355_5_gram5_run0_eq : (box11355_5_gram3_right.bind (run row11355Orientation.signs 2 0xa873b3a7)) = box11355_5_gram5_run0 := by decide +kernel

private theorem box11355_5_gram5_run : box11355_5_gram3_right.bind (run row11355Orientation.signs 2 0xa873b3a7) = box11355_5_gram5_run0 :=
  box11355_5_gram5_run0_eq

private def box11355_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram5_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11355_5_gram5_left : Option (Grid 12) := box11355_5_gram5_leftRows.map Grid.ofRows
private theorem box11355_5_gram5_left_eq : splitChild? row11355Orientation.signs box11355_5_gram5_run0 0 0 3 4 (39534242460253) false = box11355_5_gram5_left := by decide +kernel

private def box11355_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_5_gram5_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11355_5_gram5_right : Option (Grid 12) := box11355_5_gram5_rightRows.map Grid.ofRows
private theorem box11355_5_gram5_right_eq : splitChild? row11355Orientation.signs box11355_5_gram5_run0 0 0 3 4 (39534242460253) true = box11355_5_gram5_right := by decide +kernel

private def box11355_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341))).map Grid.toRows)
private def box11355_5_gram6_run0 : Option (Grid 12) := box11355_5_gram6_run0Rows.map Grid.ofRows
private theorem box11355_5_gram6_run0_eq : (box11355_5_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341)) = box11355_5_gram6_run0 := by decide +kernel

private theorem box11355_5_gram6_run : box11355_5_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341) = box11355_5_gram6_run0 :=
  box11355_5_gram6_run0_eq

def box11355_5_gram6 : Tree 12 := .close 2 0xa6436341
private theorem box11355_5_gram6_checked : box11355_5_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_5_gram6_run (by decide +kernel)

private def box11355_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143))).map Grid.toRows)
private def box11355_5_gram7_run0 : Option (Grid 12) := box11355_5_gram7_run0Rows.map Grid.ofRows
private theorem box11355_5_gram7_run0_eq : (box11355_5_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143)) = box11355_5_gram7_run0 := by decide +kernel

private theorem box11355_5_gram7_run : box11355_5_gram5_right.bind (run row11355Orientation.signs 9 0x91839143938181a993b663b4a1b4b1438143) = box11355_5_gram7_run0 :=
  box11355_5_gram7_run0_eq

def box11355_5_gram7 : Tree 12 := .close 9 0x91839143938181a993b663b4a1b4b1438143
private theorem box11355_5_gram7_checked : box11355_5_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_5_gram7_run (by decide +kernel)

def box11355_5_gram5 : Tree 12 := .split 2 0xa873b3a7 3 4 (39534242460253) box11355_5_gram6 box11355_5_gram7
private theorem box11355_5_gram5_checked : box11355_5_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_5_gram5_run box11355_5_gram5_left_eq box11355_5_gram5_right_eq box11355_5_gram6_checked box11355_5_gram7_checked

def box11355_5_gram3 : Tree 12 := .split 0 0x0 3 10 (-135265216996456) box11355_5_gram4 box11355_5_gram5
private theorem box11355_5_gram3_checked : box11355_5_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_5_gram3_run box11355_5_gram3_left_eq box11355_5_gram3_right_eq box11355_5_gram4_checked box11355_5_gram5_checked

private def box11355_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram2_right.bind (run row11355Orientation.signs 32 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b486946194b843814397a18490213076a9b3a791a7ba9790b68496a276b17697838673b2637263603297a190313240214093b663b46394609475b3b043b04190414031))).map Grid.toRows)
private def box11355_5_gram8_run0 : Option (Grid 12) := box11355_5_gram8_run0Rows.map Grid.ofRows
private theorem box11355_5_gram8_run0_eq : (box11355_5_gram2_right.bind (run row11355Orientation.signs 32 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b486946194b843814397a18490213076a9b3a791a7ba9790b68496a276b17697838673b2637263603297a190313240214093b663b46394609475b3b043b04190414031)) = box11355_5_gram8_run0 := by decide +kernel

private def box11355_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram8_run0.bind (run row11355Orientation.signs 19 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b48694))).map Grid.toRows)
private def box11355_5_gram8_run32 : Option (Grid 12) := box11355_5_gram8_run32Rows.map Grid.ofRows
private theorem box11355_5_gram8_run32_eq : (box11355_5_gram8_run0.bind (run row11355Orientation.signs 19 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b48694)) = box11355_5_gram8_run32 := by decide +kernel

private theorem box11355_5_gram8_run : box11355_5_gram2_right.bind (run row11355Orientation.signs 51 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b486946194b843814397a18490213076a9b3a791a7ba9790b68496a276b17697838673b2637263603297a190313240214093b663b46394609475b3b043b04190414031) = box11355_5_gram8_run32 :=
  run_from_eq row11355Orientation.signs 32 19 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b486946194b843814397a18490213076a9b3a791a7ba9790b68496a276b17697838673b2637263603297a190313240214093b663b46394609475b3b043b04190414031 box11355_5_gram8_run0_eq (box11355_5_gram8_run32_eq)

def box11355_5_gram8 : Tree 12 := .close 51 0x72b672b5b28576a182a1a871b8618761a2617261a83176a981a971a991a7b17682b5a1b486946194b843814397a18490213076a9b3a791a7ba9790b68496a276b17697838673b2637263603297a190313240214093b663b46394609475b3b043b04190414031
private theorem box11355_5_gram8_checked : box11355_5_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_5_gram8_run (by decide +kernel)

def box11355_5_gram2 : Tree 12 := .split 3 0xa87387b3b3a7 3 4 (60084930682820) box11355_5_gram3 box11355_5_gram8
private theorem box11355_5_gram2_checked : box11355_5_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_5_gram2_run box11355_5_gram2_left_eq box11355_5_gram2_right_eq box11355_5_gram3_checked box11355_5_gram8_checked

private def box11355_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram1_right.bind (run row11355Orientation.signs 14 0xb194b9a3ba73b163b361a3b9b3a9a3b763b7b376b3a963a993a193ba))).map Grid.toRows)
private def box11355_5_gram9_run0 : Option (Grid 12) := box11355_5_gram9_run0Rows.map Grid.ofRows
private theorem box11355_5_gram9_run0_eq : (box11355_5_gram1_right.bind (run row11355Orientation.signs 14 0xb194b9a3ba73b163b361a3b9b3a9a3b763b7b376b3a963a993a193ba)) = box11355_5_gram9_run0 := by decide +kernel

private theorem box11355_5_gram9_run : box11355_5_gram1_right.bind (run row11355Orientation.signs 14 0xb194b9a3ba73b163b361a3b9b3a9a3b763b7b376b3a963a993a193ba) = box11355_5_gram9_run0 :=
  box11355_5_gram9_run0_eq

def box11355_5_gram9 : Tree 12 := .close 14 0xb194b9a3ba73b163b361a3b9b3a9a3b763b7b376b3a963a993a193ba
private theorem box11355_5_gram9_checked : box11355_5_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11355_5_gram9_run (by decide +kernel)

def box11355_5_gram1 : Tree 12 := .split 2 0xb3766341 3 10 (-96504662743533) box11355_5_gram2 box11355_5_gram9
private theorem box11355_5_gram1_checked : box11355_5_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_5_gram1_run box11355_5_gram1_left_eq box11355_5_gram1_right_eq box11355_5_gram2_checked box11355_5_gram9_checked

private def box11355_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_5_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_5_gram10_run0 : Option (Grid 12) := box11355_5_gram10_run0Rows.map Grid.ofRows
private theorem box11355_5_gram10_run0_eq : (box11355_5_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_5_gram10_run0 := by decide +kernel

private theorem box11355_5_gram10_run : box11355_5_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_5_gram10_run0 :=
  box11355_5_gram10_run0_eq

def box11355_5_gram10 : Tree 12 := .close 1 0x3041
private theorem box11355_5_gram10_checked : box11355_5_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_5_gram10_run (by decide +kernel)

def box11355_5_gram0 : Tree 12 := .split 5 0xa3b797a663b476a1b361 3 4 (101186307127954) box11355_5_gram1 box11355_5_gram10
private theorem box11355_5_gram0_checked : box11355_5_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_5_start = true :=
  Tree.checkToFrom_split_eq box11355_5_gram0_run box11355_5_gram0_left_eq box11355_5_gram0_right_eq box11355_5_gram1_checked box11355_5_gram10_checked

def box11355_5 : CoherenceTree 12 := .box box11355_5_gram0

theorem box11355_5_checked : box11355_5.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11355_5_gram0)
    box11355_5_start_eq box11355_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
