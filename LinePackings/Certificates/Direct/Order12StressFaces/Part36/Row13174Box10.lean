module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13174Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13174 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13174_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13174Pattern row13174Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13174_10_start : Option (Grid 12) := box13174_10_startRows.map Grid.ofRows
private theorem box13174_10_start_eq : (some (angleStart row13174Pattern row13174Cuts (209329421742506, 209698857649439))) = box13174_10_start := by decide +kernel

private def box13174_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_start.bind (run row13174Orientation.signs 2 0x86baa072))).map Grid.toRows)
private def box13174_10_gram0_run0 : Option (Grid 12) := box13174_10_gram0_run0Rows.map Grid.ofRows
private theorem box13174_10_gram0_run0_eq : (box13174_10_start.bind (run row13174Orientation.signs 2 0x86baa072)) = box13174_10_gram0_run0 := by decide +kernel

private theorem box13174_10_gram0_run : box13174_10_start.bind (run row13174Orientation.signs 2 0x86baa072) = box13174_10_gram0_run0 :=
  box13174_10_gram0_run0_eq

private def box13174_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram0_run0 0 0 5 10 (126010417874826) false).map Grid.toRows)
private def box13174_10_gram0_left : Option (Grid 12) := box13174_10_gram0_leftRows.map Grid.ofRows
private theorem box13174_10_gram0_left_eq : splitChild? row13174Orientation.signs box13174_10_gram0_run0 0 0 5 10 (126010417874826) false = box13174_10_gram0_left := by decide +kernel

private def box13174_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram0_run0 0 0 5 10 (126010417874826) true).map Grid.toRows)
private def box13174_10_gram0_right : Option (Grid 12) := box13174_10_gram0_rightRows.map Grid.ofRows
private theorem box13174_10_gram0_right_eq : splitChild? row13174Orientation.signs box13174_10_gram0_run0 0 0 5 10 (126010417874826) true = box13174_10_gram0_right := by decide +kernel

private theorem box13174_10_gram1_run : box13174_10_gram0_left.bind (run row13174Orientation.signs 0 0x0) = box13174_10_gram0_left :=
  run_from_zero row13174Orientation.signs 0 box13174_10_gram0_left

private def box13174_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram0_left 0 0 5 10 (89090735617933) false).map Grid.toRows)
private def box13174_10_gram1_left : Option (Grid 12) := box13174_10_gram1_leftRows.map Grid.ofRows
private theorem box13174_10_gram1_left_eq : splitChild? row13174Orientation.signs box13174_10_gram0_left 0 0 5 10 (89090735617933) false = box13174_10_gram1_left := by decide +kernel

private def box13174_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram0_left 0 0 5 10 (89090735617933) true).map Grid.toRows)
private def box13174_10_gram1_right : Option (Grid 12) := box13174_10_gram1_rightRows.map Grid.ofRows
private theorem box13174_10_gram1_right_eq : splitChild? row13174Orientation.signs box13174_10_gram0_left 0 0 5 10 (89090735617933) true = box13174_10_gram1_right := by decide +kernel

private def box13174_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram1_left.bind (run row13174Orientation.signs 20 0x86b9a9b8b9a4a9b8b9a4a9745043403174baa9b843a5b875b7a5a3754375a57474ba54a7a8b5b7a5))).map Grid.toRows)
private def box13174_10_gram2_run0 : Option (Grid 12) := box13174_10_gram2_run0Rows.map Grid.ofRows
private theorem box13174_10_gram2_run0_eq : (box13174_10_gram1_left.bind (run row13174Orientation.signs 20 0x86b9a9b8b9a4a9b8b9a4a9745043403174baa9b843a5b875b7a5a3754375a57474ba54a7a8b5b7a5)) = box13174_10_gram2_run0 := by decide +kernel

private theorem box13174_10_gram2_run : box13174_10_gram1_left.bind (run row13174Orientation.signs 20 0x86b9a9b8b9a4a9b8b9a4a9745043403174baa9b843a5b875b7a5a3754375a57474ba54a7a8b5b7a5) = box13174_10_gram2_run0 :=
  box13174_10_gram2_run0_eq

private def box13174_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram2_run0 0 0 5 10 (74320434784569) false).map Grid.toRows)
private def box13174_10_gram2_left : Option (Grid 12) := box13174_10_gram2_leftRows.map Grid.ofRows
private theorem box13174_10_gram2_left_eq : splitChild? row13174Orientation.signs box13174_10_gram2_run0 0 0 5 10 (74320434784569) false = box13174_10_gram2_left := by decide +kernel

private def box13174_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram2_run0 0 0 5 10 (74320434784569) true).map Grid.toRows)
private def box13174_10_gram2_right : Option (Grid 12) := box13174_10_gram2_rightRows.map Grid.ofRows
private theorem box13174_10_gram2_right_eq : splitChild? row13174Orientation.signs box13174_10_gram2_run0 0 0 5 10 (74320434784569) true = box13174_10_gram2_right := by decide +kernel

private def box13174_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram2_left.bind (run row13174Orientation.signs 2 0xa587a8b5))).map Grid.toRows)
private def box13174_10_gram3_run0 : Option (Grid 12) := box13174_10_gram3_run0Rows.map Grid.ofRows
private theorem box13174_10_gram3_run0_eq : (box13174_10_gram2_left.bind (run row13174Orientation.signs 2 0xa587a8b5)) = box13174_10_gram3_run0 := by decide +kernel

private theorem box13174_10_gram3_run : box13174_10_gram2_left.bind (run row13174Orientation.signs 2 0xa587a8b5) = box13174_10_gram3_run0 :=
  box13174_10_gram3_run0_eq

def box13174_10_gram3 : Tree 12 := .close 2 0xa587a8b5
private theorem box13174_10_gram3_checked : box13174_10_gram3.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box13174_10_gram3_run (by decide +kernel)

private def box13174_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram2_right.bind (run row13174Orientation.signs 31 0xa086a053804350626052403186b965a860a8a0864375b9a4a974a054504350626052403184ba74ba54ba86b9b6a865a860a8b7a543a5a875a375b9a4a054))).map Grid.toRows)
private def box13174_10_gram4_run0 : Option (Grid 12) := box13174_10_gram4_run0Rows.map Grid.ofRows
private theorem box13174_10_gram4_run0_eq : (box13174_10_gram2_right.bind (run row13174Orientation.signs 31 0xa086a053804350626052403186b965a860a8a0864375b9a4a974a054504350626052403184ba74ba54ba86b9b6a865a860a8b7a543a5a875a375b9a4a054)) = box13174_10_gram4_run0 := by decide +kernel

private theorem box13174_10_gram4_run : box13174_10_gram2_right.bind (run row13174Orientation.signs 31 0xa086a053804350626052403186b965a860a8a0864375b9a4a974a054504350626052403184ba74ba54ba86b9b6a865a860a8b7a543a5a875a375b9a4a054) = box13174_10_gram4_run0 :=
  box13174_10_gram4_run0_eq

def box13174_10_gram4 : Tree 12 := .close 31 0xa086a053804350626052403186b965a860a8a0864375b9a4a974a054504350626052403184ba74ba54ba86b9b6a865a860a8b7a543a5a875a375b9a4a054
private theorem box13174_10_gram4_checked : box13174_10_gram4.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box13174_10_gram4_run (by decide +kernel)

def box13174_10_gram2 : Tree 12 := .split 20 0x86b9a9b8b9a4a9b8b9a4a9745043403174baa9b843a5b875b7a5a3754375a57474ba54a7a8b5b7a5 5 10 (74320434784569) box13174_10_gram3 box13174_10_gram4
private theorem box13174_10_gram2_checked : box13174_10_gram2.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box13174_10_gram2_run box13174_10_gram2_left_eq box13174_10_gram2_right_eq box13174_10_gram3_checked box13174_10_gram4_checked

private theorem box13174_10_gram5_run : box13174_10_gram1_right.bind (run row13174Orientation.signs 0 0x0) = box13174_10_gram1_right :=
  run_from_zero row13174Orientation.signs 0 box13174_10_gram1_right

private def box13174_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram1_right 0 0 5 10 (107468242198805) false).map Grid.toRows)
private def box13174_10_gram5_left : Option (Grid 12) := box13174_10_gram5_leftRows.map Grid.ofRows
private theorem box13174_10_gram5_left_eq : splitChild? row13174Orientation.signs box13174_10_gram1_right 0 0 5 10 (107468242198805) false = box13174_10_gram5_left := by decide +kernel

private def box13174_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram1_right 0 0 5 10 (107468242198805) true).map Grid.toRows)
private def box13174_10_gram5_right : Option (Grid 12) := box13174_10_gram5_rightRows.map Grid.ofRows
private theorem box13174_10_gram5_right_eq : splitChild? row13174Orientation.signs box13174_10_gram1_right 0 0 5 10 (107468242198805) true = box13174_10_gram5_right := by decide +kernel

private def box13174_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram5_left.bind (run row13174Orientation.signs 26 0x86b9a9b8b6a860a8b9a486b9a9b8b6a850a8b9a4a05486b9a9b850a8b9a4a05450434031a9b8b8754375a97474ba54bab7a5a875))).map Grid.toRows)
private def box13174_10_gram6_run0 : Option (Grid 12) := box13174_10_gram6_run0Rows.map Grid.ofRows
private theorem box13174_10_gram6_run0_eq : (box13174_10_gram5_left.bind (run row13174Orientation.signs 26 0x86b9a9b8b6a860a8b9a486b9a9b8b6a850a8b9a4a05486b9a9b850a8b9a4a05450434031a9b8b8754375a97474ba54bab7a5a875)) = box13174_10_gram6_run0 := by decide +kernel

private theorem box13174_10_gram6_run : box13174_10_gram5_left.bind (run row13174Orientation.signs 26 0x86b9a9b8b6a860a8b9a486b9a9b8b6a850a8b9a4a05486b9a9b850a8b9a4a05450434031a9b8b8754375a97474ba54bab7a5a875) = box13174_10_gram6_run0 :=
  box13174_10_gram6_run0_eq

private def box13174_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram6_run0 0 0 5 10 (98279488908369) false).map Grid.toRows)
private def box13174_10_gram6_left : Option (Grid 12) := box13174_10_gram6_leftRows.map Grid.ofRows
private theorem box13174_10_gram6_left_eq : splitChild? row13174Orientation.signs box13174_10_gram6_run0 0 0 5 10 (98279488908369) false = box13174_10_gram6_left := by decide +kernel

private def box13174_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13174Orientation.signs box13174_10_gram6_run0 0 0 5 10 (98279488908369) true).map Grid.toRows)
private def box13174_10_gram6_right : Option (Grid 12) := box13174_10_gram6_rightRows.map Grid.ofRows
private theorem box13174_10_gram6_right_eq : splitChild? row13174Orientation.signs box13174_10_gram6_run0 0 0 5 10 (98279488908369) true = box13174_10_gram6_right := by decide +kernel

private def box13174_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram6_left.bind (run row13174Orientation.signs 23 0x605265a860a8a086a05480538043504350626052403184ba54ba86b9b6a865a860a8a08643a5a875a375b9a4a054))).map Grid.toRows)
private def box13174_10_gram7_run0 : Option (Grid 12) := box13174_10_gram7_run0Rows.map Grid.ofRows
private theorem box13174_10_gram7_run0_eq : (box13174_10_gram6_left.bind (run row13174Orientation.signs 23 0x605265a860a8a086a05480538043504350626052403184ba54ba86b9b6a865a860a8a08643a5a875a375b9a4a054)) = box13174_10_gram7_run0 := by decide +kernel

private theorem box13174_10_gram7_run : box13174_10_gram6_left.bind (run row13174Orientation.signs 23 0x605265a860a8a086a05480538043504350626052403184ba54ba86b9b6a865a860a8a08643a5a875a375b9a4a054) = box13174_10_gram7_run0 :=
  box13174_10_gram7_run0_eq

def box13174_10_gram7 : Tree 12 := .close 23 0x605265a860a8a086a05480538043504350626052403184ba54ba86b9b6a865a860a8a08643a5a875a375b9a4a054
private theorem box13174_10_gram7_checked : box13174_10_gram7.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box13174_10_gram7_run (by decide +kernel)

private def box13174_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram6_right.bind (run row13174Orientation.signs 22 0xa086a05380535062605265a860a8a086a05480a350a35043a031403154ba86b9b6a8b8a543a5a875a375a054))).map Grid.toRows)
private def box13174_10_gram8_run0 : Option (Grid 12) := box13174_10_gram8_run0Rows.map Grid.ofRows
private theorem box13174_10_gram8_run0_eq : (box13174_10_gram6_right.bind (run row13174Orientation.signs 22 0xa086a05380535062605265a860a8a086a05480a350a35043a031403154ba86b9b6a8b8a543a5a875a375a054)) = box13174_10_gram8_run0 := by decide +kernel

private theorem box13174_10_gram8_run : box13174_10_gram6_right.bind (run row13174Orientation.signs 22 0xa086a05380535062605265a860a8a086a05480a350a35043a031403154ba86b9b6a8b8a543a5a875a375a054) = box13174_10_gram8_run0 :=
  box13174_10_gram8_run0_eq

def box13174_10_gram8 : Tree 12 := .close 22 0xa086a05380535062605265a860a8a086a05480a350a35043a031403154ba86b9b6a8b8a543a5a875a375a054
private theorem box13174_10_gram8_checked : box13174_10_gram8.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box13174_10_gram8_run (by decide +kernel)

def box13174_10_gram6 : Tree 12 := .split 26 0x86b9a9b8b6a860a8b9a486b9a9b8b6a850a8b9a4a05486b9a9b850a8b9a4a05450434031a9b8b8754375a97474ba54bab7a5a875 5 10 (98279488908369) box13174_10_gram7 box13174_10_gram8
private theorem box13174_10_gram6_checked : box13174_10_gram6.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box13174_10_gram6_run box13174_10_gram6_left_eq box13174_10_gram6_right_eq box13174_10_gram7_checked box13174_10_gram8_checked

private def box13174_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram5_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba))).map Grid.toRows)
private def box13174_10_gram9_run0 : Option (Grid 12) := box13174_10_gram9_run0Rows.map Grid.ofRows
private theorem box13174_10_gram9_run0_eq : (box13174_10_gram5_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba)) = box13174_10_gram9_run0 := by decide +kernel

private theorem box13174_10_gram9_run : box13174_10_gram5_right.bind (run row13174Orientation.signs 5 0xa4b5a5b454baa5b454ba) = box13174_10_gram9_run0 :=
  box13174_10_gram9_run0_eq

def box13174_10_gram9 : Tree 12 := .close 5 0xa4b5a5b454baa5b454ba
private theorem box13174_10_gram9_checked : box13174_10_gram9.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box13174_10_gram9_run (by decide +kernel)

def box13174_10_gram5 : Tree 12 := .split 0 0x0 5 10 (107468242198805) box13174_10_gram6 box13174_10_gram9
private theorem box13174_10_gram5_checked : box13174_10_gram5.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box13174_10_gram5_run box13174_10_gram5_left_eq box13174_10_gram5_right_eq box13174_10_gram6_checked box13174_10_gram9_checked

def box13174_10_gram1 : Tree 12 := .split 0 0x0 5 10 (89090735617933) box13174_10_gram2 box13174_10_gram5
private theorem box13174_10_gram1_checked : box13174_10_gram1.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box13174_10_gram1_run box13174_10_gram1_left_eq box13174_10_gram1_right_eq box13174_10_gram2_checked box13174_10_gram5_checked

private def box13174_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13174_10_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba))).map Grid.toRows)
private def box13174_10_gram10_run0 : Option (Grid 12) := box13174_10_gram10_run0Rows.map Grid.ofRows
private theorem box13174_10_gram10_run0_eq : (box13174_10_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba)) = box13174_10_gram10_run0 := by decide +kernel

private theorem box13174_10_gram10_run : box13174_10_gram0_right.bind (run row13174Orientation.signs 4 0xa5b454baa5b454ba) = box13174_10_gram10_run0 :=
  box13174_10_gram10_run0_eq

def box13174_10_gram10 : Tree 12 := .close 4 0xa5b454baa5b454ba
private theorem box13174_10_gram10_checked : box13174_10_gram10.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box13174_10_gram10_run (by decide +kernel)

def box13174_10_gram0 : Tree 12 := .split 2 0x86baa072 5 10 (126010417874826) box13174_10_gram1 box13174_10_gram10
private theorem box13174_10_gram0_checked : box13174_10_gram0.checkToFrom row13174Orientation.signs (fun _ => false) box13174_10_start = true :=
  Tree.checkToFrom_split_eq box13174_10_gram0_run box13174_10_gram0_left_eq box13174_10_gram0_right_eq box13174_10_gram1_checked box13174_10_gram10_checked

def box13174_10 : CoherenceTree 12 := .box box13174_10_gram0

theorem box13174_10_checked : box13174_10.withAngles row13174Pattern row13174Orientation.signs row13174Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13174Pattern) (s := row13174Orientation.signs) (cuts := row13174Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13174_10_gram0)
    box13174_10_start_eq box13174_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
