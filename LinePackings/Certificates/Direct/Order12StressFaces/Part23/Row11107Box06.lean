module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11107_6_start : Option (Grid 12) := box11107_6_startRows.map Grid.ofRows
private theorem box11107_6_start_eq : (some (angleStart row11107Pattern row11107Cuts (206373934487043, 206743370393976))) = box11107_6_start := by decide +kernel

private def box11107_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_start.bind (run row11107Orientation.signs 5 0xa387b8a791a7a897a7b9))).map Grid.toRows)
private def box11107_6_gram0_run0 : Option (Grid 12) := box11107_6_gram0_run0Rows.map Grid.ofRows
private theorem box11107_6_gram0_run0_eq : (box11107_6_start.bind (run row11107Orientation.signs 5 0xa387b8a791a7a897a7b9)) = box11107_6_gram0_run0 := by decide +kernel

private theorem box11107_6_gram0_run : box11107_6_start.bind (run row11107Orientation.signs 5 0xa387b8a791a7a897a7b9) = box11107_6_gram0_run0 :=
  box11107_6_gram0_run0_eq

private def box11107_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram0_run0 0 0 3 9 (116139792878994) false).map Grid.toRows)
private def box11107_6_gram0_left : Option (Grid 12) := box11107_6_gram0_leftRows.map Grid.ofRows
private theorem box11107_6_gram0_left_eq : splitChild? row11107Orientation.signs box11107_6_gram0_run0 0 0 3 9 (116139792878994) false = box11107_6_gram0_left := by decide +kernel

private def box11107_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram0_run0 0 0 3 9 (116139792878994) true).map Grid.toRows)
private def box11107_6_gram0_right : Option (Grid 12) := box11107_6_gram0_rightRows.map Grid.ofRows
private theorem box11107_6_gram0_right_eq : splitChild? row11107Orientation.signs box11107_6_gram0_run0 0 0 3 9 (116139792878994) true = box11107_6_gram0_right := by decide +kernel

private def box11107_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram0_left.bind (run row11107Orientation.signs 4 0xa398a397b3874391))).map Grid.toRows)
private def box11107_6_gram1_run0 : Option (Grid 12) := box11107_6_gram1_run0Rows.map Grid.ofRows
private theorem box11107_6_gram1_run0_eq : (box11107_6_gram0_left.bind (run row11107Orientation.signs 4 0xa398a397b3874391)) = box11107_6_gram1_run0 := by decide +kernel

private theorem box11107_6_gram1_run : box11107_6_gram0_left.bind (run row11107Orientation.signs 4 0xa398a397b3874391) = box11107_6_gram1_run0 :=
  box11107_6_gram1_run0_eq

private def box11107_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram1_run0 0 0 3 9 (70838004121503) false).map Grid.toRows)
private def box11107_6_gram1_left : Option (Grid 12) := box11107_6_gram1_leftRows.map Grid.ofRows
private theorem box11107_6_gram1_left_eq : splitChild? row11107Orientation.signs box11107_6_gram1_run0 0 0 3 9 (70838004121503) false = box11107_6_gram1_left := by decide +kernel

private def box11107_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram1_run0 0 0 3 9 (70838004121503) true).map Grid.toRows)
private def box11107_6_gram1_right : Option (Grid 12) := box11107_6_gram1_rightRows.map Grid.ofRows
private theorem box11107_6_gram1_right_eq : splitChild? row11107Orientation.signs box11107_6_gram1_run0 0 0 3 9 (70838004121503) true = box11107_6_gram1_right := by decide +kernel

private def box11107_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893))).map Grid.toRows)
private def box11107_6_gram2_run0 : Option (Grid 12) := box11107_6_gram2_run0Rows.map Grid.ofRows
private theorem box11107_6_gram2_run0_eq : (box11107_6_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893)) = box11107_6_gram2_run0 := by decide +kernel

private theorem box11107_6_gram2_run : box11107_6_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893) = box11107_6_gram2_run0 :=
  box11107_6_gram2_run0_eq

def box11107_6_gram2 : Tree 12 := .close 6 0xb873b8a9b3a9a398b397a893
private theorem box11107_6_gram2_checked : box11107_6_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_6_gram2_run (by decide +kernel)

private def box11107_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram1_right.bind (run row11107Orientation.signs 13 0xb971b96171b991b7b197b1a4b493b17343a1b397a397a1979783))).map Grid.toRows)
private def box11107_6_gram3_run0 : Option (Grid 12) := box11107_6_gram3_run0Rows.map Grid.ofRows
private theorem box11107_6_gram3_run0_eq : (box11107_6_gram1_right.bind (run row11107Orientation.signs 13 0xb971b96171b991b7b197b1a4b493b17343a1b397a397a1979783)) = box11107_6_gram3_run0 := by decide +kernel

private theorem box11107_6_gram3_run : box11107_6_gram1_right.bind (run row11107Orientation.signs 13 0xb971b96171b991b7b197b1a4b493b17343a1b397a397a1979783) = box11107_6_gram3_run0 :=
  box11107_6_gram3_run0_eq

def box11107_6_gram3 : Tree 12 := .close 13 0xb971b96171b991b7b197b1a4b493b17343a1b397a397a1979783
private theorem box11107_6_gram3_checked : box11107_6_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11107_6_gram3_run (by decide +kernel)

def box11107_6_gram1 : Tree 12 := .split 4 0xa398a397b3874391 3 9 (70838004121503) box11107_6_gram2 box11107_6_gram3
private theorem box11107_6_gram1_checked : box11107_6_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_6_gram1_run box11107_6_gram1_left_eq box11107_6_gram1_right_eq box11107_6_gram2_checked box11107_6_gram3_checked

private def box11107_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram0_right.bind (run row11107Orientation.signs 1 0xb387))).map Grid.toRows)
private def box11107_6_gram4_run0 : Option (Grid 12) := box11107_6_gram4_run0Rows.map Grid.ofRows
private theorem box11107_6_gram4_run0_eq : (box11107_6_gram0_right.bind (run row11107Orientation.signs 1 0xb387)) = box11107_6_gram4_run0 := by decide +kernel

private theorem box11107_6_gram4_run : box11107_6_gram0_right.bind (run row11107Orientation.signs 1 0xb387) = box11107_6_gram4_run0 :=
  box11107_6_gram4_run0_eq

private def box11107_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram4_run0 0 0 3 9 (161441581636485) false).map Grid.toRows)
private def box11107_6_gram4_left : Option (Grid 12) := box11107_6_gram4_leftRows.map Grid.ofRows
private theorem box11107_6_gram4_left_eq : splitChild? row11107Orientation.signs box11107_6_gram4_run0 0 0 3 9 (161441581636485) false = box11107_6_gram4_left := by decide +kernel

private def box11107_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram4_run0 0 0 3 9 (161441581636485) true).map Grid.toRows)
private def box11107_6_gram4_right : Option (Grid 12) := box11107_6_gram4_rightRows.map Grid.ofRows
private theorem box11107_6_gram4_right_eq : splitChild? row11107Orientation.signs box11107_6_gram4_run0 0 0 3 9 (161441581636485) true = box11107_6_gram4_right := by decide +kernel

private def box11107_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram4_left.bind (run row11107Orientation.signs 32 0xb971b93171b9b19791b6b19691b3b197b387b1a4b493b193b873b17343a1a341a197b387b873b38743a1a341b8a791a7a397a197b8734391a7b991a7b397a1979783))).map Grid.toRows)
private def box11107_6_gram5_run0 : Option (Grid 12) := box11107_6_gram5_run0Rows.map Grid.ofRows
private theorem box11107_6_gram5_run0_eq : (box11107_6_gram4_left.bind (run row11107Orientation.signs 32 0xb971b93171b9b19791b6b19691b3b197b387b1a4b493b193b873b17343a1a341a197b387b873b38743a1a341b8a791a7a397a197b8734391a7b991a7b397a1979783)) = box11107_6_gram5_run0 := by decide +kernel

private def box11107_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram5_run0.bind (run row11107Orientation.signs 1 0xb971))).map Grid.toRows)
private def box11107_6_gram5_run32 : Option (Grid 12) := box11107_6_gram5_run32Rows.map Grid.ofRows
private theorem box11107_6_gram5_run32_eq : (box11107_6_gram5_run0.bind (run row11107Orientation.signs 1 0xb971)) = box11107_6_gram5_run32 := by decide +kernel

private theorem box11107_6_gram5_run : box11107_6_gram4_left.bind (run row11107Orientation.signs 33 0xb971b93171b9b19791b6b19691b3b197b387b1a4b493b193b873b17343a1a341a197b387b873b38743a1a341b8a791a7a397a197b8734391a7b991a7b397a1979783) = box11107_6_gram5_run32 :=
  run_from_eq row11107Orientation.signs 32 1 0xb971b93171b9b19791b6b19691b3b197b387b1a4b493b193b873b17343a1a341a197b387b873b38743a1a341b8a791a7a397a197b8734391a7b991a7b397a1979783 box11107_6_gram5_run0_eq (box11107_6_gram5_run32_eq)

def box11107_6_gram5 : Tree 12 := .close 33 0xb971b93171b9b19791b6b19691b3b197b387b1a4b493b193b873b17343a1a341a197b387b873b38743a1a341b8a791a7a397a197b8734391a7b991a7b397a1979783
private theorem box11107_6_gram5_checked : box11107_6_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_6_gram5_run (by decide +kernel)

private def box11107_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b873a197))).map Grid.toRows)
private def box11107_6_gram6_run0 : Option (Grid 12) := box11107_6_gram6_run0Rows.map Grid.ofRows
private theorem box11107_6_gram6_run0_eq : (box11107_6_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b873a197)) = box11107_6_gram6_run0 := by decide +kernel

private theorem box11107_6_gram6_run : box11107_6_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b873a197) = box11107_6_gram6_run0 :=
  box11107_6_gram6_run0_eq

private def box11107_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram6_run0 0 0 1 9 (169985382961194) false).map Grid.toRows)
private def box11107_6_gram6_left : Option (Grid 12) := box11107_6_gram6_leftRows.map Grid.ofRows
private theorem box11107_6_gram6_left_eq : splitChild? row11107Orientation.signs box11107_6_gram6_run0 0 0 1 9 (169985382961194) false = box11107_6_gram6_left := by decide +kernel

private def box11107_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram6_run0 0 0 1 9 (169985382961194) true).map Grid.toRows)
private def box11107_6_gram6_right : Option (Grid 12) := box11107_6_gram6_rightRows.map Grid.ofRows
private theorem box11107_6_gram6_right_eq : splitChild? row11107Orientation.signs box11107_6_gram6_run0 0 0 1 9 (169985382961194) true = box11107_6_gram6_right := by decide +kernel

private def box11107_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_6_gram7_run0 : Option (Grid 12) := box11107_6_gram7_run0Rows.map Grid.ofRows
private theorem box11107_6_gram7_run0_eq : (box11107_6_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_6_gram7_run0 := by decide +kernel

private theorem box11107_6_gram7_run : box11107_6_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_6_gram7_run0 :=
  box11107_6_gram7_run0_eq

def box11107_6_gram7 : Tree 12 := .close 2 0x938797a1
private theorem box11107_6_gram7_checked : box11107_6_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11107_6_gram7_run (by decide +kernel)

private def box11107_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram6_right.bind (run row11107Orientation.signs 2 0xb196b873))).map Grid.toRows)
private def box11107_6_gram8_run0 : Option (Grid 12) := box11107_6_gram8_run0Rows.map Grid.ofRows
private theorem box11107_6_gram8_run0_eq : (box11107_6_gram6_right.bind (run row11107Orientation.signs 2 0xb196b873)) = box11107_6_gram8_run0 := by decide +kernel

private theorem box11107_6_gram8_run : box11107_6_gram6_right.bind (run row11107Orientation.signs 2 0xb196b873) = box11107_6_gram8_run0 :=
  box11107_6_gram8_run0_eq

private def box11107_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram8_run0 0 0 3 9 (184092476015230) false).map Grid.toRows)
private def box11107_6_gram8_left : Option (Grid 12) := box11107_6_gram8_leftRows.map Grid.ofRows
private theorem box11107_6_gram8_left_eq : splitChild? row11107Orientation.signs box11107_6_gram8_run0 0 0 3 9 (184092476015230) false = box11107_6_gram8_left := by decide +kernel

private def box11107_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_6_gram8_run0 0 0 3 9 (184092476015230) true).map Grid.toRows)
private def box11107_6_gram8_right : Option (Grid 12) := box11107_6_gram8_rightRows.map Grid.ofRows
private theorem box11107_6_gram8_right_eq : splitChild? row11107Orientation.signs box11107_6_gram8_run0 0 0 3 9 (184092476015230) true = box11107_6_gram8_right := by decide +kernel

private def box11107_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram8_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b8938493b193b871b1a9a197b387b893819397834391))).map Grid.toRows)
private def box11107_6_gram9_run0 : Option (Grid 12) := box11107_6_gram9_run0Rows.map Grid.ofRows
private theorem box11107_6_gram9_run0_eq : (box11107_6_gram8_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b8938493b193b871b1a9a197b387b893819397834391)) = box11107_6_gram9_run0 := by decide +kernel

private theorem box11107_6_gram9_run : box11107_6_gram8_left.bind (run row11107Orientation.signs 16 0xb187b196819491b381b3b8938493b193b871b1a9a197b387b893819397834391) = box11107_6_gram9_run0 :=
  box11107_6_gram9_run0_eq

def box11107_6_gram9 : Tree 12 := .close 16 0xb187b196819491b381b3b8938493b193b871b1a9a197b387b893819397834391
private theorem box11107_6_gram9_checked : box11107_6_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11107_6_gram9_run (by decide +kernel)

private def box11107_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_6_gram8_right.bind (run row11107Orientation.signs 17 0xb197b187b19691b381b3b893b983b873b398b8a7b387b871a7b9b1a9a19781939783))).map Grid.toRows)
private def box11107_6_gram10_run0 : Option (Grid 12) := box11107_6_gram10_run0Rows.map Grid.ofRows
private theorem box11107_6_gram10_run0_eq : (box11107_6_gram8_right.bind (run row11107Orientation.signs 17 0xb197b187b19691b381b3b893b983b873b398b8a7b387b871a7b9b1a9a19781939783)) = box11107_6_gram10_run0 := by decide +kernel

private theorem box11107_6_gram10_run : box11107_6_gram8_right.bind (run row11107Orientation.signs 17 0xb197b187b19691b381b3b893b983b873b398b8a7b387b871a7b9b1a9a19781939783) = box11107_6_gram10_run0 :=
  box11107_6_gram10_run0_eq

def box11107_6_gram10 : Tree 12 := .close 17 0xb197b187b19691b381b3b893b983b873b398b8a7b387b871a7b9b1a9a19781939783
private theorem box11107_6_gram10_checked : box11107_6_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11107_6_gram10_run (by decide +kernel)

def box11107_6_gram8 : Tree 12 := .split 2 0xb196b873 3 9 (184092476015230) box11107_6_gram9 box11107_6_gram10
private theorem box11107_6_gram8_checked : box11107_6_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box11107_6_gram8_run box11107_6_gram8_left_eq box11107_6_gram8_right_eq box11107_6_gram9_checked box11107_6_gram10_checked

def box11107_6_gram6 : Tree 12 := .split 7 0xb387b873b387b873b387b873a197 1 9 (169985382961194) box11107_6_gram7 box11107_6_gram8
private theorem box11107_6_gram6_checked : box11107_6_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box11107_6_gram6_run box11107_6_gram6_left_eq box11107_6_gram6_right_eq box11107_6_gram7_checked box11107_6_gram8_checked

def box11107_6_gram4 : Tree 12 := .split 1 0xb387 3 9 (161441581636485) box11107_6_gram5 box11107_6_gram6
private theorem box11107_6_gram4_checked : box11107_6_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_6_gram4_run box11107_6_gram4_left_eq box11107_6_gram4_right_eq box11107_6_gram5_checked box11107_6_gram6_checked

def box11107_6_gram0 : Tree 12 := .split 5 0xa387b8a791a7a897a7b9 3 9 (116139792878994) box11107_6_gram1 box11107_6_gram4
private theorem box11107_6_gram0_checked : box11107_6_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_6_start = true :=
  Tree.checkToFrom_split_eq box11107_6_gram0_run box11107_6_gram0_left_eq box11107_6_gram0_right_eq box11107_6_gram1_checked box11107_6_gram4_checked

def box11107_6 : CoherenceTree 12 := .box box11107_6_gram0

theorem box11107_6_checked : box11107_6.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11107_6_gram0)
    box11107_6_start_eq box11107_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
