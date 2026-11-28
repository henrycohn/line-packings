module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11107_7_start : Option (Grid 12) := box11107_7_startRows.map Grid.ofRows
private theorem box11107_7_start_eq : (some (angleStart row11107Pattern row11107Cuts (206743370393976, 207112806300908))) = box11107_7_start := by decide +kernel

private def box11107_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_start.bind (run row11107Orientation.signs 5 0x91a7a197a387a897a7b9))).map Grid.toRows)
private def box11107_7_gram0_run0 : Option (Grid 12) := box11107_7_gram0_run0Rows.map Grid.ofRows
private theorem box11107_7_gram0_run0_eq : (box11107_7_start.bind (run row11107Orientation.signs 5 0x91a7a197a387a897a7b9)) = box11107_7_gram0_run0 := by decide +kernel

private theorem box11107_7_gram0_run : box11107_7_start.bind (run row11107Orientation.signs 5 0x91a7a197a387a897a7b9) = box11107_7_gram0_run0 :=
  box11107_7_gram0_run0_eq

private def box11107_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram0_run0 0 0 3 9 (116833522949415) false).map Grid.toRows)
private def box11107_7_gram0_left : Option (Grid 12) := box11107_7_gram0_leftRows.map Grid.ofRows
private theorem box11107_7_gram0_left_eq : splitChild? row11107Orientation.signs box11107_7_gram0_run0 0 0 3 9 (116833522949415) false = box11107_7_gram0_left := by decide +kernel

private def box11107_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram0_run0 0 0 3 9 (116833522949415) true).map Grid.toRows)
private def box11107_7_gram0_right : Option (Grid 12) := box11107_7_gram0_rightRows.map Grid.ofRows
private theorem box11107_7_gram0_right_eq : splitChild? row11107Orientation.signs box11107_7_gram0_run0 0 0 3 9 (116833522949415) true = box11107_7_gram0_right := by decide +kernel

private def box11107_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram0_left.bind (run row11107Orientation.signs 2 0xa397b387))).map Grid.toRows)
private def box11107_7_gram1_run0 : Option (Grid 12) := box11107_7_gram1_run0Rows.map Grid.ofRows
private theorem box11107_7_gram1_run0_eq : (box11107_7_gram0_left.bind (run row11107Orientation.signs 2 0xa397b387)) = box11107_7_gram1_run0 := by decide +kernel

private theorem box11107_7_gram1_run : box11107_7_gram0_left.bind (run row11107Orientation.signs 2 0xa397b387) = box11107_7_gram1_run0 :=
  box11107_7_gram1_run0_eq

private def box11107_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram1_run0 0 0 3 9 (71693881273668) false).map Grid.toRows)
private def box11107_7_gram1_left : Option (Grid 12) := box11107_7_gram1_leftRows.map Grid.ofRows
private theorem box11107_7_gram1_left_eq : splitChild? row11107Orientation.signs box11107_7_gram1_run0 0 0 3 9 (71693881273668) false = box11107_7_gram1_left := by decide +kernel

private def box11107_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram1_run0 0 0 3 9 (71693881273668) true).map Grid.toRows)
private def box11107_7_gram1_right : Option (Grid 12) := box11107_7_gram1_rightRows.map Grid.ofRows
private theorem box11107_7_gram1_right_eq : splitChild? row11107Orientation.signs box11107_7_gram1_run0 0 0 3 9 (71693881273668) true = box11107_7_gram1_right := by decide +kernel

private def box11107_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893))).map Grid.toRows)
private def box11107_7_gram2_run0 : Option (Grid 12) := box11107_7_gram2_run0Rows.map Grid.ofRows
private theorem box11107_7_gram2_run0_eq : (box11107_7_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893)) = box11107_7_gram2_run0 := by decide +kernel

private theorem box11107_7_gram2_run : box11107_7_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893) = box11107_7_gram2_run0 :=
  box11107_7_gram2_run0_eq

def box11107_7_gram2 : Tree 12 := .close 6 0xb873b8a9b3a9a398b397a893
private theorem box11107_7_gram2_checked : box11107_7_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_7_gram2_run (by decide +kernel)

private def box11107_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram1_right.bind (run row11107Orientation.signs 24 0xa031a130a397a0977093978393b1903191b7b197b1a490a3b493b193b17343a1a341a041b397a397a197978343919031))).map Grid.toRows)
private def box11107_7_gram3_run0 : Option (Grid 12) := box11107_7_gram3_run0Rows.map Grid.ofRows
private theorem box11107_7_gram3_run0_eq : (box11107_7_gram1_right.bind (run row11107Orientation.signs 24 0xa031a130a397a0977093978393b1903191b7b197b1a490a3b493b193b17343a1a341a041b397a397a197978343919031)) = box11107_7_gram3_run0 := by decide +kernel

private theorem box11107_7_gram3_run : box11107_7_gram1_right.bind (run row11107Orientation.signs 24 0xa031a130a397a0977093978393b1903191b7b197b1a490a3b493b193b17343a1a341a041b397a397a197978343919031) = box11107_7_gram3_run0 :=
  box11107_7_gram3_run0_eq

def box11107_7_gram3 : Tree 12 := .close 24 0xa031a130a397a0977093978393b1903191b7b197b1a490a3b493b193b17343a1a341a041b397a397a197978343919031
private theorem box11107_7_gram3_checked : box11107_7_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11107_7_gram3_run (by decide +kernel)

def box11107_7_gram1 : Tree 12 := .split 2 0xa397b387 3 9 (71693881273668) box11107_7_gram2 box11107_7_gram3
private theorem box11107_7_gram1_checked : box11107_7_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_7_gram1_run box11107_7_gram1_left_eq box11107_7_gram1_right_eq box11107_7_gram2_checked box11107_7_gram3_checked

private theorem box11107_7_gram4_run : box11107_7_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_7_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_7_gram0_right

private def box11107_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram0_right 0 0 3 9 (161973164625161) false).map Grid.toRows)
private def box11107_7_gram4_left : Option (Grid 12) := box11107_7_gram4_leftRows.map Grid.ofRows
private theorem box11107_7_gram4_left_eq : splitChild? row11107Orientation.signs box11107_7_gram0_right 0 0 3 9 (161973164625161) false = box11107_7_gram4_left := by decide +kernel

private def box11107_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram0_right 0 0 3 9 (161973164625161) true).map Grid.toRows)
private def box11107_7_gram4_right : Option (Grid 12) := box11107_7_gram4_rightRows.map Grid.ofRows
private theorem box11107_7_gram4_right_eq : splitChild? row11107Orientation.signs box11107_7_gram0_right 0 0 3 9 (161973164625161) true = box11107_7_gram4_right := by decide +kernel

private def box11107_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram4_left.bind (run row11107Orientation.signs 13 0xb387b873b387b873b387b873b387b873b387b8a791a7a7b99783))).map Grid.toRows)
private def box11107_7_gram5_run0 : Option (Grid 12) := box11107_7_gram5_run0Rows.map Grid.ofRows
private theorem box11107_7_gram5_run0_eq : (box11107_7_gram4_left.bind (run row11107Orientation.signs 13 0xb387b873b387b873b387b873b387b873b387b8a791a7a7b99783)) = box11107_7_gram5_run0 := by decide +kernel

private theorem box11107_7_gram5_run : box11107_7_gram4_left.bind (run row11107Orientation.signs 13 0xb387b873b387b873b387b873b387b873b387b8a791a7a7b99783) = box11107_7_gram5_run0 :=
  box11107_7_gram5_run0_eq

private def box11107_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram5_run0 0 0 1 9 (173192915747266) false).map Grid.toRows)
private def box11107_7_gram5_left : Option (Grid 12) := box11107_7_gram5_leftRows.map Grid.ofRows
private theorem box11107_7_gram5_left_eq : splitChild? row11107Orientation.signs box11107_7_gram5_run0 0 0 1 9 (173192915747266) false = box11107_7_gram5_left := by decide +kernel

private def box11107_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram5_run0 0 0 1 9 (173192915747266) true).map Grid.toRows)
private def box11107_7_gram5_right : Option (Grid 12) := box11107_7_gram5_rightRows.map Grid.ofRows
private theorem box11107_7_gram5_right_eq : splitChild? row11107Orientation.signs box11107_7_gram5_run0 0 0 1 9 (173192915747266) true = box11107_7_gram5_right := by decide +kernel

private def box11107_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram5_left.bind (run row11107Orientation.signs 7 0xb19791b6b1966194b193b17397a1))).map Grid.toRows)
private def box11107_7_gram6_run0 : Option (Grid 12) := box11107_7_gram6_run0Rows.map Grid.ofRows
private theorem box11107_7_gram6_run0_eq : (box11107_7_gram5_left.bind (run row11107Orientation.signs 7 0xb19791b6b1966194b193b17397a1)) = box11107_7_gram6_run0 := by decide +kernel

private theorem box11107_7_gram6_run : box11107_7_gram5_left.bind (run row11107Orientation.signs 7 0xb19791b6b1966194b193b17397a1) = box11107_7_gram6_run0 :=
  box11107_7_gram6_run0_eq

def box11107_7_gram6 : Tree 12 := .close 7 0xb19791b6b1966194b193b17397a1
private theorem box11107_7_gram6_checked : box11107_7_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11107_7_gram6_run (by decide +kernel)

private def box11107_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram5_right.bind (run row11107Orientation.signs 8 0xb983b87393b1b391b387b196b873b173))).map Grid.toRows)
private def box11107_7_gram7_run0 : Option (Grid 12) := box11107_7_gram7_run0Rows.map Grid.ofRows
private theorem box11107_7_gram7_run0_eq : (box11107_7_gram5_right.bind (run row11107Orientation.signs 8 0xb983b87393b1b391b387b196b873b173)) = box11107_7_gram7_run0 := by decide +kernel

private theorem box11107_7_gram7_run : box11107_7_gram5_right.bind (run row11107Orientation.signs 8 0xb983b87393b1b391b387b196b873b173) = box11107_7_gram7_run0 :=
  box11107_7_gram7_run0_eq

def box11107_7_gram7 : Tree 12 := .close 8 0xb983b87393b1b391b387b196b873b173
private theorem box11107_7_gram7_checked : box11107_7_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11107_7_gram7_run (by decide +kernel)

def box11107_7_gram5 : Tree 12 := .split 13 0xb387b873b387b873b387b873b387b873b387b8a791a7a7b99783 1 9 (173192915747266) box11107_7_gram6 box11107_7_gram7
private theorem box11107_7_gram5_checked : box11107_7_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box11107_7_gram5_run box11107_7_gram5_left_eq box11107_7_gram5_right_eq box11107_7_gram6_checked box11107_7_gram7_checked

private def box11107_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram4_right.bind (run row11107Orientation.signs 8 0xb387b873b387b873b387b873b387b8a7))).map Grid.toRows)
private def box11107_7_gram8_run0 : Option (Grid 12) := box11107_7_gram8_run0Rows.map Grid.ofRows
private theorem box11107_7_gram8_run0_eq : (box11107_7_gram4_right.bind (run row11107Orientation.signs 8 0xb387b873b387b873b387b873b387b8a7)) = box11107_7_gram8_run0 := by decide +kernel

private theorem box11107_7_gram8_run : box11107_7_gram4_right.bind (run row11107Orientation.signs 8 0xb387b873b387b873b387b873b387b8a7) = box11107_7_gram8_run0 :=
  box11107_7_gram8_run0_eq

private def box11107_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram8_run0 0 0 1 9 (168284903918056) false).map Grid.toRows)
private def box11107_7_gram8_left : Option (Grid 12) := box11107_7_gram8_leftRows.map Grid.ofRows
private theorem box11107_7_gram8_left_eq : splitChild? row11107Orientation.signs box11107_7_gram8_run0 0 0 1 9 (168284903918056) false = box11107_7_gram8_left := by decide +kernel

private def box11107_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram8_run0 0 0 1 9 (168284903918056) true).map Grid.toRows)
private def box11107_7_gram8_right : Option (Grid 12) := box11107_7_gram8_rightRows.map Grid.ofRows
private theorem box11107_7_gram8_right_eq : splitChild? row11107Orientation.signs box11107_7_gram8_run0 0 0 1 9 (168284903918056) true = box11107_7_gram8_right := by decide +kernel

private def box11107_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram8_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_7_gram9_run0 : Option (Grid 12) := box11107_7_gram9_run0Rows.map Grid.ofRows
private theorem box11107_7_gram9_run0_eq : (box11107_7_gram8_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_7_gram9_run0 := by decide +kernel

private theorem box11107_7_gram9_run : box11107_7_gram8_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_7_gram9_run0 :=
  box11107_7_gram9_run0_eq

def box11107_7_gram9 : Tree 12 := .close 2 0x938797a1
private theorem box11107_7_gram9_checked : box11107_7_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11107_7_gram9_run (by decide +kernel)

private def box11107_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram8_right.bind (run row11107Orientation.signs 6 0xb873b387b196b87384534391))).map Grid.toRows)
private def box11107_7_gram10_run0 : Option (Grid 12) := box11107_7_gram10_run0Rows.map Grid.ofRows
private theorem box11107_7_gram10_run0_eq : (box11107_7_gram8_right.bind (run row11107Orientation.signs 6 0xb873b387b196b87384534391)) = box11107_7_gram10_run0 := by decide +kernel

private theorem box11107_7_gram10_run : box11107_7_gram8_right.bind (run row11107Orientation.signs 6 0xb873b387b196b87384534391) = box11107_7_gram10_run0 :=
  box11107_7_gram10_run0_eq

private def box11107_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram10_run0 0 0 3 9 (184542985463034) false).map Grid.toRows)
private def box11107_7_gram10_left : Option (Grid 12) := box11107_7_gram10_leftRows.map Grid.ofRows
private theorem box11107_7_gram10_left_eq : splitChild? row11107Orientation.signs box11107_7_gram10_run0 0 0 3 9 (184542985463034) false = box11107_7_gram10_left := by decide +kernel

private def box11107_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_7_gram10_run0 0 0 3 9 (184542985463034) true).map Grid.toRows)
private def box11107_7_gram10_right : Option (Grid 12) := box11107_7_gram10_rightRows.map Grid.ofRows
private theorem box11107_7_gram10_right_eq : splitChild? row11107Orientation.signs box11107_7_gram10_run0 0 0 3 9 (184542985463034) true = box11107_7_gram10_right := by decide +kernel

private def box11107_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram10_left.bind (run row11107Orientation.signs 9 0xb19691b3b193b173b387b893b873b3979783))).map Grid.toRows)
private def box11107_7_gram11_run0 : Option (Grid 12) := box11107_7_gram11_run0Rows.map Grid.ofRows
private theorem box11107_7_gram11_run0_eq : (box11107_7_gram10_left.bind (run row11107Orientation.signs 9 0xb19691b3b193b173b387b893b873b3979783)) = box11107_7_gram11_run0 := by decide +kernel

private theorem box11107_7_gram11_run : box11107_7_gram10_left.bind (run row11107Orientation.signs 9 0xb19691b3b193b173b387b893b873b3979783) = box11107_7_gram11_run0 :=
  box11107_7_gram11_run0_eq

def box11107_7_gram11 : Tree 12 := .close 9 0xb19691b3b193b173b387b893b873b3979783
private theorem box11107_7_gram11_checked : box11107_7_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11107_7_gram11_run (by decide +kernel)

private def box11107_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_7_gram10_right.bind (run row11107Orientation.signs 31 0x843143ba81b7b8a7b3878194b483a873a341849043104398b8a7a387a8734081a34184904398a8b7a3b78493b8714031a7b9b1a94398a197819397839031))).map Grid.toRows)
private def box11107_7_gram12_run0 : Option (Grid 12) := box11107_7_gram12_run0Rows.map Grid.ofRows
private theorem box11107_7_gram12_run0_eq : (box11107_7_gram10_right.bind (run row11107Orientation.signs 31 0x843143ba81b7b8a7b3878194b483a873a341849043104398b8a7a387a8734081a34184904398a8b7a3b78493b8714031a7b9b1a94398a197819397839031)) = box11107_7_gram12_run0 := by decide +kernel

private theorem box11107_7_gram12_run : box11107_7_gram10_right.bind (run row11107Orientation.signs 31 0x843143ba81b7b8a7b3878194b483a873a341849043104398b8a7a387a8734081a34184904398a8b7a3b78493b8714031a7b9b1a94398a197819397839031) = box11107_7_gram12_run0 :=
  box11107_7_gram12_run0_eq

def box11107_7_gram12 : Tree 12 := .close 31 0x843143ba81b7b8a7b3878194b483a873a341849043104398b8a7a387a8734081a34184904398a8b7a3b78493b8714031a7b9b1a94398a197819397839031
private theorem box11107_7_gram12_checked : box11107_7_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11107_7_gram12_run (by decide +kernel)

def box11107_7_gram10 : Tree 12 := .split 6 0xb873b387b196b87384534391 3 9 (184542985463034) box11107_7_gram11 box11107_7_gram12
private theorem box11107_7_gram10_checked : box11107_7_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11107_7_gram10_run box11107_7_gram10_left_eq box11107_7_gram10_right_eq box11107_7_gram11_checked box11107_7_gram12_checked

def box11107_7_gram8 : Tree 12 := .split 8 0xb387b873b387b873b387b873b387b8a7 1 9 (168284903918056) box11107_7_gram9 box11107_7_gram10
private theorem box11107_7_gram8_checked : box11107_7_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box11107_7_gram8_run box11107_7_gram8_left_eq box11107_7_gram8_right_eq box11107_7_gram9_checked box11107_7_gram10_checked

def box11107_7_gram4 : Tree 12 := .split 0 0x0 3 9 (161973164625161) box11107_7_gram5 box11107_7_gram8
private theorem box11107_7_gram4_checked : box11107_7_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_7_gram4_run box11107_7_gram4_left_eq box11107_7_gram4_right_eq box11107_7_gram5_checked box11107_7_gram8_checked

def box11107_7_gram0 : Tree 12 := .split 5 0x91a7a197a387a897a7b9 3 9 (116833522949415) box11107_7_gram1 box11107_7_gram4
private theorem box11107_7_gram0_checked : box11107_7_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_7_start = true :=
  Tree.checkToFrom_split_eq box11107_7_gram0_run box11107_7_gram0_left_eq box11107_7_gram0_right_eq box11107_7_gram1_checked box11107_7_gram4_checked

def box11107_7 : CoherenceTree 12 := .box box11107_7_gram0

theorem box11107_7_checked : box11107_7.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11107_7_gram0)
    box11107_7_start_eq box11107_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
