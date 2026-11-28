module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11107_5_start : Option (Grid 12) := box11107_5_startRows.map Grid.ofRows
private theorem box11107_5_start_eq : (some (angleStart row11107Pattern row11107Cuts (206004498580110, 206373934487043))) = box11107_5_start := by decide +kernel

private def box11107_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_start.bind (run row11107Orientation.signs 9 0xa3b7a197b387a04191a7a197b8a7a7b9a6b9))).map Grid.toRows)
private def box11107_5_gram0_run0 : Option (Grid 12) := box11107_5_gram0_run0Rows.map Grid.ofRows
private theorem box11107_5_gram0_run0_eq : (box11107_5_start.bind (run row11107Orientation.signs 9 0xa3b7a197b387a04191a7a197b8a7a7b9a6b9)) = box11107_5_gram0_run0 := by decide +kernel

private theorem box11107_5_gram0_run : box11107_5_start.bind (run row11107Orientation.signs 9 0xa3b7a197b387a04191a7a197b8a7a7b9a6b9) = box11107_5_gram0_run0 :=
  box11107_5_gram0_run0_eq

private def box11107_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram0_run0 0 0 3 9 (115447380884958) false).map Grid.toRows)
private def box11107_5_gram0_left : Option (Grid 12) := box11107_5_gram0_leftRows.map Grid.ofRows
private theorem box11107_5_gram0_left_eq : splitChild? row11107Orientation.signs box11107_5_gram0_run0 0 0 3 9 (115447380884958) false = box11107_5_gram0_left := by decide +kernel

private def box11107_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram0_run0 0 0 3 9 (115447380884958) true).map Grid.toRows)
private def box11107_5_gram0_right : Option (Grid 12) := box11107_5_gram0_rightRows.map Grid.ofRows
private theorem box11107_5_gram0_right_eq : splitChild? row11107Orientation.signs box11107_5_gram0_run0 0 0 3 9 (115447380884958) true = box11107_5_gram0_right := by decide +kernel

private def box11107_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram0_left.bind (run row11107Orientation.signs 32 0x54bab45343a1a34154ba75a8b45354ba84a3a893b45343a1a34154bab45343a1a34154bab45354bab45343a1a34154bab45343a1a34154bab5a3b49343a1a341b397a3974391))).map Grid.toRows)
private def box11107_5_gram1_run0 : Option (Grid 12) := box11107_5_gram1_run0Rows.map Grid.ofRows
private theorem box11107_5_gram1_run0_eq : (box11107_5_gram0_left.bind (run row11107Orientation.signs 32 0x54bab45343a1a34154ba75a8b45354ba84a3a893b45343a1a34154bab45343a1a34154bab45354bab45343a1a34154bab45343a1a34154bab5a3b49343a1a341b397a3974391)) = box11107_5_gram1_run0 := by decide +kernel

private def box11107_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram1_run0.bind (run row11107Orientation.signs 3 0x54bab45343a1))).map Grid.toRows)
private def box11107_5_gram1_run32 : Option (Grid 12) := box11107_5_gram1_run32Rows.map Grid.ofRows
private theorem box11107_5_gram1_run32_eq : (box11107_5_gram1_run0.bind (run row11107Orientation.signs 3 0x54bab45343a1)) = box11107_5_gram1_run32 := by decide +kernel

private theorem box11107_5_gram1_run : box11107_5_gram0_left.bind (run row11107Orientation.signs 35 0x54bab45343a1a34154ba75a8b45354ba84a3a893b45343a1a34154bab45343a1a34154bab45354bab45343a1a34154bab45343a1a34154bab5a3b49343a1a341b397a3974391) = box11107_5_gram1_run32 :=
  run_from_eq row11107Orientation.signs 32 3 0x54bab45343a1a34154ba75a8b45354ba84a3a893b45343a1a34154bab45343a1a34154bab45354bab45343a1a34154bab45343a1a34154bab5a3b49343a1a341b397a3974391 box11107_5_gram1_run0_eq (box11107_5_gram1_run32_eq)

private def box11107_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram1_run32 0 0 3 9 (69984104083915) false).map Grid.toRows)
private def box11107_5_gram1_left : Option (Grid 12) := box11107_5_gram1_leftRows.map Grid.ofRows
private theorem box11107_5_gram1_left_eq : splitChild? row11107Orientation.signs box11107_5_gram1_run32 0 0 3 9 (69984104083915) false = box11107_5_gram1_left := by decide +kernel

private def box11107_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram1_run32 0 0 3 9 (69984104083915) true).map Grid.toRows)
private def box11107_5_gram1_right : Option (Grid 12) := box11107_5_gram1_rightRows.map Grid.ofRows
private theorem box11107_5_gram1_right_eq : splitChild? row11107Orientation.signs box11107_5_gram1_run32 0 0 3 9 (69984104083915) true = box11107_5_gram1_right := by decide +kernel

private def box11107_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram1_left.bind (run row11107Orientation.signs 16 0x9873974193baa3b993a8a39891a7b397a397a19774a5a893a793759395837483))).map Grid.toRows)
private def box11107_5_gram2_run0 : Option (Grid 12) := box11107_5_gram2_run0Rows.map Grid.ofRows
private theorem box11107_5_gram2_run0_eq : (box11107_5_gram1_left.bind (run row11107Orientation.signs 16 0x9873974193baa3b993a8a39891a7b397a397a19774a5a893a793759395837483)) = box11107_5_gram2_run0 := by decide +kernel

private theorem box11107_5_gram2_run : box11107_5_gram1_left.bind (run row11107Orientation.signs 16 0x9873974193baa3b993a8a39891a7b397a397a19774a5a893a793759395837483) = box11107_5_gram2_run0 :=
  box11107_5_gram2_run0_eq

def box11107_5_gram2 : Tree 12 := .close 16 0x9873974193baa3b993a8a39891a7b397a397a19774a5a893a793759395837483
private theorem box11107_5_gram2_checked : box11107_5_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_5_gram2_run (by decide +kernel)

private def box11107_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram1_right.bind (run row11107Orientation.signs 14 0xa041a031a397a1747493748343a174baa7b9a397a197a79384939783))).map Grid.toRows)
private def box11107_5_gram3_run0 : Option (Grid 12) := box11107_5_gram3_run0Rows.map Grid.ofRows
private theorem box11107_5_gram3_run0_eq : (box11107_5_gram1_right.bind (run row11107Orientation.signs 14 0xa041a031a397a1747493748343a174baa7b9a397a197a79384939783)) = box11107_5_gram3_run0 := by decide +kernel

private theorem box11107_5_gram3_run : box11107_5_gram1_right.bind (run row11107Orientation.signs 14 0xa041a031a397a1747493748343a174baa7b9a397a197a79384939783) = box11107_5_gram3_run0 :=
  box11107_5_gram3_run0_eq

def box11107_5_gram3 : Tree 12 := .close 14 0xa041a031a397a1747493748343a174baa7b9a397a197a79384939783
private theorem box11107_5_gram3_checked : box11107_5_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11107_5_gram3_run (by decide +kernel)

def box11107_5_gram1 : Tree 12 := .split 35 0x54bab45343a1a34154ba75a8b45354ba84a3a893b45343a1a34154bab45343a1a34154bab45354bab45343a1a34154bab45343a1a34154bab5a3b49343a1a341b397a3974391 3 9 (69984104083915) box11107_5_gram2 box11107_5_gram3
private theorem box11107_5_gram1_checked : box11107_5_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_5_gram1_run box11107_5_gram1_left_eq box11107_5_gram1_right_eq box11107_5_gram2_checked box11107_5_gram3_checked

private theorem box11107_5_gram4_run : box11107_5_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_5_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_5_gram0_right

private def box11107_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram0_right 0 0 3 9 (160910657686000) false).map Grid.toRows)
private def box11107_5_gram4_left : Option (Grid 12) := box11107_5_gram4_leftRows.map Grid.ofRows
private theorem box11107_5_gram4_left_eq : splitChild? row11107Orientation.signs box11107_5_gram0_right 0 0 3 9 (160910657686000) false = box11107_5_gram4_left := by decide +kernel

private def box11107_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram0_right 0 0 3 9 (160910657686000) true).map Grid.toRows)
private def box11107_5_gram4_right : Option (Grid 12) := box11107_5_gram4_rightRows.map Grid.ofRows
private theorem box11107_5_gram4_right_eq : splitChild? row11107Orientation.signs box11107_5_gram0_right 0 0 3 9 (160910657686000) true = box11107_5_gram4_right := by decide +kernel

private def box11107_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram4_left.bind (run row11107Orientation.signs 32 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1a31054ba63b9a197a097b387b196b5a3b49343a174919031a310b8a791a7a397a197a0977483b87343a14391a34174baa7b991a7b397a3978493978343919031))).map Grid.toRows)
private def box11107_5_gram5_run0 : Option (Grid 12) := box11107_5_gram5_run0Rows.map Grid.ofRows
private theorem box11107_5_gram5_run0_eq : (box11107_5_gram4_left.bind (run row11107Orientation.signs 32 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1a31054ba63b9a197a097b387b196b5a3b49343a174919031a310b8a791a7a397a197a0977483b87343a14391a34174baa7b991a7b397a3978493978343919031)) = box11107_5_gram5_run0 := by decide +kernel

private def box11107_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram5_run0.bind (run row11107Orientation.signs 28 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1))).map Grid.toRows)
private def box11107_5_gram5_run32 : Option (Grid 12) := box11107_5_gram5_run32Rows.map Grid.ofRows
private theorem box11107_5_gram5_run32_eq : (box11107_5_gram5_run0.bind (run row11107Orientation.signs 28 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1)) = box11107_5_gram5_run32 := by decide +kernel

private theorem box11107_5_gram5_run : box11107_5_gram4_left.bind (run row11107Orientation.signs 60 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1a31054ba63b9a197a097b387b196b5a3b49343a174919031a310b8a791a7a397a197a0977483b87343a14391a34174baa7b991a7b397a3978493978343919031) = box11107_5_gram5_run32 :=
  run_from_eq row11107Orientation.signs 32 28 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1a31054ba63b9a197a097b387b196b5a3b49343a174919031a310b8a791a7a397a197a0977483b87343a14391a34174baa7b991a7b397a3978493978343919031 box11107_5_gram5_run0_eq (box11107_5_gram5_run32_eq)

def box11107_5_gram5 : Tree 12 := .close 60 0x71b661b476a476946194b16491b397a3b4a374a3a793a973b45374a143a1a341b197b38743b6b1a46394619491b3b193b873b173b45343a1a31054ba63b9a197a097b387b196b5a3b49343a174919031a310b8a791a7a397a197a0977483b87343a14391a34174baa7b991a7b397a3978493978343919031
private theorem box11107_5_gram5_checked : box11107_5_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_5_gram5_run (by decide +kernel)

private def box11107_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873a3b7b387b873b387b873))).map Grid.toRows)
private def box11107_5_gram6_run0 : Option (Grid 12) := box11107_5_gram6_run0Rows.map Grid.ofRows
private theorem box11107_5_gram6_run0_eq : (box11107_5_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873a3b7b387b873b387b873)) = box11107_5_gram6_run0 := by decide +kernel

private theorem box11107_5_gram6_run : box11107_5_gram4_right.bind (run row11107Orientation.signs 7 0xb387b873a3b7b387b873b387b873) = box11107_5_gram6_run0 :=
  box11107_5_gram6_run0_eq

private def box11107_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram6_run0 0 0 1 9 (171573032642534) false).map Grid.toRows)
private def box11107_5_gram6_left : Option (Grid 12) := box11107_5_gram6_leftRows.map Grid.ofRows
private theorem box11107_5_gram6_left_eq : splitChild? row11107Orientation.signs box11107_5_gram6_run0 0 0 1 9 (171573032642534) false = box11107_5_gram6_left := by decide +kernel

private def box11107_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram6_run0 0 0 1 9 (171573032642534) true).map Grid.toRows)
private def box11107_5_gram6_right : Option (Grid 12) := box11107_5_gram6_rightRows.map Grid.ofRows
private theorem box11107_5_gram6_right_eq : splitChild? row11107Orientation.signs box11107_5_gram6_run0 0 0 1 9 (171573032642534) true = box11107_5_gram6_right := by decide +kernel

private def box11107_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_5_gram7_run0 : Option (Grid 12) := box11107_5_gram7_run0Rows.map Grid.ofRows
private theorem box11107_5_gram7_run0_eq : (box11107_5_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_5_gram7_run0 := by decide +kernel

private theorem box11107_5_gram7_run : box11107_5_gram6_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_5_gram7_run0 :=
  box11107_5_gram7_run0_eq

def box11107_5_gram7 : Tree 12 := .close 2 0x938797a1
private theorem box11107_5_gram7_checked : box11107_5_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box11107_5_gram7_run (by decide +kernel)

private def box11107_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram6_right.bind (run row11107Orientation.signs 4 0xb196b87384534391))).map Grid.toRows)
private def box11107_5_gram8_run0 : Option (Grid 12) := box11107_5_gram8_run0Rows.map Grid.ofRows
private theorem box11107_5_gram8_run0_eq : (box11107_5_gram6_right.bind (run row11107Orientation.signs 4 0xb196b87384534391)) = box11107_5_gram8_run0 := by decide +kernel

private theorem box11107_5_gram8_run : box11107_5_gram6_right.bind (run row11107Orientation.signs 4 0xb196b87384534391) = box11107_5_gram8_run0 :=
  box11107_5_gram8_run0_eq

private def box11107_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram8_run0 0 0 3 9 (183642296086521) false).map Grid.toRows)
private def box11107_5_gram8_left : Option (Grid 12) := box11107_5_gram8_leftRows.map Grid.ofRows
private theorem box11107_5_gram8_left_eq : splitChild? row11107Orientation.signs box11107_5_gram8_run0 0 0 3 9 (183642296086521) false = box11107_5_gram8_left := by decide +kernel

private def box11107_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_5_gram8_run0 0 0 3 9 (183642296086521) true).map Grid.toRows)
private def box11107_5_gram8_right : Option (Grid 12) := box11107_5_gram8_rightRows.map Grid.ofRows
private theorem box11107_5_gram8_right_eq : splitChild? row11107Orientation.signs box11107_5_gram8_run0 0 0 3 9 (183642296086521) true = box11107_5_gram8_right := by decide +kernel

private def box11107_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram8_left.bind (run row11107Orientation.signs 10 0x91b3b193b983b871b1a9a197b387b89381939783))).map Grid.toRows)
private def box11107_5_gram9_run0 : Option (Grid 12) := box11107_5_gram9_run0Rows.map Grid.ofRows
private theorem box11107_5_gram9_run0_eq : (box11107_5_gram8_left.bind (run row11107Orientation.signs 10 0x91b3b193b983b871b1a9a197b387b89381939783)) = box11107_5_gram9_run0 := by decide +kernel

private theorem box11107_5_gram9_run : box11107_5_gram8_left.bind (run row11107Orientation.signs 10 0x91b3b193b983b871b1a9a197b387b89381939783) = box11107_5_gram9_run0 :=
  box11107_5_gram9_run0_eq

def box11107_5_gram9 : Tree 12 := .close 10 0x91b3b193b983b871b1a9a197b387b89381939783
private theorem box11107_5_gram9_checked : box11107_5_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box11107_5_gram9_run (by decide +kernel)

private def box11107_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_5_gram8_right.bind (run row11107Orientation.signs 13 0xb873b398b8a7b387a873b871a341a7b9b1a94398a19781939783))).map Grid.toRows)
private def box11107_5_gram10_run0 : Option (Grid 12) := box11107_5_gram10_run0Rows.map Grid.ofRows
private theorem box11107_5_gram10_run0_eq : (box11107_5_gram8_right.bind (run row11107Orientation.signs 13 0xb873b398b8a7b387a873b871a341a7b9b1a94398a19781939783)) = box11107_5_gram10_run0 := by decide +kernel

private theorem box11107_5_gram10_run : box11107_5_gram8_right.bind (run row11107Orientation.signs 13 0xb873b398b8a7b387a873b871a341a7b9b1a94398a19781939783) = box11107_5_gram10_run0 :=
  box11107_5_gram10_run0_eq

def box11107_5_gram10 : Tree 12 := .close 13 0xb873b398b8a7b387a873b871a341a7b9b1a94398a19781939783
private theorem box11107_5_gram10_checked : box11107_5_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11107_5_gram10_run (by decide +kernel)

def box11107_5_gram8 : Tree 12 := .split 4 0xb196b87384534391 3 9 (183642296086521) box11107_5_gram9 box11107_5_gram10
private theorem box11107_5_gram8_checked : box11107_5_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box11107_5_gram8_run box11107_5_gram8_left_eq box11107_5_gram8_right_eq box11107_5_gram9_checked box11107_5_gram10_checked

def box11107_5_gram6 : Tree 12 := .split 7 0xb387b873a3b7b387b873b387b873 1 9 (171573032642534) box11107_5_gram7 box11107_5_gram8
private theorem box11107_5_gram6_checked : box11107_5_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box11107_5_gram6_run box11107_5_gram6_left_eq box11107_5_gram6_right_eq box11107_5_gram7_checked box11107_5_gram8_checked

def box11107_5_gram4 : Tree 12 := .split 0 0x0 3 9 (160910657686000) box11107_5_gram5 box11107_5_gram6
private theorem box11107_5_gram4_checked : box11107_5_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_5_gram4_run box11107_5_gram4_left_eq box11107_5_gram4_right_eq box11107_5_gram5_checked box11107_5_gram6_checked

def box11107_5_gram0 : Tree 12 := .split 9 0xa3b7a197b387a04191a7a197b8a7a7b9a6b9 3 9 (115447380884958) box11107_5_gram1 box11107_5_gram4
private theorem box11107_5_gram0_checked : box11107_5_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_5_start = true :=
  Tree.checkToFrom_split_eq box11107_5_gram0_run box11107_5_gram0_left_eq box11107_5_gram0_right_eq box11107_5_gram1_checked box11107_5_gram4_checked

def box11107_5 : CoherenceTree 12 := .box box11107_5_gram0

theorem box11107_5_checked : box11107_5.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11107_5_gram0)
    box11107_5_start_eq box11107_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
