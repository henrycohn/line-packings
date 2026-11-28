module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11107_9_start : Option (Grid 12) := box11107_9_startRows.map Grid.ofRows
private theorem box11107_9_start_eq : (some (angleStart row11107Pattern row11107Cuts (207482242207841, 207851678114774))) = box11107_9_start := by decide +kernel

private def box11107_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_start.bind (run row11107Orientation.signs 6 0xa3b7b8a791a7a197b387a7b9))).map Grid.toRows)
private def box11107_9_gram0_run0 : Option (Grid 12) := box11107_9_gram0_run0Rows.map Grid.ofRows
private theorem box11107_9_gram0_run0_eq : (box11107_9_start.bind (run row11107Orientation.signs 6 0xa3b7b8a791a7a197b387a7b9)) = box11107_9_gram0_run0 := by decide +kernel

private theorem box11107_9_gram0_run : box11107_9_start.bind (run row11107Orientation.signs 6 0xa3b7b8a791a7a197b387a7b9) = box11107_9_gram0_run0 :=
  box11107_9_gram0_run0_eq

private def box11107_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram0_run0 0 0 3 9 (118224929257558) false).map Grid.toRows)
private def box11107_9_gram0_left : Option (Grid 12) := box11107_9_gram0_leftRows.map Grid.ofRows
private theorem box11107_9_gram0_left_eq : splitChild? row11107Orientation.signs box11107_9_gram0_run0 0 0 3 9 (118224929257558) false = box11107_9_gram0_left := by decide +kernel

private def box11107_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram0_run0 0 0 3 9 (118224929257558) true).map Grid.toRows)
private def box11107_9_gram0_right : Option (Grid 12) := box11107_9_gram0_rightRows.map Grid.ofRows
private theorem box11107_9_gram0_right_eq : splitChild? row11107Orientation.signs box11107_9_gram0_run0 0 0 3 9 (118224929257558) true = box11107_9_gram0_right := by decide +kernel

private def box11107_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram0_left.bind (run row11107Orientation.signs 2 0xa398a397))).map Grid.toRows)
private def box11107_9_gram1_run0 : Option (Grid 12) := box11107_9_gram1_run0Rows.map Grid.ofRows
private theorem box11107_9_gram1_run0_eq : (box11107_9_gram0_left.bind (run row11107Orientation.signs 2 0xa398a397)) = box11107_9_gram1_run0 := by decide +kernel

private theorem box11107_9_gram1_run : box11107_9_gram0_left.bind (run row11107Orientation.signs 2 0xa398a397) = box11107_9_gram1_run0 :=
  box11107_9_gram1_run0_eq

private def box11107_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram1_run0 0 0 3 9 (73411554828950) false).map Grid.toRows)
private def box11107_9_gram1_left : Option (Grid 12) := box11107_9_gram1_leftRows.map Grid.ofRows
private theorem box11107_9_gram1_left_eq : splitChild? row11107Orientation.signs box11107_9_gram1_run0 0 0 3 9 (73411554828950) false = box11107_9_gram1_left := by decide +kernel

private def box11107_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram1_run0 0 0 3 9 (73411554828950) true).map Grid.toRows)
private def box11107_9_gram1_right : Option (Grid 12) := box11107_9_gram1_rightRows.map Grid.ofRows
private theorem box11107_9_gram1_right_eq : splitChild? row11107Orientation.signs box11107_9_gram1_run0 0 0 3 9 (73411554828950) true = box11107_9_gram1_right := by decide +kernel

private def box11107_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893))).map Grid.toRows)
private def box11107_9_gram2_run0 : Option (Grid 12) := box11107_9_gram2_run0Rows.map Grid.ofRows
private theorem box11107_9_gram2_run0_eq : (box11107_9_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893)) = box11107_9_gram2_run0 := by decide +kernel

private theorem box11107_9_gram2_run : box11107_9_gram1_left.bind (run row11107Orientation.signs 6 0xb873b8a9b3a9a398b397a893) = box11107_9_gram2_run0 :=
  box11107_9_gram2_run0_eq

def box11107_9_gram2 : Tree 12 := .close 6 0xb873b8a9b3a9a398b397a893
private theorem box11107_9_gram2_checked : box11107_9_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11107_9_gram2_run (by decide +kernel)

private def box11107_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram1_right.bind (run row11107Orientation.signs 32 0x91b7b19791b6b1966194917491b374939783748393b14391b93171b9b19791b674a5b1a491b37593b4938493439195ba54ba75a891b7b197b1a4b5a3a893b493b183b873b17343a14391a7b991a7b397a397a19781939783))).map Grid.toRows)
private def box11107_9_gram3_run0 : Option (Grid 12) := box11107_9_gram3_run0Rows.map Grid.ofRows
private theorem box11107_9_gram3_run0_eq : (box11107_9_gram1_right.bind (run row11107Orientation.signs 32 0x91b7b19791b6b1966194917491b374939783748393b14391b93171b9b19791b674a5b1a491b37593b4938493439195ba54ba75a891b7b197b1a4b5a3a893b493b183b873b17343a14391a7b991a7b397a397a19781939783)) = box11107_9_gram3_run0 := by decide +kernel

private def box11107_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram3_run0.bind (run row11107Orientation.signs 12 0x91b7b19791b6b1966194917491b374939783748393b14391))).map Grid.toRows)
private def box11107_9_gram3_run32 : Option (Grid 12) := box11107_9_gram3_run32Rows.map Grid.ofRows
private theorem box11107_9_gram3_run32_eq : (box11107_9_gram3_run0.bind (run row11107Orientation.signs 12 0x91b7b19791b6b1966194917491b374939783748393b14391)) = box11107_9_gram3_run32 := by decide +kernel

private theorem box11107_9_gram3_run : box11107_9_gram1_right.bind (run row11107Orientation.signs 44 0x91b7b19791b6b1966194917491b374939783748393b14391b93171b9b19791b674a5b1a491b37593b4938493439195ba54ba75a891b7b197b1a4b5a3a893b493b183b873b17343a14391a7b991a7b397a397a19781939783) = box11107_9_gram3_run32 :=
  run_from_eq row11107Orientation.signs 32 12 0x91b7b19791b6b1966194917491b374939783748393b14391b93171b9b19791b674a5b1a491b37593b4938493439195ba54ba75a891b7b197b1a4b5a3a893b493b183b873b17343a14391a7b991a7b397a397a19781939783 box11107_9_gram3_run0_eq (box11107_9_gram3_run32_eq)

def box11107_9_gram3 : Tree 12 := .close 44 0x91b7b19791b6b1966194917491b374939783748393b14391b93171b9b19791b674a5b1a491b37593b4938493439195ba54ba75a891b7b197b1a4b5a3a893b493b183b873b17343a14391a7b991a7b397a397a19781939783
private theorem box11107_9_gram3_checked : box11107_9_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11107_9_gram3_run (by decide +kernel)

def box11107_9_gram1 : Tree 12 := .split 2 0xa398a397 3 9 (73411554828950) box11107_9_gram2 box11107_9_gram3
private theorem box11107_9_gram1_checked : box11107_9_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11107_9_gram1_run box11107_9_gram1_left_eq box11107_9_gram1_right_eq box11107_9_gram2_checked box11107_9_gram3_checked

private def box11107_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram0_right.bind (run row11107Orientation.signs 1 0xb387))).map Grid.toRows)
private def box11107_9_gram4_run0 : Option (Grid 12) := box11107_9_gram4_run0Rows.map Grid.ofRows
private theorem box11107_9_gram4_run0_eq : (box11107_9_gram0_right.bind (run row11107Orientation.signs 1 0xb387)) = box11107_9_gram4_run0 := by decide +kernel

private theorem box11107_9_gram4_run : box11107_9_gram0_right.bind (run row11107Orientation.signs 1 0xb387) = box11107_9_gram4_run0 :=
  box11107_9_gram4_run0_eq

private def box11107_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram4_run0 0 0 3 9 (163038303686166) false).map Grid.toRows)
private def box11107_9_gram4_left : Option (Grid 12) := box11107_9_gram4_leftRows.map Grid.ofRows
private theorem box11107_9_gram4_left_eq : splitChild? row11107Orientation.signs box11107_9_gram4_run0 0 0 3 9 (163038303686166) false = box11107_9_gram4_left := by decide +kernel

private def box11107_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram4_run0 0 0 3 9 (163038303686166) true).map Grid.toRows)
private def box11107_9_gram4_right : Option (Grid 12) := box11107_9_gram4_rightRows.map Grid.ofRows
private theorem box11107_9_gram4_right_eq : splitChild? row11107Orientation.signs box11107_9_gram4_run0 0 0 3 9 (163038303686166) true = box11107_9_gram4_right := by decide +kernel

private def box11107_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram4_left.bind (run row11107Orientation.signs 5 0x91a7b173a7b9b3979783))).map Grid.toRows)
private def box11107_9_gram5_run0 : Option (Grid 12) := box11107_9_gram5_run0Rows.map Grid.ofRows
private theorem box11107_9_gram5_run0_eq : (box11107_9_gram4_left.bind (run row11107Orientation.signs 5 0x91a7b173a7b9b3979783)) = box11107_9_gram5_run0 := by decide +kernel

private theorem box11107_9_gram5_run : box11107_9_gram4_left.bind (run row11107Orientation.signs 5 0x91a7b173a7b9b3979783) = box11107_9_gram5_run0 :=
  box11107_9_gram5_run0_eq

private def box11107_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram5_run0 0 0 1 9 (170010461920949) false).map Grid.toRows)
private def box11107_9_gram5_left : Option (Grid 12) := box11107_9_gram5_leftRows.map Grid.ofRows
private theorem box11107_9_gram5_left_eq : splitChild? row11107Orientation.signs box11107_9_gram5_run0 0 0 1 9 (170010461920949) false = box11107_9_gram5_left := by decide +kernel

private def box11107_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram5_run0 0 0 1 9 (170010461920949) true).map Grid.toRows)
private def box11107_9_gram5_right : Option (Grid 12) := box11107_9_gram5_rightRows.map Grid.ofRows
private theorem box11107_9_gram5_right_eq : splitChild? row11107Orientation.signs box11107_9_gram5_run0 0 0 1 9 (170010461920949) true = box11107_9_gram5_right := by decide +kernel

private def box11107_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram5_left.bind (run row11107Orientation.signs 7 0x91b7b9a7b197b196619497a1a791))).map Grid.toRows)
private def box11107_9_gram6_run0 : Option (Grid 12) := box11107_9_gram6_run0Rows.map Grid.ofRows
private theorem box11107_9_gram6_run0_eq : (box11107_9_gram5_left.bind (run row11107Orientation.signs 7 0x91b7b9a7b197b196619497a1a791)) = box11107_9_gram6_run0 := by decide +kernel

private theorem box11107_9_gram6_run : box11107_9_gram5_left.bind (run row11107Orientation.signs 7 0x91b7b9a7b197b196619497a1a791) = box11107_9_gram6_run0 :=
  box11107_9_gram6_run0_eq

def box11107_9_gram6 : Tree 12 := .close 7 0x91b7b9a7b197b196619497a1a791
private theorem box11107_9_gram6_checked : box11107_9_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11107_9_gram6_run (by decide +kernel)

private def box11107_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram5_right.bind (run row11107Orientation.signs 1 0xb196))).map Grid.toRows)
private def box11107_9_gram7_run0 : Option (Grid 12) := box11107_9_gram7_run0Rows.map Grid.ofRows
private theorem box11107_9_gram7_run0_eq : (box11107_9_gram5_right.bind (run row11107Orientation.signs 1 0xb196)) = box11107_9_gram7_run0 := by decide +kernel

private theorem box11107_9_gram7_run : box11107_9_gram5_right.bind (run row11107Orientation.signs 1 0xb196) = box11107_9_gram7_run0 :=
  box11107_9_gram7_run0_eq

private def box11107_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram7_run0 0 0 3 9 (140631616471862) false).map Grid.toRows)
private def box11107_9_gram7_left : Option (Grid 12) := box11107_9_gram7_leftRows.map Grid.ofRows
private theorem box11107_9_gram7_left_eq : splitChild? row11107Orientation.signs box11107_9_gram7_run0 0 0 3 9 (140631616471862) false = box11107_9_gram7_left := by decide +kernel

private def box11107_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram7_run0 0 0 3 9 (140631616471862) true).map Grid.toRows)
private def box11107_9_gram7_right : Option (Grid 12) := box11107_9_gram7_rightRows.map Grid.ofRows
private theorem box11107_9_gram7_right_eq : splitChild? row11107Orientation.signs box11107_9_gram7_run0 0 0 3 9 (140631616471862) true = box11107_9_gram7_right := by decide +kernel

private def box11107_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram7_left.bind (run row11107Orientation.signs 7 0xb19791b6b19691b3b1939783b931))).map Grid.toRows)
private def box11107_9_gram8_run0 : Option (Grid 12) := box11107_9_gram8_run0Rows.map Grid.ofRows
private theorem box11107_9_gram8_run0_eq : (box11107_9_gram7_left.bind (run row11107Orientation.signs 7 0xb19791b6b19691b3b1939783b931)) = box11107_9_gram8_run0 := by decide +kernel

private theorem box11107_9_gram8_run : box11107_9_gram7_left.bind (run row11107Orientation.signs 7 0xb19791b6b19691b3b1939783b931) = box11107_9_gram8_run0 :=
  box11107_9_gram8_run0_eq

def box11107_9_gram8 : Tree 12 := .close 7 0xb19791b6b19691b3b1939783b931
private theorem box11107_9_gram8_checked : box11107_9_gram8.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11107_9_gram8_run (by decide +kernel)

private def box11107_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram7_right.bind (run row11107Orientation.signs 5 0x973171b991b3b1939783))).map Grid.toRows)
private def box11107_9_gram9_run0 : Option (Grid 12) := box11107_9_gram9_run0Rows.map Grid.ofRows
private theorem box11107_9_gram9_run0_eq : (box11107_9_gram7_right.bind (run row11107Orientation.signs 5 0x973171b991b3b1939783)) = box11107_9_gram9_run0 := by decide +kernel

private theorem box11107_9_gram9_run : box11107_9_gram7_right.bind (run row11107Orientation.signs 5 0x973171b991b3b1939783) = box11107_9_gram9_run0 :=
  box11107_9_gram9_run0_eq

def box11107_9_gram9 : Tree 12 := .close 5 0x973171b991b3b1939783
private theorem box11107_9_gram9_checked : box11107_9_gram9.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11107_9_gram9_run (by decide +kernel)

def box11107_9_gram7 : Tree 12 := .split 1 0xb196 3 9 (140631616471862) box11107_9_gram8 box11107_9_gram9
private theorem box11107_9_gram7_checked : box11107_9_gram7.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11107_9_gram7_run box11107_9_gram7_left_eq box11107_9_gram7_right_eq box11107_9_gram8_checked box11107_9_gram9_checked

def box11107_9_gram5 : Tree 12 := .split 5 0x91a7b173a7b9b3979783 1 9 (170010461920949) box11107_9_gram6 box11107_9_gram7
private theorem box11107_9_gram5_checked : box11107_9_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11107_9_gram5_run box11107_9_gram5_left_eq box11107_9_gram5_right_eq box11107_9_gram6_checked box11107_9_gram7_checked

private theorem box11107_9_gram10_run : box11107_9_gram4_right.bind (run row11107Orientation.signs 0 0x0) = box11107_9_gram4_right :=
  run_from_zero row11107Orientation.signs 0 box11107_9_gram4_right

private def box11107_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram4_right 0 0 1 9 (164495317628432) false).map Grid.toRows)
private def box11107_9_gram10_left : Option (Grid 12) := box11107_9_gram10_leftRows.map Grid.ofRows
private theorem box11107_9_gram10_left_eq : splitChild? row11107Orientation.signs box11107_9_gram4_right 0 0 1 9 (164495317628432) false = box11107_9_gram10_left := by decide +kernel

private def box11107_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram4_right 0 0 1 9 (164495317628432) true).map Grid.toRows)
private def box11107_9_gram10_right : Option (Grid 12) := box11107_9_gram10_rightRows.map Grid.ofRows
private theorem box11107_9_gram10_right_eq : splitChild? row11107Orientation.signs box11107_9_gram4_right 0 0 1 9 (164495317628432) true = box11107_9_gram10_right := by decide +kernel

private def box11107_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram10_left.bind (run row11107Orientation.signs 3 0x938797a1a971))).map Grid.toRows)
private def box11107_9_gram11_run0 : Option (Grid 12) := box11107_9_gram11_run0Rows.map Grid.ofRows
private theorem box11107_9_gram11_run0_eq : (box11107_9_gram10_left.bind (run row11107Orientation.signs 3 0x938797a1a971)) = box11107_9_gram11_run0 := by decide +kernel

private theorem box11107_9_gram11_run : box11107_9_gram10_left.bind (run row11107Orientation.signs 3 0x938797a1a971) = box11107_9_gram11_run0 :=
  box11107_9_gram11_run0_eq

def box11107_9_gram11 : Tree 12 := .close 3 0x938797a1a971
private theorem box11107_9_gram11_checked : box11107_9_gram11.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11107_9_gram11_run (by decide +kernel)

private def box11107_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram10_right.bind (run row11107Orientation.signs 4 0xb387b196b8734391))).map Grid.toRows)
private def box11107_9_gram12_run0 : Option (Grid 12) := box11107_9_gram12_run0Rows.map Grid.ofRows
private theorem box11107_9_gram12_run0_eq : (box11107_9_gram10_right.bind (run row11107Orientation.signs 4 0xb387b196b8734391)) = box11107_9_gram12_run0 := by decide +kernel

private theorem box11107_9_gram12_run : box11107_9_gram10_right.bind (run row11107Orientation.signs 4 0xb387b196b8734391) = box11107_9_gram12_run0 :=
  box11107_9_gram12_run0_eq

private def box11107_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram12_run0 0 0 3 9 (185444990900470) false).map Grid.toRows)
private def box11107_9_gram12_left : Option (Grid 12) := box11107_9_gram12_leftRows.map Grid.ofRows
private theorem box11107_9_gram12_left_eq : splitChild? row11107Orientation.signs box11107_9_gram12_run0 0 0 3 9 (185444990900470) false = box11107_9_gram12_left := by decide +kernel

private def box11107_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_9_gram12_run0 0 0 3 9 (185444990900470) true).map Grid.toRows)
private def box11107_9_gram12_right : Option (Grid 12) := box11107_9_gram12_rightRows.map Grid.ofRows
private theorem box11107_9_gram12_right_eq : splitChild? row11107Orientation.signs box11107_9_gram12_run0 0 0 3 9 (185444990900470) true = box11107_9_gram12_right := by decide +kernel

private def box11107_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram12_left.bind (run row11107Orientation.signs 17 0x71b9719881b7b197b19691b381b3b893b193b873b173b387b893b873b39781939783))).map Grid.toRows)
private def box11107_9_gram13_run0 : Option (Grid 12) := box11107_9_gram13_run0Rows.map Grid.ofRows
private theorem box11107_9_gram13_run0_eq : (box11107_9_gram12_left.bind (run row11107Orientation.signs 17 0x71b9719881b7b197b19691b381b3b893b193b873b173b387b893b873b39781939783)) = box11107_9_gram13_run0 := by decide +kernel

private theorem box11107_9_gram13_run : box11107_9_gram12_left.bind (run row11107Orientation.signs 17 0x71b9719881b7b197b19691b381b3b893b193b873b173b387b893b873b39781939783) = box11107_9_gram13_run0 :=
  box11107_9_gram13_run0_eq

def box11107_9_gram13 : Tree 12 := .close 17 0x71b9719881b7b197b19691b381b3b893b193b873b173b387b893b873b39781939783
private theorem box11107_9_gram13_checked : box11107_9_gram13.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box11107_9_gram13_run (by decide +kernel)

private def box11107_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram12_right.bind (run row11107Orientation.signs 32 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a34143104398b8a7b387b873a8734081a341849043104398b8a7a8734081a34184904398b387403184904398b8a7a397a38784934031a7b94398a897819397839031))).map Grid.toRows)
private def box11107_9_gram14_run0 : Option (Grid 12) := box11107_9_gram14_run0Rows.map Grid.ofRows
private theorem box11107_9_gram14_run0_eq : (box11107_9_gram12_right.bind (run row11107Orientation.signs 32 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a34143104398b8a7b387b873a8734081a341849043104398b8a7a8734081a34184904398b387403184904398b8a7a397a38784934031a7b94398a897819397839031)) = box11107_9_gram14_run0 := by decide +kernel

private def box11107_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_9_gram14_run0.bind (run row11107Orientation.signs 14 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a341))).map Grid.toRows)
private def box11107_9_gram14_run32 : Option (Grid 12) := box11107_9_gram14_run32Rows.map Grid.ofRows
private theorem box11107_9_gram14_run32_eq : (box11107_9_gram14_run0.bind (run row11107Orientation.signs 14 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a341)) = box11107_9_gram14_run32 := by decide +kernel

private theorem box11107_9_gram14_run : box11107_9_gram12_right.bind (run row11107Orientation.signs 46 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a34143104398b8a7b387b873a8734081a341849043104398b8a7a8734081a34184904398b387403184904398b8a7a397a38784934031a7b94398a897819397839031) = box11107_9_gram14_run32 :=
  run_from_eq row11107Orientation.signs 32 14 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a34143104398b8a7b387b873a8734081a341849043104398b8a7a8734081a34184904398b387403184904398b8a7a397a38784934031a7b94398a897819397839031 box11107_9_gram14_run0_eq (box11107_9_gram14_run32_eq)

def box11107_9_gram14 : Tree 12 := .close 46 0xa97397b1b971a34143ba71b9a3b7b197b387b187b483b873b173a34143104398b8a7b387b873a8734081a341849043104398b8a7a8734081a34184904398b387403184904398b8a7a397a38784934031a7b94398a897819397839031
private theorem box11107_9_gram14_checked : box11107_9_gram14.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box11107_9_gram14_run (by decide +kernel)

def box11107_9_gram12 : Tree 12 := .split 4 0xb387b196b8734391 3 9 (185444990900470) box11107_9_gram13 box11107_9_gram14
private theorem box11107_9_gram12_checked : box11107_9_gram12.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box11107_9_gram12_run box11107_9_gram12_left_eq box11107_9_gram12_right_eq box11107_9_gram13_checked box11107_9_gram14_checked

def box11107_9_gram10 : Tree 12 := .split 0 0x0 1 9 (164495317628432) box11107_9_gram11 box11107_9_gram12
private theorem box11107_9_gram10_checked : box11107_9_gram10.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11107_9_gram10_run box11107_9_gram10_left_eq box11107_9_gram10_right_eq box11107_9_gram11_checked box11107_9_gram12_checked

def box11107_9_gram4 : Tree 12 := .split 1 0xb387 3 9 (163038303686166) box11107_9_gram5 box11107_9_gram10
private theorem box11107_9_gram4_checked : box11107_9_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_9_gram4_run box11107_9_gram4_left_eq box11107_9_gram4_right_eq box11107_9_gram5_checked box11107_9_gram10_checked

def box11107_9_gram0 : Tree 12 := .split 6 0xa3b7b8a791a7a197b387a7b9 3 9 (118224929257558) box11107_9_gram1 box11107_9_gram4
private theorem box11107_9_gram0_checked : box11107_9_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_9_start = true :=
  Tree.checkToFrom_split_eq box11107_9_gram0_run box11107_9_gram0_left_eq box11107_9_gram0_right_eq box11107_9_gram1_checked box11107_9_gram4_checked

def box11107_9 : CoherenceTree 12 := .box box11107_9_gram0

theorem box11107_9_checked : box11107_9.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11107_9_gram0)
    box11107_9_start_eq box11107_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
