module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30233 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30233_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30233Pattern row30233Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30233_13_start : Option (Grid 12) := box30233_13_startRows.map Grid.ofRows
private theorem box30233_13_start_eq : (some (angleStart row30233Pattern row30233Cuts (208590549928640, 208959985835573))) = box30233_13_start := by decide +kernel

private def box30233_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031))).map Grid.toRows)
private def box30233_13_gram0_run0 : Option (Grid 12) := box30233_13_gram0_run0Rows.map Grid.ofRows
private theorem box30233_13_gram0_run0_eq : (box30233_13_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031)) = box30233_13_gram0_run0 := by decide +kernel

private theorem box30233_13_gram0_run : box30233_13_start.bind (run row30233Orientation.signs 5 0x3140a386974360724031) = box30233_13_gram0_run0 :=
  box30233_13_gram0_run0_eq

private def box30233_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram0_run0 0 0 0 6 (132560542895746) false).map Grid.toRows)
private def box30233_13_gram0_left : Option (Grid 12) := box30233_13_gram0_leftRows.map Grid.ofRows
private theorem box30233_13_gram0_left_eq : splitChild? row30233Orientation.signs box30233_13_gram0_run0 0 0 0 6 (132560542895746) false = box30233_13_gram0_left := by decide +kernel

private def box30233_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram0_run0 0 0 0 6 (132560542895746) true).map Grid.toRows)
private def box30233_13_gram0_right : Option (Grid 12) := box30233_13_gram0_rightRows.map Grid.ofRows
private theorem box30233_13_gram0_right_eq : splitChild? row30233Orientation.signs box30233_13_gram0_run0 0 0 0 6 (132560542895746) true = box30233_13_gram0_right := by decide +kernel

private def box30233_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260))).map Grid.toRows)
private def box30233_13_gram1_run0 : Option (Grid 12) := box30233_13_gram1_run0Rows.map Grid.ofRows
private theorem box30233_13_gram1_run0_eq : (box30233_13_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260)) = box30233_13_gram1_run0 := by decide +kernel

private theorem box30233_13_gram1_run : box30233_13_gram0_left.bind (run row30233Orientation.signs 4 0xa0638063a3623260) = box30233_13_gram1_run0 :=
  box30233_13_gram1_run0_eq

private def box30233_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram1_run0 0 0 1 3 (82138144704290) false).map Grid.toRows)
private def box30233_13_gram1_left : Option (Grid 12) := box30233_13_gram1_leftRows.map Grid.ofRows
private theorem box30233_13_gram1_left_eq : splitChild? row30233Orientation.signs box30233_13_gram1_run0 0 0 1 3 (82138144704290) false = box30233_13_gram1_left := by decide +kernel

private def box30233_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram1_run0 0 0 1 3 (82138144704290) true).map Grid.toRows)
private def box30233_13_gram1_right : Option (Grid 12) := box30233_13_gram1_rightRows.map Grid.ofRows
private theorem box30233_13_gram1_right_eq : splitChild? row30233Orientation.signs box30233_13_gram1_run0 0 0 1 3 (82138144704290) true = box30233_13_gram1_right := by decide +kernel

private def box30233_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram1_left.bind (run row30233Orientation.signs 1 0x9143))).map Grid.toRows)
private def box30233_13_gram2_run0 : Option (Grid 12) := box30233_13_gram2_run0Rows.map Grid.ofRows
private theorem box30233_13_gram2_run0_eq : (box30233_13_gram1_left.bind (run row30233Orientation.signs 1 0x9143)) = box30233_13_gram2_run0 := by decide +kernel

private theorem box30233_13_gram2_run : box30233_13_gram1_left.bind (run row30233Orientation.signs 1 0x9143) = box30233_13_gram2_run0 :=
  box30233_13_gram2_run0_eq

private def box30233_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram2_run0 0 0 0 6 (94360821425833) false).map Grid.toRows)
private def box30233_13_gram2_left : Option (Grid 12) := box30233_13_gram2_leftRows.map Grid.ofRows
private theorem box30233_13_gram2_left_eq : splitChild? row30233Orientation.signs box30233_13_gram2_run0 0 0 0 6 (94360821425833) false = box30233_13_gram2_left := by decide +kernel

private def box30233_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram2_run0 0 0 0 6 (94360821425833) true).map Grid.toRows)
private def box30233_13_gram2_right : Option (Grid 12) := box30233_13_gram2_rightRows.map Grid.ofRows
private theorem box30233_13_gram2_right_eq : splitChild? row30233Orientation.signs box30233_13_gram2_run0 0 0 0 6 (94360821425833) true = box30233_13_gram2_right := by decide +kernel

private def box30233_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram2_left.bind (run row30233Orientation.signs 3 0x907690633260))).map Grid.toRows)
private def box30233_13_gram3_run0 : Option (Grid 12) := box30233_13_gram3_run0Rows.map Grid.ofRows
private theorem box30233_13_gram3_run0_eq : (box30233_13_gram2_left.bind (run row30233Orientation.signs 3 0x907690633260)) = box30233_13_gram3_run0 := by decide +kernel

private theorem box30233_13_gram3_run : box30233_13_gram2_left.bind (run row30233Orientation.signs 3 0x907690633260) = box30233_13_gram3_run0 :=
  box30233_13_gram3_run0_eq

private def box30233_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram3_run0 0 0 1 3 (54910218403309) false).map Grid.toRows)
private def box30233_13_gram3_left : Option (Grid 12) := box30233_13_gram3_leftRows.map Grid.ofRows
private theorem box30233_13_gram3_left_eq : splitChild? row30233Orientation.signs box30233_13_gram3_run0 0 0 1 3 (54910218403309) false = box30233_13_gram3_left := by decide +kernel

private def box30233_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram3_run0 0 0 1 3 (54910218403309) true).map Grid.toRows)
private def box30233_13_gram3_right : Option (Grid 12) := box30233_13_gram3_rightRows.map Grid.ofRows
private theorem box30233_13_gram3_right_eq : splitChild? row30233Orientation.signs box30233_13_gram3_run0 0 0 1 3 (54910218403309) true = box30233_13_gram3_right := by decide +kernel

private def box30233_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram3_left.bind (run row30233Orientation.signs 14 0x326161b9b6a82163ba6161b9b6a8ba61b69161949143b63161302130))).map Grid.toRows)
private def box30233_13_gram4_run0 : Option (Grid 12) := box30233_13_gram4_run0Rows.map Grid.ofRows
private theorem box30233_13_gram4_run0_eq : (box30233_13_gram3_left.bind (run row30233Orientation.signs 14 0x326161b9b6a82163ba6161b9b6a8ba61b69161949143b63161302130)) = box30233_13_gram4_run0 := by decide +kernel

private theorem box30233_13_gram4_run : box30233_13_gram3_left.bind (run row30233Orientation.signs 14 0x326161b9b6a82163ba6161b9b6a8ba61b69161949143b63161302130) = box30233_13_gram4_run0 :=
  box30233_13_gram4_run0_eq

def box30233_13_gram4 : Tree 12 := .close 14 0x326161b9b6a82163ba6161b9b6a8ba61b69161949143b63161302130
private theorem box30233_13_gram4_checked : box30233_13_gram4.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram4_run (by decide +kernel)

private def box30233_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram3_right.bind (run row30233Orientation.signs 1 0x9310))).map Grid.toRows)
private def box30233_13_gram5_run0 : Option (Grid 12) := box30233_13_gram5_run0Rows.map Grid.ofRows
private theorem box30233_13_gram5_run0_eq : (box30233_13_gram3_right.bind (run row30233Orientation.signs 1 0x9310)) = box30233_13_gram5_run0 := by decide +kernel

private theorem box30233_13_gram5_run : box30233_13_gram3_right.bind (run row30233Orientation.signs 1 0x9310) = box30233_13_gram5_run0 :=
  box30233_13_gram5_run0_eq

def box30233_13_gram5 : Tree 12 := .close 1 0x9310
private theorem box30233_13_gram5_checked : box30233_13_gram5.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram5_run (by decide +kernel)

def box30233_13_gram3 : Tree 12 := .split 3 0x907690633260 1 3 (54910218403309) box30233_13_gram4 box30233_13_gram5
private theorem box30233_13_gram3_checked : box30233_13_gram3.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram3_run box30233_13_gram3_left_eq box30233_13_gram3_right_eq box30233_13_gram4_checked box30233_13_gram5_checked

private def box30233_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram2_right.bind (run row30233Orientation.signs 7 0xb08380a6a086a07280a67063a062))).map Grid.toRows)
private def box30233_13_gram6_run0 : Option (Grid 12) := box30233_13_gram6_run0Rows.map Grid.ofRows
private theorem box30233_13_gram6_run0_eq : (box30233_13_gram2_right.bind (run row30233Orientation.signs 7 0xb08380a6a086a07280a67063a062)) = box30233_13_gram6_run0 := by decide +kernel

private theorem box30233_13_gram6_run : box30233_13_gram2_right.bind (run row30233Orientation.signs 7 0xb08380a6a086a07280a67063a062) = box30233_13_gram6_run0 :=
  box30233_13_gram6_run0_eq

private def box30233_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram6_run0 0 0 1 3 (54910218403309) false).map Grid.toRows)
private def box30233_13_gram6_left : Option (Grid 12) := box30233_13_gram6_leftRows.map Grid.ofRows
private theorem box30233_13_gram6_left_eq : splitChild? row30233Orientation.signs box30233_13_gram6_run0 0 0 1 3 (54910218403309) false = box30233_13_gram6_left := by decide +kernel

private def box30233_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram6_run0 0 0 1 3 (54910218403309) true).map Grid.toRows)
private def box30233_13_gram6_right : Option (Grid 12) := box30233_13_gram6_rightRows.map Grid.ofRows
private theorem box30233_13_gram6_right_eq : splitChild? row30233Orientation.signs box30233_13_gram6_run0 0 0 1 3 (54910218403309) true = box30233_13_gram6_right := by decide +kernel

private def box30233_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram6_left.bind (run row30233Orientation.signs 4 0x61949143b0414031))).map Grid.toRows)
private def box30233_13_gram7_run0 : Option (Grid 12) := box30233_13_gram7_run0Rows.map Grid.ofRows
private theorem box30233_13_gram7_run0_eq : (box30233_13_gram6_left.bind (run row30233Orientation.signs 4 0x61949143b0414031)) = box30233_13_gram7_run0 := by decide +kernel

private theorem box30233_13_gram7_run : box30233_13_gram6_left.bind (run row30233Orientation.signs 4 0x61949143b0414031) = box30233_13_gram7_run0 :=
  box30233_13_gram7_run0_eq

private def box30233_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram7_run0 0 0 0 6 (113460682160789) false).map Grid.toRows)
private def box30233_13_gram7_left : Option (Grid 12) := box30233_13_gram7_leftRows.map Grid.ofRows
private theorem box30233_13_gram7_left_eq : splitChild? row30233Orientation.signs box30233_13_gram7_run0 0 0 0 6 (113460682160789) false = box30233_13_gram7_left := by decide +kernel

private def box30233_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram7_run0 0 0 0 6 (113460682160789) true).map Grid.toRows)
private def box30233_13_gram7_right : Option (Grid 12) := box30233_13_gram7_rightRows.map Grid.ofRows
private theorem box30233_13_gram7_right_eq : splitChild? row30233Orientation.signs box30233_13_gram7_run0 0 0 0 6 (113460682160789) true = box30233_13_gram7_right := by decide +kernel

private def box30233_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram7_left.bind (run row30233Orientation.signs 22 0x61b9b6a8b183867387a2b391ba6181b061b9b6a882a6b183ba6087608230813080a6a086b691b63132606130))).map Grid.toRows)
private def box30233_13_gram8_run0 : Option (Grid 12) := box30233_13_gram8_run0Rows.map Grid.ofRows
private theorem box30233_13_gram8_run0_eq : (box30233_13_gram7_left.bind (run row30233Orientation.signs 22 0x61b9b6a8b183867387a2b391ba6181b061b9b6a882a6b183ba6087608230813080a6a086b691b63132606130)) = box30233_13_gram8_run0 := by decide +kernel

private theorem box30233_13_gram8_run : box30233_13_gram7_left.bind (run row30233Orientation.signs 22 0x61b9b6a8b183867387a2b391ba6181b061b9b6a882a6b183ba6087608230813080a6a086b691b63132606130) = box30233_13_gram8_run0 :=
  box30233_13_gram8_run0_eq

def box30233_13_gram8 : Tree 12 := .close 22 0x61b9b6a8b183867387a2b391ba6181b061b9b6a882a6b183ba6087608230813080a6a086b691b63132606130
private theorem box30233_13_gram8_checked : box30233_13_gram8.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram8_run (by decide +kernel)

private def box30233_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram7_right.bind (run row30233Orientation.signs 7 0xb183b39181b0b183813080a6a062))).map Grid.toRows)
private def box30233_13_gram9_run0 : Option (Grid 12) := box30233_13_gram9_run0Rows.map Grid.ofRows
private theorem box30233_13_gram9_run0_eq : (box30233_13_gram7_right.bind (run row30233Orientation.signs 7 0xb183b39181b0b183813080a6a062)) = box30233_13_gram9_run0 := by decide +kernel

private theorem box30233_13_gram9_run : box30233_13_gram7_right.bind (run row30233Orientation.signs 7 0xb183b39181b0b183813080a6a062) = box30233_13_gram9_run0 :=
  box30233_13_gram9_run0_eq

def box30233_13_gram9 : Tree 12 := .close 7 0xb183b39181b0b183813080a6a062
private theorem box30233_13_gram9_checked : box30233_13_gram9.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram9_run (by decide +kernel)

def box30233_13_gram7 : Tree 12 := .split 4 0x61949143b0414031 0 6 (113460682160789) box30233_13_gram8 box30233_13_gram9
private theorem box30233_13_gram7_checked : box30233_13_gram7.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram7_run box30233_13_gram7_left_eq box30233_13_gram7_right_eq box30233_13_gram8_checked box30233_13_gram9_checked

private def box30233_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_13_gram10_run0 : Option (Grid 12) := box30233_13_gram10_run0Rows.map Grid.ofRows
private theorem box30233_13_gram10_run0_eq : (box30233_13_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_13_gram10_run0 := by decide +kernel

private theorem box30233_13_gram10_run : box30233_13_gram6_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_13_gram10_run0 :=
  box30233_13_gram10_run0_eq

def box30233_13_gram10 : Tree 12 := .close 2 0xb1838130
private theorem box30233_13_gram10_checked : box30233_13_gram10.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram10_run (by decide +kernel)

def box30233_13_gram6 : Tree 12 := .split 7 0xb08380a6a086a07280a67063a062 1 3 (54910218403309) box30233_13_gram7 box30233_13_gram10
private theorem box30233_13_gram6_checked : box30233_13_gram6.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30233_13_gram6_run box30233_13_gram6_left_eq box30233_13_gram6_right_eq box30233_13_gram7_checked box30233_13_gram10_checked

def box30233_13_gram2 : Tree 12 := .split 1 0x9143 0 6 (94360821425833) box30233_13_gram3 box30233_13_gram6
private theorem box30233_13_gram2_checked : box30233_13_gram2.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram2_run box30233_13_gram2_left_eq box30233_13_gram2_right_eq box30233_13_gram3_checked box30233_13_gram6_checked

private def box30233_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram1_right.bind (run row30233Orientation.signs 21 0x6320321021a721a6a186716361a2a162612021a6a18671a5615375205310a15250218130613021303210))).map Grid.toRows)
private def box30233_13_gram11_run0 : Option (Grid 12) := box30233_13_gram11_run0Rows.map Grid.ofRows
private theorem box30233_13_gram11_run0_eq : (box30233_13_gram1_right.bind (run row30233Orientation.signs 21 0x6320321021a721a6a186716361a2a162612021a6a18671a5615375205310a15250218130613021303210)) = box30233_13_gram11_run0 := by decide +kernel

private theorem box30233_13_gram11_run : box30233_13_gram1_right.bind (run row30233Orientation.signs 21 0x6320321021a721a6a186716361a2a162612021a6a18671a5615375205310a15250218130613021303210) = box30233_13_gram11_run0 :=
  box30233_13_gram11_run0_eq

def box30233_13_gram11 : Tree 12 := .close 21 0x6320321021a721a6a186716361a2a162612021a6a18671a5615375205310a15250218130613021303210
private theorem box30233_13_gram11_checked : box30233_13_gram11.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram11_run (by decide +kernel)

def box30233_13_gram1 : Tree 12 := .split 4 0xa0638063a3623260 1 3 (82138144704290) box30233_13_gram2 box30233_13_gram11
private theorem box30233_13_gram1_checked : box30233_13_gram1.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram1_run box30233_13_gram1_left_eq box30233_13_gram1_right_eq box30233_13_gram2_checked box30233_13_gram11_checked

private def box30233_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram0_right.bind (run row30233Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30233_13_gram12_run0 : Option (Grid 12) := box30233_13_gram12_run0Rows.map Grid.ofRows
private theorem box30233_13_gram12_run0_eq : (box30233_13_gram0_right.bind (run row30233Orientation.signs 1 0x3270)) = box30233_13_gram12_run0 := by decide +kernel

private theorem box30233_13_gram12_run : box30233_13_gram0_right.bind (run row30233Orientation.signs 1 0x3270) = box30233_13_gram12_run0 :=
  box30233_13_gram12_run0_eq

private def box30233_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram12_run0 0 0 1 3 (82138144704290) false).map Grid.toRows)
private def box30233_13_gram12_left : Option (Grid 12) := box30233_13_gram12_leftRows.map Grid.ofRows
private theorem box30233_13_gram12_left_eq : splitChild? row30233Orientation.signs box30233_13_gram12_run0 0 0 1 3 (82138144704290) false = box30233_13_gram12_left := by decide +kernel

private def box30233_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram12_run0 0 0 1 3 (82138144704290) true).map Grid.toRows)
private def box30233_13_gram12_right : Option (Grid 12) := box30233_13_gram12_rightRows.map Grid.ofRows
private theorem box30233_13_gram12_right_eq : splitChild? row30233Orientation.signs box30233_13_gram12_run0 0 0 1 3 (82138144704290) true = box30233_13_gram12_right := by decide +kernel

private theorem box30233_13_gram13_run : box30233_13_gram12_left.bind (run row30233Orientation.signs 0 0x0) = box30233_13_gram12_left :=
  run_from_zero row30233Orientation.signs 0 box30233_13_gram12_left

private def box30233_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram12_left 0 0 0 6 (170760264365659) false).map Grid.toRows)
private def box30233_13_gram13_left : Option (Grid 12) := box30233_13_gram13_leftRows.map Grid.ofRows
private theorem box30233_13_gram13_left_eq : splitChild? row30233Orientation.signs box30233_13_gram12_left 0 0 0 6 (170760264365659) false = box30233_13_gram13_left := by decide +kernel

private def box30233_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram12_left 0 0 0 6 (170760264365659) true).map Grid.toRows)
private def box30233_13_gram13_right : Option (Grid 12) := box30233_13_gram13_rightRows.map Grid.ofRows
private theorem box30233_13_gram13_right_eq : splitChild? row30233Orientation.signs box30233_13_gram12_left 0 0 0 6 (170760264365659) true = box30233_13_gram13_right := by decide +kernel

private def box30233_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram13_left.bind (run row30233Orientation.signs 19 0x813080a6b083a083a37280a6a376a670a360a083a67080a6a062a063a3623270a07670633260))).map Grid.toRows)
private def box30233_13_gram14_run0 : Option (Grid 12) := box30233_13_gram14_run0Rows.map Grid.ofRows
private theorem box30233_13_gram14_run0_eq : (box30233_13_gram13_left.bind (run row30233Orientation.signs 19 0x813080a6b083a083a37280a6a376a670a360a083a67080a6a062a063a3623270a07670633260)) = box30233_13_gram14_run0 := by decide +kernel

private theorem box30233_13_gram14_run : box30233_13_gram13_left.bind (run row30233Orientation.signs 19 0x813080a6b083a083a37280a6a376a670a360a083a67080a6a062a063a3623270a07670633260) = box30233_13_gram14_run0 :=
  box30233_13_gram14_run0_eq

private def box30233_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram14_run0 0 0 1 3 (54910218403309) false).map Grid.toRows)
private def box30233_13_gram14_left : Option (Grid 12) := box30233_13_gram14_leftRows.map Grid.ofRows
private theorem box30233_13_gram14_left_eq : splitChild? row30233Orientation.signs box30233_13_gram14_run0 0 0 1 3 (54910218403309) false = box30233_13_gram14_left := by decide +kernel

private def box30233_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram14_run0 0 0 1 3 (54910218403309) true).map Grid.toRows)
private def box30233_13_gram14_right : Option (Grid 12) := box30233_13_gram14_rightRows.map Grid.ofRows
private theorem box30233_13_gram14_right_eq : splitChild? row30233Orientation.signs box30233_13_gram14_run0 0 0 1 3 (54910218403309) true = box30233_13_gram14_right := by decide +kernel

private def box30233_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram14_left.bind (run row30233Orientation.signs 7 0xb183b39181b0b1839143b0414031))).map Grid.toRows)
private def box30233_13_gram15_run0 : Option (Grid 12) := box30233_13_gram15_run0Rows.map Grid.ofRows
private theorem box30233_13_gram15_run0_eq : (box30233_13_gram14_left.bind (run row30233Orientation.signs 7 0xb183b39181b0b1839143b0414031)) = box30233_13_gram15_run0 := by decide +kernel

private theorem box30233_13_gram15_run : box30233_13_gram14_left.bind (run row30233Orientation.signs 7 0xb183b39181b0b1839143b0414031) = box30233_13_gram15_run0 :=
  box30233_13_gram15_run0_eq

def box30233_13_gram15 : Tree 12 := .close 7 0xb183b39181b0b1839143b0414031
private theorem box30233_13_gram15_checked : box30233_13_gram15.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram15_run (by decide +kernel)

private def box30233_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram14_right.bind (run row30233Orientation.signs 2 0xb1838130))).map Grid.toRows)
private def box30233_13_gram16_run0 : Option (Grid 12) := box30233_13_gram16_run0Rows.map Grid.ofRows
private theorem box30233_13_gram16_run0_eq : (box30233_13_gram14_right.bind (run row30233Orientation.signs 2 0xb1838130)) = box30233_13_gram16_run0 := by decide +kernel

private theorem box30233_13_gram16_run : box30233_13_gram14_right.bind (run row30233Orientation.signs 2 0xb1838130) = box30233_13_gram16_run0 :=
  box30233_13_gram16_run0_eq

def box30233_13_gram16 : Tree 12 := .close 2 0xb1838130
private theorem box30233_13_gram16_checked : box30233_13_gram16.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram16_run (by decide +kernel)

def box30233_13_gram14 : Tree 12 := .split 19 0x813080a6b083a083a37280a6a376a670a360a083a67080a6a062a063a3623270a07670633260 1 3 (54910218403309) box30233_13_gram15 box30233_13_gram16
private theorem box30233_13_gram14_checked : box30233_13_gram14.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram14_run box30233_13_gram14_left_eq box30233_13_gram14_right_eq box30233_13_gram15_checked box30233_13_gram16_checked

private def box30233_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram13_right.bind (run row30233Orientation.signs 1 0x5062))).map Grid.toRows)
private def box30233_13_gram17_run0 : Option (Grid 12) := box30233_13_gram17_run0Rows.map Grid.ofRows
private theorem box30233_13_gram17_run0_eq : (box30233_13_gram13_right.bind (run row30233Orientation.signs 1 0x5062)) = box30233_13_gram17_run0 := by decide +kernel

private theorem box30233_13_gram17_run : box30233_13_gram13_right.bind (run row30233Orientation.signs 1 0x5062) = box30233_13_gram17_run0 :=
  box30233_13_gram17_run0_eq

private def box30233_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram17_run0 0 0 1 3 (54910218403309) false).map Grid.toRows)
private def box30233_13_gram17_left : Option (Grid 12) := box30233_13_gram17_leftRows.map Grid.ofRows
private theorem box30233_13_gram17_left_eq : splitChild? row30233Orientation.signs box30233_13_gram17_run0 0 0 1 3 (54910218403309) false = box30233_13_gram17_left := by decide +kernel

private def box30233_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram17_run0 0 0 1 3 (54910218403309) true).map Grid.toRows)
private def box30233_13_gram17_right : Option (Grid 12) := box30233_13_gram17_rightRows.map Grid.ofRows
private theorem box30233_13_gram17_right_eq : splitChild? row30233Orientation.signs box30233_13_gram17_run0 0 0 1 3 (54910218403309) true = box30233_13_gram17_right := by decide +kernel

private theorem box30233_13_gram18_run : box30233_13_gram17_left.bind (run row30233Orientation.signs 0 0x0) = box30233_13_gram17_left :=
  run_from_zero row30233Orientation.signs 0 box30233_13_gram17_left

private def box30233_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram17_left 0 0 0 6 (189860125100616) false).map Grid.toRows)
private def box30233_13_gram18_left : Option (Grid 12) := box30233_13_gram18_leftRows.map Grid.ofRows
private theorem box30233_13_gram18_left_eq : splitChild? row30233Orientation.signs box30233_13_gram17_left 0 0 0 6 (189860125100616) false = box30233_13_gram18_left := by decide +kernel

private def box30233_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram17_left 0 0 0 6 (189860125100616) true).map Grid.toRows)
private def box30233_13_gram18_right : Option (Grid 12) := box30233_13_gram18_rightRows.map Grid.ofRows
private theorem box30233_13_gram18_right_eq : splitChild? row30233Orientation.signs box30233_13_gram17_left 0 0 0 6 (189860125100616) true = box30233_13_gram18_right := by decide +kernel

private def box30233_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram18_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_13_gram19_run0 : Option (Grid 12) := box30233_13_gram19_run0Rows.map Grid.ofRows
private theorem box30233_13_gram19_run0_eq : (box30233_13_gram18_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_13_gram19_run0 := by decide +kernel

private theorem box30233_13_gram19_run : box30233_13_gram18_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_13_gram19_run0 :=
  box30233_13_gram19_run0_eq

def box30233_13_gram19 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_13_gram19_checked : box30233_13_gram19.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram19_run (by decide +kernel)

private def box30233_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram18_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260))).map Grid.toRows)
private def box30233_13_gram20_run0 : Option (Grid 12) := box30233_13_gram20_run0Rows.map Grid.ofRows
private theorem box30233_13_gram20_run0_eq : (box30233_13_gram18_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260)) = box30233_13_gram20_run0 := by decide +kernel

private theorem box30233_13_gram20_run : box30233_13_gram18_right.bind (run row30233Orientation.signs 8 0xa051a12050a2a0622130a086a0763260) = box30233_13_gram20_run0 :=
  box30233_13_gram20_run0_eq

def box30233_13_gram20 : Tree 12 := .close 8 0xa051a12050a2a0622130a086a0763260
private theorem box30233_13_gram20_checked : box30233_13_gram20.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram20_run (by decide +kernel)

def box30233_13_gram18 : Tree 12 := .split 0 0x0 0 6 (189860125100616) box30233_13_gram19 box30233_13_gram20
private theorem box30233_13_gram18_checked : box30233_13_gram18.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram18_run box30233_13_gram18_left_eq box30233_13_gram18_right_eq box30233_13_gram19_checked box30233_13_gram20_checked

private def box30233_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram17_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130))).map Grid.toRows)
private def box30233_13_gram21_run0 : Option (Grid 12) := box30233_13_gram21_run0Rows.map Grid.ofRows
private theorem box30233_13_gram21_run0_eq : (box30233_13_gram17_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130)) = box30233_13_gram21_run0 := by decide +kernel

private theorem box30233_13_gram21_run : box30233_13_gram17_right.bind (run row30233Orientation.signs 7 0x5062653153105062652050616130) = box30233_13_gram21_run0 :=
  box30233_13_gram21_run0_eq

private def box30233_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram21_run0 0 0 0 6 (189860125100616) false).map Grid.toRows)
private def box30233_13_gram21_left : Option (Grid 12) := box30233_13_gram21_leftRows.map Grid.ofRows
private theorem box30233_13_gram21_left_eq : splitChild? row30233Orientation.signs box30233_13_gram21_run0 0 0 0 6 (189860125100616) false = box30233_13_gram21_left := by decide +kernel

private def box30233_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram21_run0 0 0 0 6 (189860125100616) true).map Grid.toRows)
private def box30233_13_gram21_right : Option (Grid 12) := box30233_13_gram21_rightRows.map Grid.ofRows
private theorem box30233_13_gram21_right_eq : splitChild? row30233Orientation.signs box30233_13_gram21_run0 0 0 0 6 (189860125100616) true = box30233_13_gram21_right := by decide +kernel

private def box30233_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram21_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260))).map Grid.toRows)
private def box30233_13_gram22_run0 : Option (Grid 12) := box30233_13_gram22_run0Rows.map Grid.ofRows
private theorem box30233_13_gram22_run0_eq : (box30233_13_gram21_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260)) = box30233_13_gram22_run0 := by decide +kernel

private theorem box30233_13_gram22_run : box30233_13_gram21_left.bind (run row30233Orientation.signs 8 0xa062a073a372a3623270a07670633260) = box30233_13_gram22_run0 :=
  box30233_13_gram22_run0_eq

def box30233_13_gram22 : Tree 12 := .close 8 0xa062a073a372a3623270a07670633260
private theorem box30233_13_gram22_checked : box30233_13_gram22.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram22_run (by decide +kernel)

private def box30233_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram21_right.bind (run row30233Orientation.signs 12 0xa051a12050a2a062a0512130a07650625061326061306520))).map Grid.toRows)
private def box30233_13_gram23_run0 : Option (Grid 12) := box30233_13_gram23_run0Rows.map Grid.ofRows
private theorem box30233_13_gram23_run0_eq : (box30233_13_gram21_right.bind (run row30233Orientation.signs 12 0xa051a12050a2a062a0512130a07650625061326061306520)) = box30233_13_gram23_run0 := by decide +kernel

private theorem box30233_13_gram23_run : box30233_13_gram21_right.bind (run row30233Orientation.signs 12 0xa051a12050a2a062a0512130a07650625061326061306520) = box30233_13_gram23_run0 :=
  box30233_13_gram23_run0_eq

def box30233_13_gram23 : Tree 12 := .close 12 0xa051a12050a2a062a0512130a07650625061326061306520
private theorem box30233_13_gram23_checked : box30233_13_gram23.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram23_run (by decide +kernel)

def box30233_13_gram21 : Tree 12 := .split 7 0x5062653153105062652050616130 0 6 (189860125100616) box30233_13_gram22 box30233_13_gram23
private theorem box30233_13_gram21_checked : box30233_13_gram21.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box30233_13_gram21_run box30233_13_gram21_left_eq box30233_13_gram21_right_eq box30233_13_gram22_checked box30233_13_gram23_checked

def box30233_13_gram17 : Tree 12 := .split 1 0x5062 1 3 (54910218403309) box30233_13_gram18 box30233_13_gram21
private theorem box30233_13_gram17_checked : box30233_13_gram17.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30233_13_gram17_run box30233_13_gram17_left_eq box30233_13_gram17_right_eq box30233_13_gram18_checked box30233_13_gram21_checked

def box30233_13_gram13 : Tree 12 := .split 0 0x0 0 6 (170760264365659) box30233_13_gram14 box30233_13_gram17
private theorem box30233_13_gram13_checked : box30233_13_gram13.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box30233_13_gram13_run box30233_13_gram13_left_eq box30233_13_gram13_right_eq box30233_13_gram14_checked box30233_13_gram17_checked

private def box30233_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram12_right.bind (run row30233Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box30233_13_gram24_run0 : Option (Grid 12) := box30233_13_gram24_run0Rows.map Grid.ofRows
private theorem box30233_13_gram24_run0_eq : (box30233_13_gram12_right.bind (run row30233Orientation.signs 2 0x50212130)) = box30233_13_gram24_run0 := by decide +kernel

private theorem box30233_13_gram24_run : box30233_13_gram12_right.bind (run row30233Orientation.signs 2 0x50212130) = box30233_13_gram24_run0 :=
  box30233_13_gram24_run0_eq

private def box30233_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram24_run0 0 0 0 6 (170760264365659) false).map Grid.toRows)
private def box30233_13_gram24_left : Option (Grid 12) := box30233_13_gram24_leftRows.map Grid.ofRows
private theorem box30233_13_gram24_left_eq : splitChild? row30233Orientation.signs box30233_13_gram24_run0 0 0 0 6 (170760264365659) false = box30233_13_gram24_left := by decide +kernel

private def box30233_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30233Orientation.signs box30233_13_gram24_run0 0 0 0 6 (170760264365659) true).map Grid.toRows)
private def box30233_13_gram24_right : Option (Grid 12) := box30233_13_gram24_rightRows.map Grid.ofRows
private theorem box30233_13_gram24_right_eq : splitChild? row30233Orientation.signs box30233_13_gram24_run0 0 0 0 6 (170760264365659) true = box30233_13_gram24_right := by decide +kernel

private def box30233_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram24_left.bind (run row30233Orientation.signs 9 0x10a5a06250212130a063a362327070633260))).map Grid.toRows)
private def box30233_13_gram25_run0 : Option (Grid 12) := box30233_13_gram25_run0Rows.map Grid.ofRows
private theorem box30233_13_gram25_run0_eq : (box30233_13_gram24_left.bind (run row30233Orientation.signs 9 0x10a5a06250212130a063a362327070633260)) = box30233_13_gram25_run0 := by decide +kernel

private theorem box30233_13_gram25_run : box30233_13_gram24_left.bind (run row30233Orientation.signs 9 0x10a5a06250212130a063a362327070633260) = box30233_13_gram25_run0 :=
  box30233_13_gram25_run0_eq

def box30233_13_gram25 : Tree 12 := .close 9 0x10a5a06250212130a063a362327070633260
private theorem box30233_13_gram25_checked : box30233_13_gram25.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box30233_13_gram25_run (by decide +kernel)

private def box30233_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram24_right.bind (run row30233Orientation.signs 32 0x73a2a372a362a342423172302130312042103210429392634031327021503210706350626052502121504230652032105062502121502130652050625021327021506520706350626520))).map Grid.toRows)
private def box30233_13_gram26_run0 : Option (Grid 12) := box30233_13_gram26_run0Rows.map Grid.ofRows
private theorem box30233_13_gram26_run0_eq : (box30233_13_gram24_right.bind (run row30233Orientation.signs 32 0x73a2a372a362a342423172302130312042103210429392634031327021503210706350626052502121504230652032105062502121502130652050625021327021506520706350626520)) = box30233_13_gram26_run0 := by decide +kernel

private def box30233_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30233_13_gram26_run0.bind (run row30233Orientation.signs 5 0x73a2a372a362a3424231))).map Grid.toRows)
private def box30233_13_gram26_run32 : Option (Grid 12) := box30233_13_gram26_run32Rows.map Grid.ofRows
private theorem box30233_13_gram26_run32_eq : (box30233_13_gram26_run0.bind (run row30233Orientation.signs 5 0x73a2a372a362a3424231)) = box30233_13_gram26_run32 := by decide +kernel

private theorem box30233_13_gram26_run : box30233_13_gram24_right.bind (run row30233Orientation.signs 37 0x73a2a372a362a342423172302130312042103210429392634031327021503210706350626052502121504230652032105062502121502130652050625021327021506520706350626520) = box30233_13_gram26_run32 :=
  run_from_eq row30233Orientation.signs 32 5 0x73a2a372a362a342423172302130312042103210429392634031327021503210706350626052502121504230652032105062502121502130652050625021327021506520706350626520 box30233_13_gram26_run0_eq (box30233_13_gram26_run32_eq)

def box30233_13_gram26 : Tree 12 := .close 37 0x73a2a372a362a342423172302130312042103210429392634031327021503210706350626052502121504230652032105062502121502130652050625021327021506520706350626520
private theorem box30233_13_gram26_checked : box30233_13_gram26.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box30233_13_gram26_run (by decide +kernel)

def box30233_13_gram24 : Tree 12 := .split 2 0x50212130 0 6 (170760264365659) box30233_13_gram25 box30233_13_gram26
private theorem box30233_13_gram24_checked : box30233_13_gram24.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box30233_13_gram24_run box30233_13_gram24_left_eq box30233_13_gram24_right_eq box30233_13_gram25_checked box30233_13_gram26_checked

def box30233_13_gram12 : Tree 12 := .split 1 0x3270 1 3 (82138144704290) box30233_13_gram13 box30233_13_gram24
private theorem box30233_13_gram12_checked : box30233_13_gram12.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box30233_13_gram12_run box30233_13_gram12_left_eq box30233_13_gram12_right_eq box30233_13_gram13_checked box30233_13_gram24_checked

def box30233_13_gram0 : Tree 12 := .split 5 0x3140a386974360724031 0 6 (132560542895746) box30233_13_gram1 box30233_13_gram12
private theorem box30233_13_gram0_checked : box30233_13_gram0.checkToFrom row30233Orientation.signs (fun _ => false) box30233_13_start = true :=
  Tree.checkToFrom_split_eq box30233_13_gram0_run box30233_13_gram0_left_eq box30233_13_gram0_right_eq box30233_13_gram1_checked box30233_13_gram12_checked

def box30233_13 : CoherenceTree 12 := .box box30233_13_gram0

theorem box30233_13_checked : box30233_13.withAngles row30233Pattern row30233Orientation.signs row30233Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30233Pattern) (s := row30233Orientation.signs) (cuts := row30233Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30233_13_gram0)
    box30233_13_start_eq box30233_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
