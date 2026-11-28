module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27789_6_start : Option (Grid 12) := box27789_6_startRows.map Grid.ofRows
private theorem box27789_6_start_eq : (some (angleStart row27789Pattern row27789Cuts (206004498580110, 206373934487043))) = box27789_6_start := by decide +kernel

private def box27789_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_start.bind (run row27789Orientation.signs 16 0xb29692b6b2962130321092b6b2962130321061b892b6b296a395b184b0414390))).map Grid.toRows)
private def box27789_6_gram0_run0 : Option (Grid 12) := box27789_6_gram0_run0Rows.map Grid.ofRows
private theorem box27789_6_gram0_run0_eq : (box27789_6_start.bind (run row27789Orientation.signs 16 0xb29692b6b2962130321092b6b2962130321061b892b6b296a395b184b0414390)) = box27789_6_gram0_run0 := by decide +kernel

private theorem box27789_6_gram0_run : box27789_6_start.bind (run row27789Orientation.signs 16 0xb29692b6b2962130321092b6b2962130321061b892b6b296a395b184b0414390) = box27789_6_gram0_run0 :=
  box27789_6_gram0_run0_eq

private def box27789_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram0_run0 0 0 1 10 (128094201590957) false).map Grid.toRows)
private def box27789_6_gram0_left : Option (Grid 12) := box27789_6_gram0_leftRows.map Grid.ofRows
private theorem box27789_6_gram0_left_eq : splitChild? row27789Orientation.signs box27789_6_gram0_run0 0 0 1 10 (128094201590957) false = box27789_6_gram0_left := by decide +kernel

private def box27789_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram0_run0 0 0 1 10 (128094201590957) true).map Grid.toRows)
private def box27789_6_gram0_right : Option (Grid 12) := box27789_6_gram0_rightRows.map Grid.ofRows
private theorem box27789_6_gram0_right_eq : splitChild? row27789Orientation.signs box27789_6_gram0_run0 0 0 1 10 (128094201590957) true = box27789_6_gram0_right := by decide +kernel

private def box27789_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4))).map Grid.toRows)
private def box27789_6_gram1_run0 : Option (Grid 12) := box27789_6_gram1_run0Rows.map Grid.ofRows
private theorem box27789_6_gram1_run0_eq : (box27789_6_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4)) = box27789_6_gram1_run0 := by decide +kernel

private theorem box27789_6_gram1_run : box27789_6_gram0_left.bind (run row27789Orientation.signs 5 0xa072709497a191a591a4) = box27789_6_gram1_run0 :=
  box27789_6_gram1_run0_eq

private def box27789_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram1_run0 0 0 1 10 (88954335142914) false).map Grid.toRows)
private def box27789_6_gram1_left : Option (Grid 12) := box27789_6_gram1_leftRows.map Grid.ofRows
private theorem box27789_6_gram1_left_eq : splitChild? row27789Orientation.signs box27789_6_gram1_run0 0 0 1 10 (88954335142914) false = box27789_6_gram1_left := by decide +kernel

private def box27789_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram1_run0 0 0 1 10 (88954335142914) true).map Grid.toRows)
private def box27789_6_gram1_right : Option (Grid 12) := box27789_6_gram1_rightRows.map Grid.ofRows
private theorem box27789_6_gram1_right_eq : splitChild? row27789Orientation.signs box27789_6_gram1_run0 0 0 1 10 (88954335142914) true = box27789_6_gram1_right := by decide +kernel

private def box27789_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram1_left.bind (run row27789Orientation.signs 21 0x706276817031732061b971a47394a19470949754608387a154a180919841903191a54395a19591a454a1))).map Grid.toRows)
private def box27789_6_gram2_run0 : Option (Grid 12) := box27789_6_gram2_run0Rows.map Grid.ofRows
private theorem box27789_6_gram2_run0_eq : (box27789_6_gram1_left.bind (run row27789Orientation.signs 21 0x706276817031732061b971a47394a19470949754608387a154a180919841903191a54395a19591a454a1)) = box27789_6_gram2_run0 := by decide +kernel

private theorem box27789_6_gram2_run : box27789_6_gram1_left.bind (run row27789Orientation.signs 21 0x706276817031732061b971a47394a19470949754608387a154a180919841903191a54395a19591a454a1) = box27789_6_gram2_run0 :=
  box27789_6_gram2_run0_eq

def box27789_6_gram2 : Tree 12 := .close 21 0x706276817031732061b971a47394a19470949754608387a154a180919841903191a54395a19591a454a1
private theorem box27789_6_gram2_checked : box27789_6_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram2_run (by decide +kernel)

private def box27789_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091))).map Grid.toRows)
private def box27789_6_gram3_run0 : Option (Grid 12) := box27789_6_gram3_run0Rows.map Grid.ofRows
private theorem box27789_6_gram3_run0_eq : (box27789_6_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091)) = box27789_6_gram3_run0 := by decide +kernel

private theorem box27789_6_gram3_run : box27789_6_gram1_right.bind (run row27789Orientation.signs 5 0x439571a497a154a1a091) = box27789_6_gram3_run0 :=
  box27789_6_gram3_run0_eq

private def box27789_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram3_run0 0 0 3 10 (-55839208629749) false).map Grid.toRows)
private def box27789_6_gram3_left : Option (Grid 12) := box27789_6_gram3_leftRows.map Grid.ofRows
private theorem box27789_6_gram3_left_eq : splitChild? row27789Orientation.signs box27789_6_gram3_run0 0 0 3 10 (-55839208629749) false = box27789_6_gram3_left := by decide +kernel

private def box27789_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram3_run0 0 0 3 10 (-55839208629749) true).map Grid.toRows)
private def box27789_6_gram3_right : Option (Grid 12) := box27789_6_gram3_rightRows.map Grid.ofRows
private theorem box27789_6_gram3_right_eq : splitChild? row27789Orientation.signs box27789_6_gram3_run0 0 0 3 10 (-55839208629749) true = box27789_6_gram3_right := by decide +kernel

private def box27789_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram3_left.bind (run row27789Orientation.signs 25 0x70627681603161806194709460948063607297a1768164a9709487a361a380a3a683739597a495a391a3a693a95373a1a031))).map Grid.toRows)
private def box27789_6_gram4_run0 : Option (Grid 12) := box27789_6_gram4_run0Rows.map Grid.ofRows
private theorem box27789_6_gram4_run0_eq : (box27789_6_gram3_left.bind (run row27789Orientation.signs 25 0x70627681603161806194709460948063607297a1768164a9709487a361a380a3a683739597a495a391a3a693a95373a1a031)) = box27789_6_gram4_run0 := by decide +kernel

private theorem box27789_6_gram4_run : box27789_6_gram3_left.bind (run row27789Orientation.signs 25 0x70627681603161806194709460948063607297a1768164a9709487a361a380a3a683739597a495a391a3a693a95373a1a031) = box27789_6_gram4_run0 :=
  box27789_6_gram4_run0_eq

def box27789_6_gram4 : Tree 12 := .close 25 0x70627681603161806194709460948063607297a1768164a9709487a361a380a3a683739597a495a391a3a693a95373a1a031
private theorem box27789_6_gram4_checked : box27789_6_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram4_run (by decide +kernel)

private theorem box27789_6_gram5_run : box27789_6_gram3_right.bind (run row27789Orientation.signs 0 0x0) = box27789_6_gram3_right :=
  run_from_zero row27789Orientation.signs 0 box27789_6_gram3_right

private def box27789_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram3_right 0 0 1 10 (108524268366935) false).map Grid.toRows)
private def box27789_6_gram5_left : Option (Grid 12) := box27789_6_gram5_leftRows.map Grid.ofRows
private theorem box27789_6_gram5_left_eq : splitChild? row27789Orientation.signs box27789_6_gram3_right 0 0 1 10 (108524268366935) false = box27789_6_gram5_left := by decide +kernel

private def box27789_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram3_right 0 0 1 10 (108524268366935) true).map Grid.toRows)
private def box27789_6_gram5_right : Option (Grid 12) := box27789_6_gram5_rightRows.map Grid.ofRows
private theorem box27789_6_gram5_right_eq : splitChild? row27789Orientation.signs box27789_6_gram3_right 0 0 1 10 (108524268366935) true = box27789_6_gram5_right := by decide +kernel

private def box27789_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram5_left.bind (run row27789Orientation.signs 16 0x8063607276817031732061b991a471a47394709491a380a397a187a143a1a031))).map Grid.toRows)
private def box27789_6_gram6_run0 : Option (Grid 12) := box27789_6_gram6_run0Rows.map Grid.ofRows
private theorem box27789_6_gram6_run0_eq : (box27789_6_gram5_left.bind (run row27789Orientation.signs 16 0x8063607276817031732061b991a471a47394709491a380a397a187a143a1a031)) = box27789_6_gram6_run0 := by decide +kernel

private theorem box27789_6_gram6_run : box27789_6_gram5_left.bind (run row27789Orientation.signs 16 0x8063607276817031732061b991a471a47394709491a380a397a187a143a1a031) = box27789_6_gram6_run0 :=
  box27789_6_gram6_run0_eq

def box27789_6_gram6 : Tree 12 := .close 16 0x8063607276817031732061b991a471a47394709491a380a397a187a143a1a031
private theorem box27789_6_gram6_checked : box27789_6_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram6_run (by decide +kernel)

private def box27789_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031))).map Grid.toRows)
private def box27789_6_gram7_run0 : Option (Grid 12) := box27789_6_gram7_run0Rows.map Grid.ofRows
private theorem box27789_6_gram7_run0_eq : (box27789_6_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031)) = box27789_6_gram7_run0 := by decide +kernel

private theorem box27789_6_gram7_run : box27789_6_gram5_right.bind (run row27789Orientation.signs 13 0x706270316083765373a17341534175a471a480a354a143a1a031) = box27789_6_gram7_run0 :=
  box27789_6_gram7_run0_eq

def box27789_6_gram7 : Tree 12 := .close 13 0x706270316083765373a17341534175a471a480a354a143a1a031
private theorem box27789_6_gram7_checked : box27789_6_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27789_6_gram7_run (by decide +kernel)

def box27789_6_gram5 : Tree 12 := .split 0 0x0 1 10 (108524268366935) box27789_6_gram6 box27789_6_gram7
private theorem box27789_6_gram5_checked : box27789_6_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27789_6_gram5_run box27789_6_gram5_left_eq box27789_6_gram5_right_eq box27789_6_gram6_checked box27789_6_gram7_checked

def box27789_6_gram3 : Tree 12 := .split 5 0x439571a497a154a1a091 3 10 (-55839208629749) box27789_6_gram4 box27789_6_gram5
private theorem box27789_6_gram3_checked : box27789_6_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_6_gram3_run box27789_6_gram3_left_eq box27789_6_gram3_right_eq box27789_6_gram4_checked box27789_6_gram5_checked

def box27789_6_gram1 : Tree 12 := .split 5 0xa072709497a191a591a4 1 10 (88954335142914) box27789_6_gram2 box27789_6_gram3
private theorem box27789_6_gram1_checked : box27789_6_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_6_gram1_run box27789_6_gram1_left_eq box27789_6_gram1_right_eq box27789_6_gram2_checked box27789_6_gram3_checked

private def box27789_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram0_right.bind (run row27789Orientation.signs 4 0x5471a6b9b1a5ba81))).map Grid.toRows)
private def box27789_6_gram8_run0 : Option (Grid 12) := box27789_6_gram8_run0Rows.map Grid.ofRows
private theorem box27789_6_gram8_run0_eq : (box27789_6_gram0_right.bind (run row27789Orientation.signs 4 0x5471a6b9b1a5ba81)) = box27789_6_gram8_run0 := by decide +kernel

private theorem box27789_6_gram8_run : box27789_6_gram0_right.bind (run row27789Orientation.signs 4 0x5471a6b9b1a5ba81) = box27789_6_gram8_run0 :=
  box27789_6_gram8_run0_eq

private def box27789_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram8_run0 0 0 1 10 (167234068039000) false).map Grid.toRows)
private def box27789_6_gram8_left : Option (Grid 12) := box27789_6_gram8_leftRows.map Grid.ofRows
private theorem box27789_6_gram8_left_eq : splitChild? row27789Orientation.signs box27789_6_gram8_run0 0 0 1 10 (167234068039000) false = box27789_6_gram8_left := by decide +kernel

private def box27789_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram8_run0 0 0 1 10 (167234068039000) true).map Grid.toRows)
private def box27789_6_gram8_right : Option (Grid 12) := box27789_6_gram8_rightRows.map Grid.ofRows
private theorem box27789_6_gram8_right_eq : splitChild? row27789Orientation.signs box27789_6_gram8_run0 0 0 1 10 (167234068039000) true = box27789_6_gram8_right := by decide +kernel

private def box27789_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4))).map Grid.toRows)
private def box27789_6_gram9_run0 : Option (Grid 12) := box27789_6_gram9_run0Rows.map Grid.ofRows
private theorem box27789_6_gram9_run0_eq : (box27789_6_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4)) = box27789_6_gram9_run0 := by decide +kernel

private theorem box27789_6_gram9_run : box27789_6_gram8_left.bind (run row27789Orientation.signs 2 0xb1a571a4) = box27789_6_gram9_run0 :=
  box27789_6_gram9_run0_eq

private def box27789_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram9_run0 0 0 3 10 (-55839208629749) false).map Grid.toRows)
private def box27789_6_gram9_left : Option (Grid 12) := box27789_6_gram9_leftRows.map Grid.ofRows
private theorem box27789_6_gram9_left_eq : splitChild? row27789Orientation.signs box27789_6_gram9_run0 0 0 3 10 (-55839208629749) false = box27789_6_gram9_left := by decide +kernel

private def box27789_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram9_run0 0 0 3 10 (-55839208629749) true).map Grid.toRows)
private def box27789_6_gram9_right : Option (Grid 12) := box27789_6_gram9_rightRows.map Grid.ofRows
private theorem box27789_6_gram9_right_eq : splitChild? row27789Orientation.signs box27789_6_gram9_run0 0 0 3 10 (-55839208629749) true = box27789_6_gram9_right := by decide +kernel

private def box27789_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram9_left.bind (run row27789Orientation.signs 32 0x706276817051603161306194609464b361a3a683607250b176817051b0315031403163b943b961b9b3a953a950a9b3a891a5a395b08495a391a380a3a693a093a95343a1a031))).map Grid.toRows)
private def box27789_6_gram10_run0 : Option (Grid 12) := box27789_6_gram10_run0Rows.map Grid.ofRows
private theorem box27789_6_gram10_run0_eq : (box27789_6_gram9_left.bind (run row27789Orientation.signs 32 0x706276817051603161306194609464b361a3a683607250b176817051b0315031403163b943b961b9b3a953a950a9b3a891a5a395b08495a391a380a3a693a093a95343a1a031)) = box27789_6_gram10_run0 := by decide +kernel

private def box27789_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram10_run0.bind (run row27789Orientation.signs 3 0x706276817051))).map Grid.toRows)
private def box27789_6_gram10_run32 : Option (Grid 12) := box27789_6_gram10_run32Rows.map Grid.ofRows
private theorem box27789_6_gram10_run32_eq : (box27789_6_gram10_run0.bind (run row27789Orientation.signs 3 0x706276817051)) = box27789_6_gram10_run32 := by decide +kernel

private theorem box27789_6_gram10_run : box27789_6_gram9_left.bind (run row27789Orientation.signs 35 0x706276817051603161306194609464b361a3a683607250b176817051b0315031403163b943b961b9b3a953a950a9b3a891a5a395b08495a391a380a3a693a093a95343a1a031) = box27789_6_gram10_run32 :=
  run_from_eq row27789Orientation.signs 32 3 0x706276817051603161306194609464b361a3a683607250b176817051b0315031403163b943b961b9b3a953a950a9b3a891a5a395b08495a391a380a3a693a093a95343a1a031 box27789_6_gram10_run0_eq (box27789_6_gram10_run32_eq)

def box27789_6_gram10 : Tree 12 := .close 35 0x706276817051603161306194609464b361a3a683607250b176817051b0315031403163b943b961b9b3a953a950a9b3a891a5a395b08495a391a380a3a693a093a95343a1a031
private theorem box27789_6_gram10_checked : box27789_6_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram10_run (by decide +kernel)

private theorem box27789_6_gram11_run : box27789_6_gram9_right.bind (run row27789Orientation.signs 0 0x0) = box27789_6_gram9_right :=
  run_from_zero row27789Orientation.signs 0 box27789_6_gram9_right

private def box27789_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram9_right 0 0 1 10 (147664134814978) false).map Grid.toRows)
private def box27789_6_gram11_left : Option (Grid 12) := box27789_6_gram11_leftRows.map Grid.ofRows
private theorem box27789_6_gram11_left_eq : splitChild? row27789Orientation.signs box27789_6_gram9_right 0 0 1 10 (147664134814978) false = box27789_6_gram11_left := by decide +kernel

private def box27789_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram9_right 0 0 1 10 (147664134814978) true).map Grid.toRows)
private def box27789_6_gram11_right : Option (Grid 12) := box27789_6_gram11_rightRows.map Grid.ofRows
private theorem box27789_6_gram11_right_eq : splitChild? row27789Orientation.signs box27789_6_gram9_right 0 0 1 10 (147664134814978) true = box27789_6_gram11_right := by decide +kernel

private def box27789_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram11_left.bind (run row27789Orientation.signs 7 0x439575a1a0915471a05191a571a4))).map Grid.toRows)
private def box27789_6_gram12_run0 : Option (Grid 12) := box27789_6_gram12_run0Rows.map Grid.ofRows
private theorem box27789_6_gram12_run0_eq : (box27789_6_gram11_left.bind (run row27789Orientation.signs 7 0x439575a1a0915471a05191a571a4)) = box27789_6_gram12_run0 := by decide +kernel

private theorem box27789_6_gram12_run : box27789_6_gram11_left.bind (run row27789Orientation.signs 7 0x439575a1a0915471a05191a571a4) = box27789_6_gram12_run0 :=
  box27789_6_gram12_run0_eq

private def box27789_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram12_run0 0 0 3 10 (-37951658357864) false).map Grid.toRows)
private def box27789_6_gram12_left : Option (Grid 12) := box27789_6_gram12_leftRows.map Grid.ofRows
private theorem box27789_6_gram12_left_eq : splitChild? row27789Orientation.signs box27789_6_gram12_run0 0 0 3 10 (-37951658357864) false = box27789_6_gram12_left := by decide +kernel

private def box27789_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram12_run0 0 0 3 10 (-37951658357864) true).map Grid.toRows)
private def box27789_6_gram12_right : Option (Grid 12) := box27789_6_gram12_rightRows.map Grid.ofRows
private theorem box27789_6_gram12_right_eq : splitChild? row27789Orientation.signs box27789_6_gram12_run0 0 0 3 10 (-37951658357864) true = box27789_6_gram12_right := by decide +kernel

private def box27789_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693))).map Grid.toRows)
private def box27789_6_gram13_run0 : Option (Grid 12) := box27789_6_gram13_run0Rows.map Grid.ofRows
private theorem box27789_6_gram13_run0_eq : (box27789_6_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693)) = box27789_6_gram13_run0 := by decide +kernel

private theorem box27789_6_gram13_run : box27789_6_gram12_left.bind (run row27789Orientation.signs 4 0xb3a9b3a891a3a693) = box27789_6_gram13_run0 :=
  box27789_6_gram13_run0_eq

private def box27789_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram13_run0 0 0 1 10 (137879168202967) false).map Grid.toRows)
private def box27789_6_gram13_left : Option (Grid 12) := box27789_6_gram13_leftRows.map Grid.ofRows
private theorem box27789_6_gram13_left_eq : splitChild? row27789Orientation.signs box27789_6_gram13_run0 0 0 1 10 (137879168202967) false = box27789_6_gram13_left := by decide +kernel

private def box27789_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram13_run0 0 0 1 10 (137879168202967) true).map Grid.toRows)
private def box27789_6_gram13_right : Option (Grid 12) := box27789_6_gram13_rightRows.map Grid.ofRows
private theorem box27789_6_gram13_right_eq : splitChild? row27789Orientation.signs box27789_6_gram13_run0 0 0 1 10 (137879168202967) true = box27789_6_gram13_right := by decide +kernel

private def box27789_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram13_left.bind (run row27789Orientation.signs 25 0x80b6b096b08490a380a36072706276b1b78176817051b74161b975a471a4619464b360a350a387a154a153a143a150a1a031))).map Grid.toRows)
private def box27789_6_gram14_run0 : Option (Grid 12) := box27789_6_gram14_run0Rows.map Grid.ofRows
private theorem box27789_6_gram14_run0_eq : (box27789_6_gram13_left.bind (run row27789Orientation.signs 25 0x80b6b096b08490a380a36072706276b1b78176817051b74161b975a471a4619464b360a350a387a154a153a143a150a1a031)) = box27789_6_gram14_run0 := by decide +kernel

private theorem box27789_6_gram14_run : box27789_6_gram13_left.bind (run row27789Orientation.signs 25 0x80b6b096b08490a380a36072706276b1b78176817051b74161b975a471a4619464b360a350a387a154a153a143a150a1a031) = box27789_6_gram14_run0 :=
  box27789_6_gram14_run0_eq

def box27789_6_gram14 : Tree 12 := .close 25 0x80b6b096b08490a380a36072706276b1b78176817051b74161b975a471a4619464b360a350a387a154a153a143a150a1a031
private theorem box27789_6_gram14_checked : box27789_6_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram14_run (by decide +kernel)

private def box27789_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram13_right.bind (run row27789Orientation.signs 20 0x4096408664b38063607276b1b7517051b741b3a8b1a575a471a4619464b391a3504354a143a1ba81))).map Grid.toRows)
private def box27789_6_gram15_run0 : Option (Grid 12) := box27789_6_gram15_run0Rows.map Grid.ofRows
private theorem box27789_6_gram15_run0_eq : (box27789_6_gram13_right.bind (run row27789Orientation.signs 20 0x4096408664b38063607276b1b7517051b741b3a8b1a575a471a4619464b391a3504354a143a1ba81)) = box27789_6_gram15_run0 := by decide +kernel

private theorem box27789_6_gram15_run : box27789_6_gram13_right.bind (run row27789Orientation.signs 20 0x4096408664b38063607276b1b7517051b741b3a8b1a575a471a4619464b391a3504354a143a1ba81) = box27789_6_gram15_run0 :=
  box27789_6_gram15_run0_eq

def box27789_6_gram15 : Tree 12 := .close 20 0x4096408664b38063607276b1b7517051b741b3a8b1a575a471a4619464b391a3504354a143a1ba81
private theorem box27789_6_gram15_checked : box27789_6_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27789_6_gram15_run (by decide +kernel)

def box27789_6_gram13 : Tree 12 := .split 4 0xb3a9b3a891a3a693 1 10 (137879168202967) box27789_6_gram14 box27789_6_gram15
private theorem box27789_6_gram13_checked : box27789_6_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27789_6_gram13_run box27789_6_gram13_left_eq box27789_6_gram13_right_eq box27789_6_gram14_checked box27789_6_gram15_checked

private def box27789_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram12_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031))).map Grid.toRows)
private def box27789_6_gram16_run0 : Option (Grid 12) := box27789_6_gram16_run0Rows.map Grid.ofRows
private theorem box27789_6_gram16_run0_eq : (box27789_6_gram12_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031)) = box27789_6_gram16_run0 := by decide +kernel

private theorem box27789_6_gram16_run : box27789_6_gram12_right.bind (run row27789Orientation.signs 10 0x706270316083765373a17341534180a343a1a031) = box27789_6_gram16_run0 :=
  box27789_6_gram16_run0_eq

def box27789_6_gram16 : Tree 12 := .close 10 0x706270316083765373a17341534180a343a1a031
private theorem box27789_6_gram16_checked : box27789_6_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27789_6_gram16_run (by decide +kernel)

def box27789_6_gram12 : Tree 12 := .split 7 0x439575a1a0915471a05191a571a4 3 10 (-37951658357864) box27789_6_gram13 box27789_6_gram16
private theorem box27789_6_gram12_checked : box27789_6_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box27789_6_gram12_run box27789_6_gram12_left_eq box27789_6_gram12_right_eq box27789_6_gram13_checked box27789_6_gram16_checked

private def box27789_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram11_right.bind (run row27789Orientation.signs 17 0xb1a5a072b7a17051ba4161b9b1a575a45471ba515041b1a571a491a354a1ba81ba51))).map Grid.toRows)
private def box27789_6_gram17_run0 : Option (Grid 12) := box27789_6_gram17_run0Rows.map Grid.ofRows
private theorem box27789_6_gram17_run0_eq : (box27789_6_gram11_right.bind (run row27789Orientation.signs 17 0xb1a5a072b7a17051ba4161b9b1a575a45471ba515041b1a571a491a354a1ba81ba51)) = box27789_6_gram17_run0 := by decide +kernel

private theorem box27789_6_gram17_run : box27789_6_gram11_right.bind (run row27789Orientation.signs 17 0xb1a5a072b7a17051ba4161b9b1a575a45471ba515041b1a571a491a354a1ba81ba51) = box27789_6_gram17_run0 :=
  box27789_6_gram17_run0_eq

private def box27789_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram17_run0 0 0 3 10 (-37951658357864) false).map Grid.toRows)
private def box27789_6_gram17_left : Option (Grid 12) := box27789_6_gram17_leftRows.map Grid.ofRows
private theorem box27789_6_gram17_left_eq : splitChild? row27789Orientation.signs box27789_6_gram17_run0 0 0 3 10 (-37951658357864) false = box27789_6_gram17_left := by decide +kernel

private def box27789_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_6_gram17_run0 0 0 3 10 (-37951658357864) true).map Grid.toRows)
private def box27789_6_gram17_right : Option (Grid 12) := box27789_6_gram17_rightRows.map Grid.ofRows
private theorem box27789_6_gram17_right_eq : splitChild? row27789Orientation.signs box27789_6_gram17_run0 0 0 3 10 (-37951658357864) true = box27789_6_gram17_right := by decide +kernel

private def box27789_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram17_left.bind (run row27789Orientation.signs 23 0x1063607276a17051a6906180a630a6b963b961b9b3a9b3a891a380a350a3a693607276b1b7a1ba51ba41b741a031))).map Grid.toRows)
private def box27789_6_gram18_run0 : Option (Grid 12) := box27789_6_gram18_run0Rows.map Grid.ofRows
private theorem box27789_6_gram18_run0_eq : (box27789_6_gram17_left.bind (run row27789Orientation.signs 23 0x1063607276a17051a6906180a630a6b963b961b9b3a9b3a891a380a350a3a693607276b1b7a1ba51ba41b741a031)) = box27789_6_gram18_run0 := by decide +kernel

private theorem box27789_6_gram18_run : box27789_6_gram17_left.bind (run row27789Orientation.signs 23 0x1063607276a17051a6906180a630a6b963b961b9b3a9b3a891a380a350a3a693607276b1b7a1ba51ba41b741a031) = box27789_6_gram18_run0 :=
  box27789_6_gram18_run0_eq

def box27789_6_gram18 : Tree 12 := .close 23 0x1063607276a17051a6906180a630a6b963b961b9b3a9b3a891a380a350a3a693607276b1b7a1ba51ba41b741a031
private theorem box27789_6_gram18_checked : box27789_6_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_6_gram18_run (by decide +kernel)

private def box27789_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram17_right.bind (run row27789Orientation.signs 21 0xa641a69064806180a960a6308063a072607276b1b7a1ba517051b741a6b961b991a380a350a3a693a031))).map Grid.toRows)
private def box27789_6_gram19_run0 : Option (Grid 12) := box27789_6_gram19_run0Rows.map Grid.ofRows
private theorem box27789_6_gram19_run0_eq : (box27789_6_gram17_right.bind (run row27789Orientation.signs 21 0xa641a69064806180a960a6308063a072607276b1b7a1ba517051b741a6b961b991a380a350a3a693a031)) = box27789_6_gram19_run0 := by decide +kernel

private theorem box27789_6_gram19_run : box27789_6_gram17_right.bind (run row27789Orientation.signs 21 0xa641a69064806180a960a6308063a072607276b1b7a1ba517051b741a6b961b991a380a350a3a693a031) = box27789_6_gram19_run0 :=
  box27789_6_gram19_run0_eq

def box27789_6_gram19 : Tree 12 := .close 21 0xa641a69064806180a960a6308063a072607276b1b7a1ba517051b741a6b961b991a380a350a3a693a031
private theorem box27789_6_gram19_checked : box27789_6_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_6_gram19_run (by decide +kernel)

def box27789_6_gram17 : Tree 12 := .split 17 0xb1a5a072b7a17051ba4161b9b1a575a45471ba515041b1a571a491a354a1ba81ba51 3 10 (-37951658357864) box27789_6_gram18 box27789_6_gram19
private theorem box27789_6_gram17_checked : box27789_6_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box27789_6_gram17_run box27789_6_gram17_left_eq box27789_6_gram17_right_eq box27789_6_gram18_checked box27789_6_gram19_checked

def box27789_6_gram11 : Tree 12 := .split 0 0x0 1 10 (147664134814978) box27789_6_gram12 box27789_6_gram17
private theorem box27789_6_gram11_checked : box27789_6_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27789_6_gram11_run box27789_6_gram11_left_eq box27789_6_gram11_right_eq box27789_6_gram12_checked box27789_6_gram17_checked

def box27789_6_gram9 : Tree 12 := .split 2 0xb1a571a4 3 10 (-55839208629749) box27789_6_gram10 box27789_6_gram11
private theorem box27789_6_gram9_checked : box27789_6_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27789_6_gram9_run box27789_6_gram9_left_eq box27789_6_gram9_right_eq box27789_6_gram10_checked box27789_6_gram11_checked

private def box27789_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram8_right.bind (run row27789Orientation.signs 32 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b75497547354a6b391a3a69370a2a2b1b7a175a154a173a153a143a1ba514351a051a031a6b963b9b3a9a3b8b3a8a1b5b3a5b1a571a4504354a143a1ba81ba51a351))).map Grid.toRows)
private def box27789_6_gram20_run0 : Option (Grid 12) := box27789_6_gram20_run0Rows.map Grid.ofRows
private theorem box27789_6_gram20_run0_eq : (box27789_6_gram8_right.bind (run row27789Orientation.signs 32 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b75497547354a6b391a3a69370a2a2b1b7a175a154a173a153a143a1ba514351a051a031a6b963b9b3a9a3b8b3a8a1b5b3a5b1a571a4504354a143a1ba81ba51a351)) = box27789_6_gram20_run0 := by decide +kernel

private def box27789_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_6_gram20_run0.bind (run row27789Orientation.signs 16 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b754))).map Grid.toRows)
private def box27789_6_gram20_run32 : Option (Grid 12) := box27789_6_gram20_run32Rows.map Grid.ofRows
private theorem box27789_6_gram20_run32_eq : (box27789_6_gram20_run0.bind (run row27789Orientation.signs 16 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b754)) = box27789_6_gram20_run32 := by decide +kernel

private theorem box27789_6_gram20_run : box27789_6_gram8_right.bind (run row27789Orientation.signs 48 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b75497547354a6b391a3a69370a2a2b1b7a175a154a173a153a143a1ba514351a051a031a6b963b9b3a9a3b8b3a8a1b5b3a5b1a571a4504354a143a1ba81ba51a351) = box27789_6_gram20_run32 :=
  run_from_eq row27789Orientation.signs 32 16 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b75497547354a6b391a3a69370a2a2b1b7a175a154a173a153a143a1ba514351a051a031a6b963b9b3a9a3b8b3a8a1b5b3a5b1a571a4504354a143a1ba81ba51a351 box27789_6_gram20_run0_eq (box27789_6_gram20_run32_eq)

def box27789_6_gram20 : Tree 12 := .close 48 0x7621213076206120321076b961b960a921b732a7a297b1a571a470a4a954b75497547354a6b391a3a69370a2a2b1b7a175a154a173a153a143a1ba514351a051a031a6b963b9b3a9a3b8b3a8a1b5b3a5b1a571a4504354a143a1ba81ba51a351
private theorem box27789_6_gram20_checked : box27789_6_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_6_gram20_run (by decide +kernel)

def box27789_6_gram8 : Tree 12 := .split 4 0x5471a6b9b1a5ba81 1 10 (167234068039000) box27789_6_gram9 box27789_6_gram20
private theorem box27789_6_gram8_checked : box27789_6_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_6_gram8_run box27789_6_gram8_left_eq box27789_6_gram8_right_eq box27789_6_gram9_checked box27789_6_gram20_checked

def box27789_6_gram0 : Tree 12 := .split 16 0xb29692b6b2962130321092b6b2962130321061b892b6b296a395b184b0414390 1 10 (128094201590957) box27789_6_gram1 box27789_6_gram8
private theorem box27789_6_gram0_checked : box27789_6_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_6_start = true :=
  Tree.checkToFrom_split_eq box27789_6_gram0_run box27789_6_gram0_left_eq box27789_6_gram0_right_eq box27789_6_gram1_checked box27789_6_gram8_checked

def box27789_6 : CoherenceTree 12 := .box box27789_6_gram0

theorem box27789_6_checked : box27789_6.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27789_6_gram0)
    box27789_6_start_eq box27789_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
