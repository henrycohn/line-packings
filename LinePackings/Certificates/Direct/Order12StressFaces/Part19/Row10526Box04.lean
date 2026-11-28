module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10526_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10526_4_start : Option (Grid 12) := box10526_4_startRows.map Grid.ofRows
private theorem box10526_4_start_eq : (some (angleStart row10526Pattern row10526Cuts (205265626766245, 205635062673177))) = box10526_4_start := by decide +kernel

private def box10526_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_start.bind (run row10526Orientation.signs 4 0x21306032326053a8))).map Grid.toRows)
private def box10526_4_gram0_run0 : Option (Grid 12) := box10526_4_gram0_run0Rows.map Grid.ofRows
private theorem box10526_4_gram0_run0_eq : (box10526_4_start.bind (run row10526Orientation.signs 4 0x21306032326053a8)) = box10526_4_gram0_run0 := by decide +kernel

private theorem box10526_4_gram0_run : box10526_4_start.bind (run row10526Orientation.signs 4 0x21306032326053a8) = box10526_4_gram0_run0 :=
  box10526_4_gram0_run0_eq

private def box10526_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram0_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box10526_4_gram0_left : Option (Grid 12) := box10526_4_gram0_leftRows.map Grid.ofRows
private theorem box10526_4_gram0_left_eq : splitChild? row10526Orientation.signs box10526_4_gram0_run0 0 0 4 7 (-111770001300544) false = box10526_4_gram0_left := by decide +kernel

private def box10526_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram0_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box10526_4_gram0_right : Option (Grid 12) := box10526_4_gram0_rightRows.map Grid.ofRows
private theorem box10526_4_gram0_right_eq : splitChild? row10526Orientation.signs box10526_4_gram0_run0 0 0 4 7 (-111770001300544) true = box10526_4_gram0_right := by decide +kernel

private def box10526_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram0_left.bind (run row10526Orientation.signs 5 0xb073648775b4b3744371))).map Grid.toRows)
private def box10526_4_gram1_run0 : Option (Grid 12) := box10526_4_gram1_run0Rows.map Grid.ofRows
private theorem box10526_4_gram1_run0_eq : (box10526_4_gram0_left.bind (run row10526Orientation.signs 5 0xb073648775b4b3744371)) = box10526_4_gram1_run0 := by decide +kernel

private theorem box10526_4_gram1_run : box10526_4_gram0_left.bind (run row10526Orientation.signs 5 0xb073648775b4b3744371) = box10526_4_gram1_run0 :=
  box10526_4_gram1_run0_eq

private def box10526_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram1_run0 0 0 3 4 (89990730561891) false).map Grid.toRows)
private def box10526_4_gram1_left : Option (Grid 12) := box10526_4_gram1_leftRows.map Grid.ofRows
private theorem box10526_4_gram1_left_eq : splitChild? row10526Orientation.signs box10526_4_gram1_run0 0 0 3 4 (89990730561891) false = box10526_4_gram1_left := by decide +kernel

private def box10526_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram1_run0 0 0 3 4 (89990730561891) true).map Grid.toRows)
private def box10526_4_gram1_right : Option (Grid 12) := box10526_4_gram1_rightRows.map Grid.ofRows
private theorem box10526_4_gram1_right_eq : splitChild? row10526Orientation.signs box10526_4_gram1_run0 0 0 3 4 (89990730561891) true = box10526_4_gram1_right := by decide +kernel

private def box10526_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram1_left.bind (run row10526Orientation.signs 19 0x213032606084b374b18360324031438032606084b374a041403143806483a183814340314380))).map Grid.toRows)
private def box10526_4_gram2_run0 : Option (Grid 12) := box10526_4_gram2_run0Rows.map Grid.ofRows
private theorem box10526_4_gram2_run0_eq : (box10526_4_gram1_left.bind (run row10526Orientation.signs 19 0x213032606084b374b18360324031438032606084b374a041403143806483a183814340314380)) = box10526_4_gram2_run0 := by decide +kernel

private theorem box10526_4_gram2_run : box10526_4_gram1_left.bind (run row10526Orientation.signs 19 0x213032606084b374b18360324031438032606084b374a041403143806483a183814340314380) = box10526_4_gram2_run0 :=
  box10526_4_gram2_run0_eq

private def box10526_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram2_run0 0 0 4 7 (-142672456584796) false).map Grid.toRows)
private def box10526_4_gram2_left : Option (Grid 12) := box10526_4_gram2_leftRows.map Grid.ofRows
private theorem box10526_4_gram2_left_eq : splitChild? row10526Orientation.signs box10526_4_gram2_run0 0 0 4 7 (-142672456584796) false = box10526_4_gram2_left := by decide +kernel

private def box10526_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram2_run0 0 0 4 7 (-142672456584796) true).map Grid.toRows)
private def box10526_4_gram2_right : Option (Grid 12) := box10526_4_gram2_rightRows.map Grid.ofRows
private theorem box10526_4_gram2_right_eq : splitChild? row10526Orientation.signs box10526_4_gram2_run0 0 0 4 7 (-142672456584796) true = box10526_4_gram2_right := by decide +kernel

private def box10526_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174))).map Grid.toRows)
private def box10526_4_gram3_run0 : Option (Grid 12) := box10526_4_gram3_run0Rows.map Grid.ofRows
private theorem box10526_4_gram3_run0_eq : (box10526_4_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174)) = box10526_4_gram3_run0 := by decide +kernel

private theorem box10526_4_gram3_run : box10526_4_gram2_left.bind (run row10526Orientation.signs 3 0x83b1b374b174) = box10526_4_gram3_run0 :=
  box10526_4_gram3_run0_eq

def box10526_4_gram3 : Tree 12 := .close 3 0x83b1b374b174
private theorem box10526_4_gram3_checked : box10526_4_gram3.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box10526_4_gram3_run (by decide +kernel)

private def box10526_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974))).map Grid.toRows)
private def box10526_4_gram4_run0 : Option (Grid 12) := box10526_4_gram4_run0Rows.map Grid.ofRows
private theorem box10526_4_gram4_run0_eq : (box10526_4_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974)) = box10526_4_gram4_run0 := by decide +kernel

private theorem box10526_4_gram4_run : box10526_4_gram2_right.bind (run row10526Orientation.signs 3 0x54a7ba94a974) = box10526_4_gram4_run0 :=
  box10526_4_gram4_run0_eq

private def box10526_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram4_run0 0 0 3 4 (67726809698186) false).map Grid.toRows)
private def box10526_4_gram4_left : Option (Grid 12) := box10526_4_gram4_leftRows.map Grid.ofRows
private theorem box10526_4_gram4_left_eq : splitChild? row10526Orientation.signs box10526_4_gram4_run0 0 0 3 4 (67726809698186) false = box10526_4_gram4_left := by decide +kernel

private def box10526_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram4_run0 0 0 3 4 (67726809698186) true).map Grid.toRows)
private def box10526_4_gram4_right : Option (Grid 12) := box10526_4_gram4_rightRows.map Grid.ofRows
private theorem box10526_4_gram4_right_eq : splitChild? row10526Orientation.signs box10526_4_gram4_run0 0 0 3 4 (67726809698186) true = box10526_4_gram4_right := by decide +kernel

private def box10526_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram4_left.bind (run row10526Orientation.signs 32 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40a840a620a3b7a2b5a6946084b3746483b043a043603280314380ba40b24032404296b374b07464837083926387438143b043a04380434380421093b440838043))).map Grid.toRows)
private def box10526_4_gram5_run0 : Option (Grid 12) := box10526_4_gram5_run0Rows.map Grid.ofRows
private theorem box10526_4_gram5_run0_eq : (box10526_4_gram4_left.bind (run row10526Orientation.signs 32 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40a840a620a3b7a2b5a6946084b3746483b043a043603280314380ba40b24032404296b374b07464837083926387438143b043a04380434380421093b440838043)) = box10526_4_gram5_run0 := by decide +kernel

private def box10526_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram5_run0.bind (run row10526Orientation.signs 17 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40))).map Grid.toRows)
private def box10526_4_gram5_run32 : Option (Grid 12) := box10526_4_gram5_run32Rows.map Grid.ofRows
private theorem box10526_4_gram5_run32_eq : (box10526_4_gram5_run0.bind (run row10526Orientation.signs 17 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40)) = box10526_4_gram5_run32 := by decide +kernel

private theorem box10526_4_gram5_run : box10526_4_gram4_left.bind (run row10526Orientation.signs 49 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40a840a620a3b7a2b5a6946084b3746483b043a043603280314380ba40b24032404296b374b07464837083926387438143b043a04380434380421093b440838043) = box10526_4_gram5_run32 :=
  run_from_eq row10526Orientation.signs 32 17 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40a840a620a3b7a2b5a6946084b3746483b043a043603280314380ba40b24032404296b374b07464837083926387438143b043a04380434380421093b440838043 box10526_4_gram5_run0_eq (box10526_4_gram5_run32_eq)

def box10526_4_gram5 : Tree 12 := .close 49 0x60426432603242b0b2403240b4204286b2a564a382a3b04382a042a04380a260ba40a840a620a3b7a2b5a6946084b3746483b043a043603280314380ba40b24032404296b374b07464837083926387438143b043a04380434380421093b440838043
private theorem box10526_4_gram5_checked : box10526_4_gram5.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box10526_4_gram5_run (by decide +kernel)

private def box10526_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram4_right.bind (run row10526Orientation.signs 32 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3506254a0534065a3a0435062534065a35062534065a35062a3b765a3ba40a3b7b043ba4053b7a687a6946084b374b07464838743b643b043a043804370434031))).map Grid.toRows)
private def box10526_4_gram6_run0 : Option (Grid 12) := box10526_4_gram6_run0Rows.map Grid.ofRows
private theorem box10526_4_gram6_run0_eq : (box10526_4_gram4_right.bind (run row10526Orientation.signs 32 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3506254a0534065a3a0435062534065a35062534065a35062a3b765a3ba40a3b7b043ba4053b7a687a6946084b374b07464838743b643b043a043804370434031)) = box10526_4_gram6_run0 := by decide +kernel

private def box10526_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram6_run0.bind (run row10526Orientation.signs 24 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3))).map Grid.toRows)
private def box10526_4_gram6_run32 : Option (Grid 12) := box10526_4_gram6_run32Rows.map Grid.ofRows
private theorem box10526_4_gram6_run32_eq : (box10526_4_gram6_run0.bind (run row10526Orientation.signs 24 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3)) = box10526_4_gram6_run32 := by decide +kernel

private theorem box10526_4_gram6_run : box10526_4_gram4_right.bind (run row10526Orientation.signs 56 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3506254a0534065a3a0435062534065a35062534065a35062a3b765a3ba40a3b7b043ba4053b7a687a6946084b374b07464838743b643b043a043804370434031) = box10526_4_gram6_run32 :=
  run_from_eq row10526Orientation.signs 32 24 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3506254a0534065a3a0435062534065a35062534065a35062a3b765a3ba40a3b7b043ba4053b7a687a6946084b374b07464838743b643b043a043804370434031 box10526_4_gram6_run0_eq (box10526_4_gram6_run32_eq)

def box10526_4_gram6 : Tree 12 := .close 56 0xa054a063a6535062605254b0534060b850b4b05465a354a3506254b0b4805340b0a550b465a354a35062534065a354a3506254a0534065a3a0435062534065a35062534065a35062a3b765a3ba40a3b7b043ba4053b7a687a6946084b374b07464838743b643b043a043804370434031
private theorem box10526_4_gram6_checked : box10526_4_gram6.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram6_run (by decide +kernel)

def box10526_4_gram4 : Tree 12 := .split 3 0x54a7ba94a974 3 4 (67726809698186) box10526_4_gram5 box10526_4_gram6
private theorem box10526_4_gram4_checked : box10526_4_gram4.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box10526_4_gram4_run box10526_4_gram4_left_eq box10526_4_gram4_right_eq box10526_4_gram5_checked box10526_4_gram6_checked

def box10526_4_gram2 : Tree 12 := .split 19 0x213032606084b374b18360324031438032606084b374a041403143806483a183814340314380 4 7 (-142672456584796) box10526_4_gram3 box10526_4_gram4
private theorem box10526_4_gram2_checked : box10526_4_gram2.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box10526_4_gram2_run box10526_4_gram2_left_eq box10526_4_gram2_right_eq box10526_4_gram3_checked box10526_4_gram4_checked

private def box10526_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram1_right.bind (run row10526Orientation.signs 32 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031))).map Grid.toRows)
private def box10526_4_gram7_run0 : Option (Grid 12) := box10526_4_gram7_run0Rows.map Grid.ofRows
private theorem box10526_4_gram7_run0_eq : (box10526_4_gram1_right.bind (run row10526Orientation.signs 32 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031)) = box10526_4_gram7_run0 := by decide +kernel

private def box10526_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram7_run0.bind (run row10526Orientation.signs 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480))).map Grid.toRows)
private def box10526_4_gram7_run32 : Option (Grid 12) := box10526_4_gram7_run32Rows.map Grid.ofRows
private theorem box10526_4_gram7_run32_eq : (box10526_4_gram7_run0.bind (run row10526Orientation.signs 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480)) = box10526_4_gram7_run32 := by decide +kernel

private theorem box10526_4_gram7_run : box10526_4_gram1_right.bind (run row10526Orientation.signs 53 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031) = box10526_4_gram7_run32 :=
  run_from_eq row10526Orientation.signs 32 21 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031 box10526_4_gram7_run0_eq (box10526_4_gram7_run32_eq)

def box10526_4_gram7 : Tree 12 := .close 53 0x432142804260643021306320321060b882964296219691b461848143b0438043b691b97198714031b480923061302130431060b8648791b471b490b493a46184a97487b3b483b183b0738743b6438143b04380437043603240313260743043106084b374704390414031
private theorem box10526_4_gram7_checked : box10526_4_gram7.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram7_run (by decide +kernel)

def box10526_4_gram1 : Tree 12 := .split 5 0xb073648775b4b3744371 3 4 (89990730561891) box10526_4_gram2 box10526_4_gram7
private theorem box10526_4_gram1_checked : box10526_4_gram1.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10526_4_gram1_run box10526_4_gram1_left_eq box10526_4_gram1_right_eq box10526_4_gram2_checked box10526_4_gram7_checked

private def box10526_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031431040314380431040314380431040314380))).map Grid.toRows)
private def box10526_4_gram8_run0 : Option (Grid 12) := box10526_4_gram8_run0Rows.map Grid.ofRows
private theorem box10526_4_gram8_run0_eq : (box10526_4_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031431040314380431040314380431040314380)) = box10526_4_gram8_run0 := by decide +kernel

private theorem box10526_4_gram8_run : box10526_4_gram0_right.bind (run row10526Orientation.signs 13 0x4031438043104031431040314380431040314380431040314380) = box10526_4_gram8_run0 :=
  box10526_4_gram8_run0_eq

private def box10526_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram8_run0 0 0 3 4 (91021476941440) false).map Grid.toRows)
private def box10526_4_gram8_left : Option (Grid 12) := box10526_4_gram8_leftRows.map Grid.ofRows
private theorem box10526_4_gram8_left_eq : splitChild? row10526Orientation.signs box10526_4_gram8_run0 0 0 3 4 (91021476941440) false = box10526_4_gram8_left := by decide +kernel

private def box10526_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram8_run0 0 0 3 4 (91021476941440) true).map Grid.toRows)
private def box10526_4_gram8_right : Option (Grid 12) := box10526_4_gram8_rightRows.map Grid.ofRows
private theorem box10526_4_gram8_right_eq : splitChild? row10526Orientation.signs box10526_4_gram8_run0 0 0 3 4 (91021476941440) true = box10526_4_gram8_right := by decide +kernel

private def box10526_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram8_left.bind (run row10526Orientation.signs 14 0xa1834031438076914031438076b9b384618460846483b64381434031))).map Grid.toRows)
private def box10526_4_gram9_run0 : Option (Grid 12) := box10526_4_gram9_run0Rows.map Grid.ofRows
private theorem box10526_4_gram9_run0_eq : (box10526_4_gram8_left.bind (run row10526Orientation.signs 14 0xa1834031438076914031438076b9b384618460846483b64381434031)) = box10526_4_gram9_run0 := by decide +kernel

private theorem box10526_4_gram9_run : box10526_4_gram8_left.bind (run row10526Orientation.signs 14 0xa1834031438076914031438076b9b384618460846483b64381434031) = box10526_4_gram9_run0 :=
  box10526_4_gram9_run0_eq

private def box10526_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram9_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box10526_4_gram9_left : Option (Grid 12) := box10526_4_gram9_leftRows.map Grid.ofRows
private theorem box10526_4_gram9_left_eq : splitChild? row10526Orientation.signs box10526_4_gram9_run0 0 0 4 7 (-64837470614227) false = box10526_4_gram9_left := by decide +kernel

private def box10526_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram9_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box10526_4_gram9_right : Option (Grid 12) := box10526_4_gram9_rightRows.map Grid.ofRows
private theorem box10526_4_gram9_right_eq : splitChild? row10526Orientation.signs box10526_4_gram9_run0 0 0 4 7 (-64837470614227) true = box10526_4_gram9_right := by decide +kernel

private theorem box10526_4_gram10_run : box10526_4_gram9_left.bind (run row10526Orientation.signs 0 0x0) = box10526_4_gram9_left :=
  run_from_zero row10526Orientation.signs 0 box10526_4_gram9_left

private def box10526_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram9_left 0 0 4 7 (-88303735957386) false).map Grid.toRows)
private def box10526_4_gram10_left : Option (Grid 12) := box10526_4_gram10_leftRows.map Grid.ofRows
private theorem box10526_4_gram10_left_eq : splitChild? row10526Orientation.signs box10526_4_gram9_left 0 0 4 7 (-88303735957386) false = box10526_4_gram10_left := by decide +kernel

private def box10526_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram9_left 0 0 4 7 (-88303735957386) true).map Grid.toRows)
private def box10526_4_gram10_right : Option (Grid 12) := box10526_4_gram10_rightRows.map Grid.ofRows
private theorem box10526_4_gram10_right_eq : splitChild? row10526Orientation.signs box10526_4_gram9_left 0 0 4 7 (-88303735957386) true = box10526_4_gram10_right := by decide +kernel

private def box10526_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram10_left.bind (run row10526Orientation.signs 10 0xb9a79376ba74b0737691a04175b491a4ba94a974))).map Grid.toRows)
private def box10526_4_gram11_run0 : Option (Grid 12) := box10526_4_gram11_run0Rows.map Grid.ofRows
private theorem box10526_4_gram11_run0_eq : (box10526_4_gram10_left.bind (run row10526Orientation.signs 10 0xb9a79376ba74b0737691a04175b491a4ba94a974)) = box10526_4_gram11_run0 := by decide +kernel

private theorem box10526_4_gram11_run : box10526_4_gram10_left.bind (run row10526Orientation.signs 10 0xb9a79376ba74b0737691a04175b491a4ba94a974) = box10526_4_gram11_run0 :=
  box10526_4_gram11_run0_eq

private def box10526_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram11_run0 0 0 3 4 (68133938857597) false).map Grid.toRows)
private def box10526_4_gram11_left : Option (Grid 12) := box10526_4_gram11_leftRows.map Grid.ofRows
private theorem box10526_4_gram11_left_eq : splitChild? row10526Orientation.signs box10526_4_gram11_run0 0 0 3 4 (68133938857597) false = box10526_4_gram11_left := by decide +kernel

private def box10526_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram11_run0 0 0 3 4 (68133938857597) true).map Grid.toRows)
private def box10526_4_gram11_right : Option (Grid 12) := box10526_4_gram11_rightRows.map Grid.ofRows
private theorem box10526_4_gram11_right_eq : splitChild? row10526Orientation.signs box10526_4_gram11_run0 0 0 3 4 (68133938857597) true = box10526_4_gram11_right := by decide +kernel

private def box10526_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram11_left.bind (run row10526Orientation.signs 32 0xb0a550b4b074507454a370435362506254a032406320a397429693766084937465a364739263a643b043a04376914380421053b7a39793a4a694b384618464834083814371438043))).map Grid.toRows)
private def box10526_4_gram12_run0 : Option (Grid 12) := box10526_4_gram12_run0Rows.map Grid.ofRows
private theorem box10526_4_gram12_run0_eq : (box10526_4_gram11_left.bind (run row10526Orientation.signs 32 0xb0a550b4b074507454a370435362506254a032406320a397429693766084937465a364739263a643b043a04376914380421053b7a39793a4a694b384618464834083814371438043)) = box10526_4_gram12_run0 := by decide +kernel

private def box10526_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram12_run0.bind (run row10526Orientation.signs 4 0xb0a550b4b0745074))).map Grid.toRows)
private def box10526_4_gram12_run32 : Option (Grid 12) := box10526_4_gram12_run32Rows.map Grid.ofRows
private theorem box10526_4_gram12_run32_eq : (box10526_4_gram12_run0.bind (run row10526Orientation.signs 4 0xb0a550b4b0745074)) = box10526_4_gram12_run32 := by decide +kernel

private theorem box10526_4_gram12_run : box10526_4_gram11_left.bind (run row10526Orientation.signs 36 0xb0a550b4b074507454a370435362506254a032406320a397429693766084937465a364739263a643b043a04376914380421053b7a39793a4a694b384618464834083814371438043) = box10526_4_gram12_run32 :=
  run_from_eq row10526Orientation.signs 32 4 0xb0a550b4b074507454a370435362506254a032406320a397429693766084937465a364739263a643b043a04376914380421053b7a39793a4a694b384618464834083814371438043 box10526_4_gram12_run0_eq (box10526_4_gram12_run32_eq)

def box10526_4_gram12 : Tree 12 := .close 36 0xb0a550b4b074507454a370435362506254a032406320a397429693766084937465a364739263a643b043a04376914380421053b7a39793a4a694b384618464834083814371438043
private theorem box10526_4_gram12_checked : box10526_4_gram12.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box10526_4_gram12_run (by decide +kernel)

private def box10526_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram11_right.bind (run row10526Orientation.signs 22 0x42102130769132606032326061306032326053a8b043604360323260a8406184b3746483a043804360434031))).map Grid.toRows)
private def box10526_4_gram13_run0 : Option (Grid 12) := box10526_4_gram13_run0Rows.map Grid.ofRows
private theorem box10526_4_gram13_run0_eq : (box10526_4_gram11_right.bind (run row10526Orientation.signs 22 0x42102130769132606032326061306032326053a8b043604360323260a8406184b3746483a043804360434031)) = box10526_4_gram13_run0 := by decide +kernel

private theorem box10526_4_gram13_run : box10526_4_gram11_right.bind (run row10526Orientation.signs 22 0x42102130769132606032326061306032326053a8b043604360323260a8406184b3746483a043804360434031) = box10526_4_gram13_run0 :=
  box10526_4_gram13_run0_eq

private def box10526_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram13_run0 0 0 4 7 (-100036868628965) false).map Grid.toRows)
private def box10526_4_gram13_left : Option (Grid 12) := box10526_4_gram13_leftRows.map Grid.ofRows
private theorem box10526_4_gram13_left_eq : splitChild? row10526Orientation.signs box10526_4_gram13_run0 0 0 4 7 (-100036868628965) false = box10526_4_gram13_left := by decide +kernel

private def box10526_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram13_run0 0 0 4 7 (-100036868628965) true).map Grid.toRows)
private def box10526_4_gram13_right : Option (Grid 12) := box10526_4_gram13_rightRows.map Grid.ofRows
private theorem box10526_4_gram13_right_eq : splitChild? row10526Orientation.signs box10526_4_gram13_run0 0 0 4 7 (-100036868628965) true = box10526_4_gram13_right := by decide +kernel

private def box10526_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram13_left.bind (run row10526Orientation.signs 32 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296b0a593a491a4ba9465a3a043506232409230a3b7b9a7a197429693a491a4ba9465a3b183a1439230a3b753b7b9a754a7a19775b493a490a4ba94a694ba74a974))).map Grid.toRows)
private def box10526_4_gram14_run0 : Option (Grid 12) := box10526_4_gram14_run0Rows.map Grid.ofRows
private theorem box10526_4_gram14_run0_eq : (box10526_4_gram13_left.bind (run row10526Orientation.signs 32 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296b0a593a491a4ba9465a3a043506232409230a3b7b9a7a197429693a491a4ba9465a3b183a1439230a3b753b7b9a754a7a19775b493a490a4ba94a694ba74a974)) = box10526_4_gram14_run0 := by decide +kernel

private def box10526_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram14_run0.bind (run row10526Orientation.signs 32 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296))).map Grid.toRows)
private def box10526_4_gram14_run32 : Option (Grid 12) := box10526_4_gram14_run32Rows.map Grid.ofRows
private theorem box10526_4_gram14_run32_eq : (box10526_4_gram14_run0.bind (run row10526Orientation.signs 32 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296)) = box10526_4_gram14_run32 := by decide +kernel

private def box10526_4_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram14_run32.bind (run row10526Orientation.signs 9 0x632060b832a6a2b5b0a550b4ba94a69464a3))).map Grid.toRows)
private def box10526_4_gram14_run64 : Option (Grid 12) := box10526_4_gram14_run64Rows.map Grid.ofRows
private theorem box10526_4_gram14_run64_eq : (box10526_4_gram14_run32.bind (run row10526Orientation.signs 9 0x632060b832a6a2b5b0a550b4ba94a69464a3)) = box10526_4_gram14_run64 := by decide +kernel

private theorem box10526_4_gram14_run : box10526_4_gram13_left.bind (run row10526Orientation.signs 73 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296b0a593a491a4ba9465a3a043506232409230a3b7b9a7a197429693a491a4ba9465a3b183a1439230a3b753b7b9a754a7a19775b493a490a4ba94a694ba74a974) = box10526_4_gram14_run64 :=
  run_from_eq row10526Orientation.signs 32 41 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296b0a593a491a4ba9465a3a043506232409230a3b7b9a7a197429693a491a4ba9465a3b183a1439230a3b753b7b9a754a7a19775b493a490a4ba94a694ba74a974 box10526_4_gram14_run0_eq (run_from_eq row10526Orientation.signs 32 9 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296 box10526_4_gram14_run32_eq (box10526_4_gram14_run64_eq))

def box10526_4_gram14 : Tree 12 := .close 73 0x632060b832a6a2b5b0a550b4ba94a69464a354a3a0435062a632b69154a0b4805340b240324061304210a3b7b9a74296a2b5b0a591a4ba9465a3a043506260325340b240324092302130a3b7b9a7a1974296b0a593a491a4ba9465a3a043506232409230a3b7b9a7a197429693a491a4ba9465a3b183a1439230a3b753b7b9a754a7a19775b493a490a4ba94a694ba74a974
private theorem box10526_4_gram14_checked : box10526_4_gram14.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10526_4_gram14_run (by decide +kernel)

private def box10526_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram13_right.bind (run row10526Orientation.signs 32 0xb2a7a2b5b2a5ba94a2637260b24032406320b9a7a39742969376ba94a69460849374926372636032769164706170926032607640b9a793a491a490a4ba74a974a374a174b074a074607471437043))).map Grid.toRows)
private def box10526_4_gram15_run0 : Option (Grid 12) := box10526_4_gram15_run0Rows.map Grid.ofRows
private theorem box10526_4_gram15_run0_eq : (box10526_4_gram13_right.bind (run row10526Orientation.signs 32 0xb2a7a2b5b2a5ba94a2637260b24032406320b9a7a39742969376ba94a69460849374926372636032769164706170926032607640b9a793a491a490a4ba74a974a374a174b074a074607471437043)) = box10526_4_gram15_run0 := by decide +kernel

private def box10526_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram15_run0.bind (run row10526Orientation.signs 7 0xb2a7a2b5b2a5ba94a2637260b240))).map Grid.toRows)
private def box10526_4_gram15_run32 : Option (Grid 12) := box10526_4_gram15_run32Rows.map Grid.ofRows
private theorem box10526_4_gram15_run32_eq : (box10526_4_gram15_run0.bind (run row10526Orientation.signs 7 0xb2a7a2b5b2a5ba94a2637260b240)) = box10526_4_gram15_run32 := by decide +kernel

private theorem box10526_4_gram15_run : box10526_4_gram13_right.bind (run row10526Orientation.signs 39 0xb2a7a2b5b2a5ba94a2637260b24032406320b9a7a39742969376ba94a69460849374926372636032769164706170926032607640b9a793a491a490a4ba74a974a374a174b074a074607471437043) = box10526_4_gram15_run32 :=
  run_from_eq row10526Orientation.signs 32 7 0xb2a7a2b5b2a5ba94a2637260b24032406320b9a7a39742969376ba94a69460849374926372636032769164706170926032607640b9a793a491a490a4ba74a974a374a174b074a074607471437043 box10526_4_gram15_run0_eq (box10526_4_gram15_run32_eq)

def box10526_4_gram15 : Tree 12 := .close 39 0xb2a7a2b5b2a5ba94a2637260b24032406320b9a7a39742969376ba94a69460849374926372636032769164706170926032607640b9a793a491a490a4ba74a974a374a174b074a074607471437043
private theorem box10526_4_gram15_checked : box10526_4_gram15.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram15_run (by decide +kernel)

def box10526_4_gram13 : Tree 12 := .split 22 0x42102130769132606032326061306032326053a8b043604360323260a8406184b3746483a043804360434031 4 7 (-100036868628965) box10526_4_gram14 box10526_4_gram15
private theorem box10526_4_gram13_checked : box10526_4_gram13.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box10526_4_gram13_run box10526_4_gram13_left_eq box10526_4_gram13_right_eq box10526_4_gram14_checked box10526_4_gram15_checked

def box10526_4_gram11 : Tree 12 := .split 10 0xb9a79376ba74b0737691a04175b491a4ba94a974 3 4 (68133938857597) box10526_4_gram12 box10526_4_gram13
private theorem box10526_4_gram11_checked : box10526_4_gram11.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box10526_4_gram11_run box10526_4_gram11_left_eq box10526_4_gram11_right_eq box10526_4_gram12_checked box10526_4_gram13_checked

private def box10526_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram10_right.bind (run row10526Orientation.signs 22 0x60323260617460746032769164706170326076916170704370b4b043ba74b073926391a4ba94a974b374a174))).map Grid.toRows)
private def box10526_4_gram16_run0 : Option (Grid 12) := box10526_4_gram16_run0Rows.map Grid.ofRows
private theorem box10526_4_gram16_run0_eq : (box10526_4_gram10_right.bind (run row10526Orientation.signs 22 0x60323260617460746032769164706170326076916170704370b4b043ba74b073926391a4ba94a974b374a174)) = box10526_4_gram16_run0 := by decide +kernel

private theorem box10526_4_gram16_run : box10526_4_gram10_right.bind (run row10526Orientation.signs 22 0x60323260617460746032769164706170326076916170704370b4b043ba74b073926391a4ba94a974b374a174) = box10526_4_gram16_run0 :=
  box10526_4_gram16_run0_eq

private def box10526_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram16_run0 0 0 3 4 (68133938857597) false).map Grid.toRows)
private def box10526_4_gram16_left : Option (Grid 12) := box10526_4_gram16_leftRows.map Grid.ofRows
private theorem box10526_4_gram16_left_eq : splitChild? row10526Orientation.signs box10526_4_gram16_run0 0 0 3 4 (68133938857597) false = box10526_4_gram16_left := by decide +kernel

private def box10526_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_4_gram16_run0 0 0 3 4 (68133938857597) true).map Grid.toRows)
private def box10526_4_gram16_right : Option (Grid 12) := box10526_4_gram16_rightRows.map Grid.ofRows
private theorem box10526_4_gram16_right_eq : splitChild? row10526Orientation.signs box10526_4_gram16_run0 0 0 3 4 (68133938857597) true = box10526_4_gram16_right := by decide +kernel

private def box10526_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram16_left.bind (run row10526Orientation.signs 2 0x76437691))).map Grid.toRows)
private def box10526_4_gram17_run0 : Option (Grid 12) := box10526_4_gram17_run0Rows.map Grid.ofRows
private theorem box10526_4_gram17_run0_eq : (box10526_4_gram16_left.bind (run row10526Orientation.signs 2 0x76437691)) = box10526_4_gram17_run0 := by decide +kernel

private theorem box10526_4_gram17_run : box10526_4_gram16_left.bind (run row10526Orientation.signs 2 0x76437691) = box10526_4_gram17_run0 :=
  box10526_4_gram17_run0_eq

def box10526_4_gram17 : Tree 12 := .close 2 0x76437691
private theorem box10526_4_gram17_checked : box10526_4_gram17.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box10526_4_gram17_run (by decide +kernel)

private def box10526_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram16_right.bind (run row10526Orientation.signs 24 0xb2a7a2b5b2a5b274a263726342637643423132602130632042104296a694a37460746473704360327691403161703260))).map Grid.toRows)
private def box10526_4_gram18_run0 : Option (Grid 12) := box10526_4_gram18_run0Rows.map Grid.ofRows
private theorem box10526_4_gram18_run0_eq : (box10526_4_gram16_right.bind (run row10526Orientation.signs 24 0xb2a7a2b5b2a5b274a263726342637643423132602130632042104296a694a37460746473704360327691403161703260)) = box10526_4_gram18_run0 := by decide +kernel

private theorem box10526_4_gram18_run : box10526_4_gram16_right.bind (run row10526Orientation.signs 24 0xb2a7a2b5b2a5b274a263726342637643423132602130632042104296a694a37460746473704360327691403161703260) = box10526_4_gram18_run0 :=
  box10526_4_gram18_run0_eq

def box10526_4_gram18 : Tree 12 := .close 24 0xb2a7a2b5b2a5b274a263726342637643423132602130632042104296a694a37460746473704360327691403161703260
private theorem box10526_4_gram18_checked : box10526_4_gram18.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram18_run (by decide +kernel)

def box10526_4_gram16 : Tree 12 := .split 22 0x60323260617460746032769164706170326076916170704370b4b043ba74b073926391a4ba94a974b374a174 3 4 (68133938857597) box10526_4_gram17 box10526_4_gram18
private theorem box10526_4_gram16_checked : box10526_4_gram16.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box10526_4_gram16_run box10526_4_gram16_left_eq box10526_4_gram16_right_eq box10526_4_gram17_checked box10526_4_gram18_checked

def box10526_4_gram10 : Tree 12 := .split 0 0x0 4 7 (-88303735957386) box10526_4_gram11 box10526_4_gram16
private theorem box10526_4_gram10_checked : box10526_4_gram10.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box10526_4_gram10_run box10526_4_gram10_left_eq box10526_4_gram10_right_eq box10526_4_gram11_checked box10526_4_gram16_checked

private def box10526_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram9_right.bind (run row10526Orientation.signs 14 0x76407630643074a943b8639793a4a974b37460746073706376437043))).map Grid.toRows)
private def box10526_4_gram19_run0 : Option (Grid 12) := box10526_4_gram19_run0Rows.map Grid.ofRows
private theorem box10526_4_gram19_run0_eq : (box10526_4_gram9_right.bind (run row10526Orientation.signs 14 0x76407630643074a943b8639793a4a974b37460746073706376437043)) = box10526_4_gram19_run0 := by decide +kernel

private theorem box10526_4_gram19_run : box10526_4_gram9_right.bind (run row10526Orientation.signs 14 0x76407630643074a943b8639793a4a974b37460746073706376437043) = box10526_4_gram19_run0 :=
  box10526_4_gram19_run0_eq

def box10526_4_gram19 : Tree 12 := .close 14 0x76407630643074a943b8639793a4a974b37460746073706376437043
private theorem box10526_4_gram19_checked : box10526_4_gram19.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram19_run (by decide +kernel)

def box10526_4_gram9 : Tree 12 := .split 14 0xa1834031438076914031438076b9b384618460846483b64381434031 4 7 (-64837470614227) box10526_4_gram10 box10526_4_gram19
private theorem box10526_4_gram9_checked : box10526_4_gram9.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box10526_4_gram9_run box10526_4_gram9_left_eq box10526_4_gram9_right_eq box10526_4_gram10_checked box10526_4_gram19_checked

private def box10526_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram8_right.bind (run row10526Orientation.signs 32 0x608480436032403164803260643063204310608480436032643140313240613043106184608464838143804360324231403132402130431042314031324021304310421040313260431042a3604340314310))).map Grid.toRows)
private def box10526_4_gram20_run0 : Option (Grid 12) := box10526_4_gram20_run0Rows.map Grid.ofRows
private theorem box10526_4_gram20_run0_eq : (box10526_4_gram8_right.bind (run row10526Orientation.signs 32 0x608480436032403164803260643063204310608480436032643140313240613043106184608464838143804360324231403132402130431042314031324021304310421040313260431042a3604340314310)) = box10526_4_gram20_run0 := by decide +kernel

private def box10526_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_4_gram20_run0.bind (run row10526Orientation.signs 9 0x608480436032403164803260643063204310))).map Grid.toRows)
private def box10526_4_gram20_run32 : Option (Grid 12) := box10526_4_gram20_run32Rows.map Grid.ofRows
private theorem box10526_4_gram20_run32_eq : (box10526_4_gram20_run0.bind (run row10526Orientation.signs 9 0x608480436032403164803260643063204310)) = box10526_4_gram20_run32 := by decide +kernel

private theorem box10526_4_gram20_run : box10526_4_gram8_right.bind (run row10526Orientation.signs 41 0x608480436032403164803260643063204310608480436032643140313240613043106184608464838143804360324231403132402130431042314031324021304310421040313260431042a3604340314310) = box10526_4_gram20_run32 :=
  run_from_eq row10526Orientation.signs 32 9 0x608480436032403164803260643063204310608480436032643140313240613043106184608464838143804360324231403132402130431042314031324021304310421040313260431042a3604340314310 box10526_4_gram20_run0_eq (box10526_4_gram20_run32_eq)

def box10526_4_gram20 : Tree 12 := .close 41 0x608480436032403164803260643063204310608480436032643140313240613043106184608464838143804360324231403132402130431042314031324021304310421040313260431042a3604340314310
private theorem box10526_4_gram20_checked : box10526_4_gram20.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box10526_4_gram20_run (by decide +kernel)

def box10526_4_gram8 : Tree 12 := .split 13 0x4031438043104031431040314380431040314380431040314380 3 4 (91021476941440) box10526_4_gram9 box10526_4_gram20
private theorem box10526_4_gram8_checked : box10526_4_gram8.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10526_4_gram8_run box10526_4_gram8_left_eq box10526_4_gram8_right_eq box10526_4_gram9_checked box10526_4_gram20_checked

def box10526_4_gram0 : Tree 12 := .split 4 0x21306032326053a8 4 7 (-111770001300544) box10526_4_gram1 box10526_4_gram8
private theorem box10526_4_gram0_checked : box10526_4_gram0.checkToFrom row10526Orientation.signs (fun _ => false) box10526_4_start = true :=
  Tree.checkToFrom_split_eq box10526_4_gram0_run box10526_4_gram0_left_eq box10526_4_gram0_right_eq box10526_4_gram1_checked box10526_4_gram8_checked

def box10526_4 : CoherenceTree 12 := .box box10526_4_gram0

theorem box10526_4_checked : box10526_4.withAngles row10526Pattern row10526Orientation.signs row10526Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10526Pattern) (s := row10526Orientation.signs) (cuts := row10526Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10526_4_gram0)
    box10526_4_start_eq box10526_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
