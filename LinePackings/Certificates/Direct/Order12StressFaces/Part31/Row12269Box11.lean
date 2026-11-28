module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12269_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box12269_11_start : Option (Grid 12) := box12269_11_startRows.map Grid.ofRows
private theorem box12269_11_start_eq : (some (angleStart row12269Pattern row12269Cuts (207851678114774, 208221114021707))) = box12269_11_start := by decide +kernel

private def box12269_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_start.bind (run row12269Orientation.signs 2 0x3210b1a4))).map Grid.toRows)
private def box12269_11_gram0_run0 : Option (Grid 12) := box12269_11_gram0_run0Rows.map Grid.ofRows
private theorem box12269_11_gram0_run0_eq : (box12269_11_start.bind (run row12269Orientation.signs 2 0x3210b1a4)) = box12269_11_gram0_run0 := by decide +kernel

private theorem box12269_11_gram0_run : box12269_11_start.bind (run row12269Orientation.signs 2 0x3210b1a4) = box12269_11_gram0_run0 :=
  box12269_11_gram0_run0_eq

private def box12269_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_run0 0 0 3 6 (116858542213402) false).map Grid.toRows)
private def box12269_11_gram0_left : Option (Grid 12) := box12269_11_gram0_leftRows.map Grid.ofRows
private theorem box12269_11_gram0_left_eq : splitChild? row12269Orientation.signs box12269_11_gram0_run0 0 0 3 6 (116858542213402) false = box12269_11_gram0_left := by decide +kernel

private def box12269_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_run0 0 0 3 6 (116858542213402) true).map Grid.toRows)
private def box12269_11_gram0_right : Option (Grid 12) := box12269_11_gram0_rightRows.map Grid.ofRows
private theorem box12269_11_gram0_right_eq : splitChild? row12269Orientation.signs box12269_11_gram0_run0 0 0 3 6 (116858542213402) true = box12269_11_gram0_right := by decide +kernel

private theorem box12269_11_gram1_run : box12269_11_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram0_left

private def box12269_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_left 0 0 2 3 (89969325270949) false).map Grid.toRows)
private def box12269_11_gram1_left : Option (Grid 12) := box12269_11_gram1_leftRows.map Grid.ofRows
private theorem box12269_11_gram1_left_eq : splitChild? row12269Orientation.signs box12269_11_gram0_left 0 0 2 3 (89969325270949) false = box12269_11_gram1_left := by decide +kernel

private def box12269_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_left 0 0 2 3 (89969325270949) true).map Grid.toRows)
private def box12269_11_gram1_right : Option (Grid 12) := box12269_11_gram1_rightRows.map Grid.ofRows
private theorem box12269_11_gram1_right_eq : splitChild? row12269Orientation.signs box12269_11_gram0_left 0 0 2 3 (89969325270949) true = box12269_11_gram1_right := by decide +kernel

private theorem box12269_11_gram2_run : box12269_11_gram1_left.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram1_left :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram1_left

private def box12269_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram1_left 0 0 2 8 (-89969324970445) false).map Grid.toRows)
private def box12269_11_gram2_left : Option (Grid 12) := box12269_11_gram2_leftRows.map Grid.ofRows
private theorem box12269_11_gram2_left_eq : splitChild? row12269Orientation.signs box12269_11_gram1_left 0 0 2 8 (-89969324970445) false = box12269_11_gram2_left := by decide +kernel

private def box12269_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram1_left 0 0 2 8 (-89969324970445) true).map Grid.toRows)
private def box12269_11_gram2_right : Option (Grid 12) := box12269_11_gram2_rightRows.map Grid.ofRows
private theorem box12269_11_gram2_right_eq : splitChild? row12269Orientation.signs box12269_11_gram1_left 0 0 2 8 (-89969324970445) true = box12269_11_gram2_right := by decide +kernel

private def box12269_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram2_left.bind (run row12269Orientation.signs 13 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285))).map Grid.toRows)
private def box12269_11_gram3_run0 : Option (Grid 12) := box12269_11_gram3_run0Rows.map Grid.ofRows
private theorem box12269_11_gram3_run0_eq : (box12269_11_gram2_left.bind (run row12269Orientation.signs 13 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285)) = box12269_11_gram3_run0 := by decide +kernel

private theorem box12269_11_gram3_run : box12269_11_gram2_left.bind (run row12269Orientation.signs 13 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285) = box12269_11_gram3_run0 :=
  box12269_11_gram3_run0_eq

private def box12269_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram3_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box12269_11_gram3_left : Option (Grid 12) := box12269_11_gram3_leftRows.map Grid.ofRows
private theorem box12269_11_gram3_left_eq : splitChild? row12269Orientation.signs box12269_11_gram3_run0 0 0 3 6 (71177256309250) false = box12269_11_gram3_left := by decide +kernel

private def box12269_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram3_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box12269_11_gram3_right : Option (Grid 12) := box12269_11_gram3_rightRows.map Grid.ofRows
private theorem box12269_11_gram3_right_eq : splitChild? row12269Orientation.signs box12269_11_gram3_run0 0 0 3 6 (71177256309250) true = box12269_11_gram3_right := by decide +kernel

private def box12269_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram3_left.bind (run row12269Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12269_11_gram4_run0 : Option (Grid 12) := box12269_11_gram4_run0Rows.map Grid.ofRows
private theorem box12269_11_gram4_run0_eq : (box12269_11_gram3_left.bind (run row12269Orientation.signs 1 0x6173)) = box12269_11_gram4_run0 := by decide +kernel

private theorem box12269_11_gram4_run : box12269_11_gram3_left.bind (run row12269Orientation.signs 1 0x6173) = box12269_11_gram4_run0 :=
  box12269_11_gram4_run0_eq

private def box12269_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram4_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12269_11_gram4_left : Option (Grid 12) := box12269_11_gram4_leftRows.map Grid.ofRows
private theorem box12269_11_gram4_left_eq : splitChild? row12269Orientation.signs box12269_11_gram4_run0 0 0 2 3 (57732647838023) false = box12269_11_gram4_left := by decide +kernel

private def box12269_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram4_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12269_11_gram4_right : Option (Grid 12) := box12269_11_gram4_rightRows.map Grid.ofRows
private theorem box12269_11_gram4_right_eq : splitChild? row12269Orientation.signs box12269_11_gram4_run0 0 0 2 3 (57732647838023) true = box12269_11_gram4_right := by decide +kernel

private def box12269_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_11_gram5_run0 : Option (Grid 12) := box12269_11_gram5_run0Rows.map Grid.ofRows
private theorem box12269_11_gram5_run0_eq : (box12269_11_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_11_gram5_run0 := by decide +kernel

private theorem box12269_11_gram5_run : box12269_11_gram4_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_11_gram5_run0 :=
  box12269_11_gram5_run0_eq

def box12269_11_gram5 : Tree 12 := .close 3 0x865286326532
private theorem box12269_11_gram5_checked : box12269_11_gram5.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram5_run (by decide +kernel)

private def box12269_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram4_right.bind (run row12269Orientation.signs 6 0xb132a671b382653261322130))).map Grid.toRows)
private def box12269_11_gram6_run0 : Option (Grid 12) := box12269_11_gram6_run0Rows.map Grid.ofRows
private theorem box12269_11_gram6_run0_eq : (box12269_11_gram4_right.bind (run row12269Orientation.signs 6 0xb132a671b382653261322130)) = box12269_11_gram6_run0 := by decide +kernel

private theorem box12269_11_gram6_run : box12269_11_gram4_right.bind (run row12269Orientation.signs 6 0xb132a671b382653261322130) = box12269_11_gram6_run0 :=
  box12269_11_gram6_run0_eq

private def box12269_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram6_run0 0 0 3 6 (48336613357174) false).map Grid.toRows)
private def box12269_11_gram6_left : Option (Grid 12) := box12269_11_gram6_leftRows.map Grid.ofRows
private theorem box12269_11_gram6_left_eq : splitChild? row12269Orientation.signs box12269_11_gram6_run0 0 0 3 6 (48336613357174) false = box12269_11_gram6_left := by decide +kernel

private def box12269_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram6_run0 0 0 3 6 (48336613357174) true).map Grid.toRows)
private def box12269_11_gram6_right : Option (Grid 12) := box12269_11_gram6_rightRows.map Grid.ofRows
private theorem box12269_11_gram6_right_eq : splitChild? row12269Orientation.signs box12269_11_gram6_run0 0 0 3 6 (48336613357174) true = box12269_11_gram6_right := by decide +kernel

private def box12269_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram6_left.bind (run row12269Orientation.signs 9 0xb132b1525132a67151207263506361326032))).map Grid.toRows)
private def box12269_11_gram7_run0 : Option (Grid 12) := box12269_11_gram7_run0Rows.map Grid.ofRows
private theorem box12269_11_gram7_run0_eq : (box12269_11_gram6_left.bind (run row12269Orientation.signs 9 0xb132b1525132a67151207263506361326032)) = box12269_11_gram7_run0 := by decide +kernel

private theorem box12269_11_gram7_run : box12269_11_gram6_left.bind (run row12269Orientation.signs 9 0xb132b1525132a67151207263506361326032) = box12269_11_gram7_run0 :=
  box12269_11_gram7_run0_eq

private def box12269_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram7_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box12269_11_gram7_left : Option (Grid 12) := box12269_11_gram7_leftRows.map Grid.ofRows
private theorem box12269_11_gram7_left_eq : splitChild? row12269Orientation.signs box12269_11_gram7_run0 0 0 2 3 (73850986554486) false = box12269_11_gram7_left := by decide +kernel

private def box12269_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram7_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box12269_11_gram7_right : Option (Grid 12) := box12269_11_gram7_rightRows.map Grid.ofRows
private theorem box12269_11_gram7_right_eq : splitChild? row12269Orientation.signs box12269_11_gram7_run0 0 0 2 3 (73850986554486) true = box12269_11_gram7_right := by decide +kernel

private def box12269_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram7_left.bind (run row12269Orientation.signs 16 0xb3a7a3b6b632a671b721b6a7b38263826182b65286526532b1328132b7212130))).map Grid.toRows)
private def box12269_11_gram8_run0 : Option (Grid 12) := box12269_11_gram8_run0Rows.map Grid.ofRows
private theorem box12269_11_gram8_run0_eq : (box12269_11_gram7_left.bind (run row12269Orientation.signs 16 0xb3a7a3b6b632a671b721b6a7b38263826182b65286526532b1328132b7212130)) = box12269_11_gram8_run0 := by decide +kernel

private theorem box12269_11_gram8_run : box12269_11_gram7_left.bind (run row12269Orientation.signs 16 0xb3a7a3b6b632a671b721b6a7b38263826182b65286526532b1328132b7212130) = box12269_11_gram8_run0 :=
  box12269_11_gram8_run0_eq

def box12269_11_gram8 : Tree 12 := .close 16 0xb3a7a3b6b632a671b721b6a7b38263826182b65286526532b1328132b7212130
private theorem box12269_11_gram8_checked : box12269_11_gram8.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram8_run (by decide +kernel)

private def box12269_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram7_right.bind (run row12269Orientation.signs 29 0xa3b2a362a276a2b3b382b362a671a271b321a321b6a7a194a1b2b18291828132b721a276b1528152b1325132a67192767263b382538261322130))).map Grid.toRows)
private def box12269_11_gram9_run0 : Option (Grid 12) := box12269_11_gram9_run0Rows.map Grid.ofRows
private theorem box12269_11_gram9_run0_eq : (box12269_11_gram7_right.bind (run row12269Orientation.signs 29 0xa3b2a362a276a2b3b382b362a671a271b321a321b6a7a194a1b2b18291828132b721a276b1528152b1325132a67192767263b382538261322130)) = box12269_11_gram9_run0 := by decide +kernel

private theorem box12269_11_gram9_run : box12269_11_gram7_right.bind (run row12269Orientation.signs 29 0xa3b2a362a276a2b3b382b362a671a271b321a321b6a7a194a1b2b18291828132b721a276b1528152b1325132a67192767263b382538261322130) = box12269_11_gram9_run0 :=
  box12269_11_gram9_run0_eq

def box12269_11_gram9 : Tree 12 := .close 29 0xa3b2a362a276a2b3b382b362a671a271b321a321b6a7a194a1b2b18291828132b721a276b1528152b1325132a67192767263b382538261322130
private theorem box12269_11_gram9_checked : box12269_11_gram9.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram9_run (by decide +kernel)

def box12269_11_gram7 : Tree 12 := .split 9 0xb132b1525132a67151207263506361326032 2 3 (73850986554486) box12269_11_gram8 box12269_11_gram9
private theorem box12269_11_gram7_checked : box12269_11_gram7.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram7_run box12269_11_gram7_left_eq box12269_11_gram7_right_eq box12269_11_gram8_checked box12269_11_gram9_checked

private def box12269_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram6_right.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b182b1525132a671b7215120a276b183726381635063b652653261326032))).map Grid.toRows)
private def box12269_11_gram10_run0 : Option (Grid 12) := box12269_11_gram10_run0Rows.map Grid.ofRows
private theorem box12269_11_gram10_run0_eq : (box12269_11_gram6_right.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b182b1525132a671b7215120a276b183726381635063b652653261326032)) = box12269_11_gram10_run0 := by decide +kernel

private def box12269_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram10_run0.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721))).map Grid.toRows)
private def box12269_11_gram10_run32 : Option (Grid 12) := box12269_11_gram10_run32Rows.map Grid.ofRows
private theorem box12269_11_gram10_run32_eq : (box12269_11_gram10_run0.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721)) = box12269_11_gram10_run32 := by decide +kernel

private def box12269_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram10_run32.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671))).map Grid.toRows)
private def box12269_11_gram10_run64 : Option (Grid 12) := box12269_11_gram10_run64Rows.map Grid.ofRows
private theorem box12269_11_gram10_run64_eq : (box12269_11_gram10_run32.bind (run row12269Orientation.signs 32 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671)) = box12269_11_gram10_run64 := by decide +kernel

private def box12269_11_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram10_run64.bind (run row12269Orientation.signs 18 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b2))).map Grid.toRows)
private def box12269_11_gram10_run96 : Option (Grid 12) := box12269_11_gram10_run96Rows.map Grid.ofRows
private theorem box12269_11_gram10_run96_eq : (box12269_11_gram10_run64.bind (run row12269Orientation.signs 18 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b2)) = box12269_11_gram10_run96 := by decide +kernel

private theorem box12269_11_gram10_run : box12269_11_gram6_right.bind (run row12269Orientation.signs 114 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b182b1525132a671b7215120a276b183726381635063b652653261326032) = box12269_11_gram10_run96 :=
  run_from_eq row12269Orientation.signs 32 82 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b182b1525132a671b7215120a276b183726381635063b652653261326032 box12269_11_gram10_run0_eq (run_from_eq row12269Orientation.signs 32 50 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721 box12269_11_gram10_run32_eq (run_from_eq row12269Orientation.signs 32 18 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671 box12269_11_gram10_run64_eq (box12269_11_gram10_run96_eq)))

def box12269_11_gram10 : Tree 12 := .close 114 0xa142a2b142b1b4a14291a2719261213032b861984296928691a4a194b18386b2a1b291b281b261b2b172b3628652b1526532b1327132513292b172b1a271213064b932b8b6a792b6a276a1947263a1b291b25382b362b652b1526532b132513292b1a671b721213032b8b6a7a2767263a1b25382b362b1326132a671b721213032b8b6a7a2767263a1b2b362b1326132a671b721213032b8b6a7a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b362b132a671b721b6a7a276a1b2b182b1525132a671b7215120a276b183726381635063b652653261326032
private theorem box12269_11_gram10_checked : box12269_11_gram10.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram10_run (by decide +kernel)

def box12269_11_gram6 : Tree 12 := .split 6 0xb132a671b382653261322130 3 6 (48336613357174) box12269_11_gram7 box12269_11_gram10
private theorem box12269_11_gram6_checked : box12269_11_gram6.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram6_run box12269_11_gram6_left_eq box12269_11_gram6_right_eq box12269_11_gram7_checked box12269_11_gram10_checked

def box12269_11_gram4 : Tree 12 := .split 1 0x6173 2 3 (57732647838023) box12269_11_gram5 box12269_11_gram6
private theorem box12269_11_gram4_checked : box12269_11_gram4.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram4_run box12269_11_gram4_left_eq box12269_11_gram4_right_eq box12269_11_gram5_checked box12269_11_gram6_checked

private def box12269_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram3_right.bind (run row12269Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12269_11_gram11_run0 : Option (Grid 12) := box12269_11_gram11_run0Rows.map Grid.ofRows
private theorem box12269_11_gram11_run0_eq : (box12269_11_gram3_right.bind (run row12269Orientation.signs 2 0x65828632)) = box12269_11_gram11_run0 := by decide +kernel

private theorem box12269_11_gram11_run : box12269_11_gram3_right.bind (run row12269Orientation.signs 2 0x65828632) = box12269_11_gram11_run0 :=
  box12269_11_gram11_run0_eq

private def box12269_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram11_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12269_11_gram11_left : Option (Grid 12) := box12269_11_gram11_leftRows.map Grid.ofRows
private theorem box12269_11_gram11_left_eq : splitChild? row12269Orientation.signs box12269_11_gram11_run0 0 0 2 3 (57732647838023) false = box12269_11_gram11_left := by decide +kernel

private def box12269_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram11_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12269_11_gram11_right : Option (Grid 12) := box12269_11_gram11_rightRows.map Grid.ofRows
private theorem box12269_11_gram11_right_eq : splitChild? row12269Orientation.signs box12269_11_gram11_run0 0 0 2 3 (57732647838023) true = box12269_11_gram11_right := by decide +kernel

private def box12269_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram11_left.bind (run row12269Orientation.signs 5 0x60828652863265326032))).map Grid.toRows)
private def box12269_11_gram12_run0 : Option (Grid 12) := box12269_11_gram12_run0Rows.map Grid.ofRows
private theorem box12269_11_gram12_run0_eq : (box12269_11_gram11_left.bind (run row12269Orientation.signs 5 0x60828652863265326032)) = box12269_11_gram12_run0 := by decide +kernel

private theorem box12269_11_gram12_run : box12269_11_gram11_left.bind (run row12269Orientation.signs 5 0x60828652863265326032) = box12269_11_gram12_run0 :=
  box12269_11_gram12_run0_eq

def box12269_11_gram12 : Tree 12 := .close 5 0x60828652863265326032
private theorem box12269_11_gram12_checked : box12269_11_gram12.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram12_run (by decide +kernel)

private def box12269_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram11_right.bind (run row12269Orientation.signs 14 0xb721b132b120b082b052b386726350636082b6528652653260322130))).map Grid.toRows)
private def box12269_11_gram13_run0 : Option (Grid 12) := box12269_11_gram13_run0Rows.map Grid.ofRows
private theorem box12269_11_gram13_run0_eq : (box12269_11_gram11_right.bind (run row12269Orientation.signs 14 0xb721b132b120b082b052b386726350636082b6528652653260322130)) = box12269_11_gram13_run0 := by decide +kernel

private theorem box12269_11_gram13_run : box12269_11_gram11_right.bind (run row12269Orientation.signs 14 0xb721b132b120b082b052b386726350636082b6528652653260322130) = box12269_11_gram13_run0 :=
  box12269_11_gram13_run0_eq

private def box12269_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram13_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box12269_11_gram13_left : Option (Grid 12) := box12269_11_gram13_leftRows.map Grid.ofRows
private theorem box12269_11_gram13_left_eq : splitChild? row12269Orientation.signs box12269_11_gram13_run0 0 0 3 6 (94017899261326) false = box12269_11_gram13_left := by decide +kernel

private def box12269_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram13_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box12269_11_gram13_right : Option (Grid 12) := box12269_11_gram13_rightRows.map Grid.ofRows
private theorem box12269_11_gram13_right_eq : splitChild? row12269Orientation.signs box12269_11_gram13_run0 0 0 3 6 (94017899261326) true = box12269_11_gram13_right := by decide +kernel

private def box12269_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram13_left.bind (run row12269Orientation.signs 9 0x21b3b372b172b362b721b6a77263a6716130))).map Grid.toRows)
private def box12269_11_gram14_run0 : Option (Grid 12) := box12269_11_gram14_run0Rows.map Grid.ofRows
private theorem box12269_11_gram14_run0_eq : (box12269_11_gram13_left.bind (run row12269Orientation.signs 9 0x21b3b372b172b362b721b6a77263a6716130)) = box12269_11_gram14_run0 := by decide +kernel

private theorem box12269_11_gram14_run : box12269_11_gram13_left.bind (run row12269Orientation.signs 9 0x21b3b372b172b362b721b6a77263a6716130) = box12269_11_gram14_run0 :=
  box12269_11_gram14_run0_eq

def box12269_11_gram14 : Tree 12 := .close 9 0x21b3b372b172b362b721b6a77263a6716130
private theorem box12269_11_gram14_checked : box12269_11_gram14.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram14_run (by decide +kernel)

private def box12269_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram13_right.bind (run row12269Orientation.signs 14 0xb062b670b720b07672637063b682b08260828062b652863265326032))).map Grid.toRows)
private def box12269_11_gram15_run0 : Option (Grid 12) := box12269_11_gram15_run0Rows.map Grid.ofRows
private theorem box12269_11_gram15_run0_eq : (box12269_11_gram13_right.bind (run row12269Orientation.signs 14 0xb062b670b720b07672637063b682b08260828062b652863265326032)) = box12269_11_gram15_run0 := by decide +kernel

private theorem box12269_11_gram15_run : box12269_11_gram13_right.bind (run row12269Orientation.signs 14 0xb062b670b720b07672637063b682b08260828062b652863265326032) = box12269_11_gram15_run0 :=
  box12269_11_gram15_run0_eq

def box12269_11_gram15 : Tree 12 := .close 14 0xb062b670b720b07672637063b682b08260828062b652863265326032
private theorem box12269_11_gram15_checked : box12269_11_gram15.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram15_run (by decide +kernel)

def box12269_11_gram13 : Tree 12 := .split 14 0xb721b132b120b082b052b386726350636082b6528652653260322130 3 6 (94017899261326) box12269_11_gram14 box12269_11_gram15
private theorem box12269_11_gram13_checked : box12269_11_gram13.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram13_run box12269_11_gram13_left_eq box12269_11_gram13_right_eq box12269_11_gram14_checked box12269_11_gram15_checked

def box12269_11_gram11 : Tree 12 := .split 2 0x65828632 2 3 (57732647838023) box12269_11_gram12 box12269_11_gram13
private theorem box12269_11_gram11_checked : box12269_11_gram11.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram11_run box12269_11_gram11_left_eq box12269_11_gram11_right_eq box12269_11_gram12_checked box12269_11_gram13_checked

def box12269_11_gram3 : Tree 12 := .split 13 0xa2b582b5b28582b5b28582b5b28582b5b28582b5b28582b5b285 3 6 (71177256309250) box12269_11_gram4 box12269_11_gram11
private theorem box12269_11_gram3_checked : box12269_11_gram3.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram3_run box12269_11_gram3_left_eq box12269_11_gram3_right_eq box12269_11_gram4_checked box12269_11_gram11_checked

private theorem box12269_11_gram16_run : box12269_11_gram2_right.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram2_right :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram2_right

private def box12269_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram2_right 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box12269_11_gram16_left : Option (Grid 12) := box12269_11_gram16_leftRows.map Grid.ofRows
private theorem box12269_11_gram16_left_eq : splitChild? row12269Orientation.signs box12269_11_gram2_right 0 0 3 6 (71177256309250) false = box12269_11_gram16_left := by decide +kernel

private def box12269_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram2_right 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box12269_11_gram16_right : Option (Grid 12) := box12269_11_gram16_rightRows.map Grid.ofRows
private theorem box12269_11_gram16_right_eq : splitChild? row12269Orientation.signs box12269_11_gram2_right 0 0 3 6 (71177256309250) true = box12269_11_gram16_right := by decide +kernel

private theorem box12269_11_gram17_run : box12269_11_gram16_left.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram16_left :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram16_left

private def box12269_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram16_left 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12269_11_gram17_left : Option (Grid 12) := box12269_11_gram17_leftRows.map Grid.ofRows
private theorem box12269_11_gram17_left_eq : splitChild? row12269Orientation.signs box12269_11_gram16_left 0 0 2 3 (57732647838023) false = box12269_11_gram17_left := by decide +kernel

private def box12269_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram16_left 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12269_11_gram17_right : Option (Grid 12) := box12269_11_gram17_rightRows.map Grid.ofRows
private theorem box12269_11_gram17_right_eq : splitChild? row12269Orientation.signs box12269_11_gram16_left 0 0 2 3 (57732647838023) true = box12269_11_gram17_right := by decide +kernel

private def box12269_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram17_left.bind (run row12269Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12269_11_gram18_run0 : Option (Grid 12) := box12269_11_gram18_run0Rows.map Grid.ofRows
private theorem box12269_11_gram18_run0_eq : (box12269_11_gram17_left.bind (run row12269Orientation.signs 3 0x865286326532)) = box12269_11_gram18_run0 := by decide +kernel

private theorem box12269_11_gram18_run : box12269_11_gram17_left.bind (run row12269Orientation.signs 3 0x865286326532) = box12269_11_gram18_run0 :=
  box12269_11_gram18_run0_eq

def box12269_11_gram18 : Tree 12 := .close 3 0x865286326532
private theorem box12269_11_gram18_checked : box12269_11_gram18.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram18_run (by decide +kernel)

private def box12269_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram17_right.bind (run row12269Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12269_11_gram19_run0 : Option (Grid 12) := box12269_11_gram19_run0Rows.map Grid.ofRows
private theorem box12269_11_gram19_run0_eq : (box12269_11_gram17_right.bind (run row12269Orientation.signs 3 0x865265326032)) = box12269_11_gram19_run0 := by decide +kernel

private theorem box12269_11_gram19_run : box12269_11_gram17_right.bind (run row12269Orientation.signs 3 0x865265326032) = box12269_11_gram19_run0 :=
  box12269_11_gram19_run0_eq

private def box12269_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram19_run0 0 0 2 8 (-57732647687772) false).map Grid.toRows)
private def box12269_11_gram19_left : Option (Grid 12) := box12269_11_gram19_leftRows.map Grid.ofRows
private theorem box12269_11_gram19_left_eq : splitChild? row12269Orientation.signs box12269_11_gram19_run0 0 0 2 8 (-57732647687772) false = box12269_11_gram19_left := by decide +kernel

private def box12269_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram19_run0 0 0 2 8 (-57732647687772) true).map Grid.toRows)
private def box12269_11_gram19_right : Option (Grid 12) := box12269_11_gram19_rightRows.map Grid.ofRows
private theorem box12269_11_gram19_right_eq : splitChild? row12269Orientation.signs box12269_11_gram19_run0 0 0 2 8 (-57732647687772) true = box12269_11_gram19_right := by decide +kernel

private def box12269_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram19_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_11_gram20_run0 : Option (Grid 12) := box12269_11_gram20_run0Rows.map Grid.ofRows
private theorem box12269_11_gram20_run0_eq : (box12269_11_gram19_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_11_gram20_run0 := by decide +kernel

private theorem box12269_11_gram20_run : box12269_11_gram19_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_11_gram20_run0 :=
  box12269_11_gram20_run0_eq

private def box12269_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram20_run0 0 0 3 6 (48336613357174) false).map Grid.toRows)
private def box12269_11_gram20_left : Option (Grid 12) := box12269_11_gram20_leftRows.map Grid.ofRows
private theorem box12269_11_gram20_left_eq : splitChild? row12269Orientation.signs box12269_11_gram20_run0 0 0 3 6 (48336613357174) false = box12269_11_gram20_left := by decide +kernel

private def box12269_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram20_run0 0 0 3 6 (48336613357174) true).map Grid.toRows)
private def box12269_11_gram20_right : Option (Grid 12) := box12269_11_gram20_rightRows.map Grid.ofRows
private theorem box12269_11_gram20_right_eq : splitChild? row12269Orientation.signs box12269_11_gram20_run0 0 0 3 6 (48336613357174) true = box12269_11_gram20_right := by decide +kernel

private def box12269_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram20_left.bind (run row12269Orientation.signs 3 0x512050636130))).map Grid.toRows)
private def box12269_11_gram21_run0 : Option (Grid 12) := box12269_11_gram21_run0Rows.map Grid.ofRows
private theorem box12269_11_gram21_run0_eq : (box12269_11_gram20_left.bind (run row12269Orientation.signs 3 0x512050636130)) = box12269_11_gram21_run0 := by decide +kernel

private theorem box12269_11_gram21_run : box12269_11_gram20_left.bind (run row12269Orientation.signs 3 0x512050636130) = box12269_11_gram21_run0 :=
  box12269_11_gram21_run0_eq

private def box12269_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram21_run0 0 0 2 3 (73850986554486) false).map Grid.toRows)
private def box12269_11_gram21_left : Option (Grid 12) := box12269_11_gram21_leftRows.map Grid.ofRows
private theorem box12269_11_gram21_left_eq : splitChild? row12269Orientation.signs box12269_11_gram21_run0 0 0 2 3 (73850986554486) false = box12269_11_gram21_left := by decide +kernel

private def box12269_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram21_run0 0 0 2 3 (73850986554486) true).map Grid.toRows)
private def box12269_11_gram21_right : Option (Grid 12) := box12269_11_gram21_rightRows.map Grid.ofRows
private theorem box12269_11_gram21_right_eq : splitChild? row12269Orientation.signs box12269_11_gram21_run0 0 0 2 3 (73850986554486) true = box12269_11_gram21_right := by decide +kernel

private def box12269_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram21_left.bind (run row12269Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12269_11_gram22_run0 : Option (Grid 12) := box12269_11_gram22_run0Rows.map Grid.ofRows
private theorem box12269_11_gram22_run0_eq : (box12269_11_gram21_left.bind (run row12269Orientation.signs 1 0x8632)) = box12269_11_gram22_run0 := by decide +kernel

private theorem box12269_11_gram22_run : box12269_11_gram21_left.bind (run row12269Orientation.signs 1 0x8632) = box12269_11_gram22_run0 :=
  box12269_11_gram22_run0_eq

def box12269_11_gram22 : Tree 12 := .close 1 0x8632
private theorem box12269_11_gram22_checked : box12269_11_gram22.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram22_run (by decide +kernel)

private def box12269_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram21_right.bind (run row12269Orientation.signs 32 0xb48242b1b48184614251b4215421549642969586928692767263816365826382b182618265328132513264b95386b28582638163b6826382618286328621b6526532813261322130))).map Grid.toRows)
private def box12269_11_gram23_run0 : Option (Grid 12) := box12269_11_gram23_run0Rows.map Grid.ofRows
private theorem box12269_11_gram23_run0_eq : (box12269_11_gram21_right.bind (run row12269Orientation.signs 32 0xb48242b1b48184614251b4215421549642969586928692767263816365826382b182618265328132513264b95386b28582638163b6826382618286328621b6526532813261322130)) = box12269_11_gram23_run0 := by decide +kernel

private def box12269_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram23_run0.bind (run row12269Orientation.signs 4 0xb48242b1b4818461))).map Grid.toRows)
private def box12269_11_gram23_run32 : Option (Grid 12) := box12269_11_gram23_run32Rows.map Grid.ofRows
private theorem box12269_11_gram23_run32_eq : (box12269_11_gram23_run0.bind (run row12269Orientation.signs 4 0xb48242b1b4818461)) = box12269_11_gram23_run32 := by decide +kernel

private theorem box12269_11_gram23_run : box12269_11_gram21_right.bind (run row12269Orientation.signs 36 0xb48242b1b48184614251b4215421549642969586928692767263816365826382b182618265328132513264b95386b28582638163b6826382618286328621b6526532813261322130) = box12269_11_gram23_run32 :=
  run_from_eq row12269Orientation.signs 32 4 0xb48242b1b48184614251b4215421549642969586928692767263816365826382b182618265328132513264b95386b28582638163b6826382618286328621b6526532813261322130 box12269_11_gram23_run0_eq (box12269_11_gram23_run32_eq)

def box12269_11_gram23 : Tree 12 := .close 36 0xb48242b1b48184614251b4215421549642969586928692767263816365826382b182618265328132513264b95386b28582638163b6826382618286328621b6526532813261322130
private theorem box12269_11_gram23_checked : box12269_11_gram23.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram23_run (by decide +kernel)

def box12269_11_gram21 : Tree 12 := .split 3 0x512050636130 2 3 (73850986554486) box12269_11_gram22 box12269_11_gram23
private theorem box12269_11_gram21_checked : box12269_11_gram21.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram21_run box12269_11_gram21_left_eq box12269_11_gram21_right_eq box12269_11_gram22_checked box12269_11_gram23_checked

private def box12269_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram20_right.bind (run row12269Orientation.signs 9 0x803232868263638280628652863265326032))).map Grid.toRows)
private def box12269_11_gram24_run0 : Option (Grid 12) := box12269_11_gram24_run0Rows.map Grid.ofRows
private theorem box12269_11_gram24_run0_eq : (box12269_11_gram20_right.bind (run row12269Orientation.signs 9 0x803232868263638280628652863265326032)) = box12269_11_gram24_run0 := by decide +kernel

private theorem box12269_11_gram24_run : box12269_11_gram20_right.bind (run row12269Orientation.signs 9 0x803232868263638280628652863265326032) = box12269_11_gram24_run0 :=
  box12269_11_gram24_run0_eq

def box12269_11_gram24 : Tree 12 := .close 9 0x803232868263638280628652863265326032
private theorem box12269_11_gram24_checked : box12269_11_gram24.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram24_run (by decide +kernel)

def box12269_11_gram20 : Tree 12 := .split 1 0xb285 3 6 (48336613357174) box12269_11_gram21 box12269_11_gram24
private theorem box12269_11_gram20_checked : box12269_11_gram20.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram20_run box12269_11_gram20_left_eq box12269_11_gram20_right_eq box12269_11_gram21_checked box12269_11_gram24_checked

private def box12269_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram19_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_11_gram25_run0 : Option (Grid 12) := box12269_11_gram25_run0Rows.map Grid.ofRows
private theorem box12269_11_gram25_run0_eq : (box12269_11_gram19_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_11_gram25_run0 := by decide +kernel

private theorem box12269_11_gram25_run : box12269_11_gram19_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_11_gram25_run0 :=
  box12269_11_gram25_run0_eq

def box12269_11_gram25 : Tree 12 := .close 2 0x86528632
private theorem box12269_11_gram25_checked : box12269_11_gram25.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram25_run (by decide +kernel)

def box12269_11_gram19 : Tree 12 := .split 3 0x865265326032 2 8 (-57732647687772) box12269_11_gram20 box12269_11_gram25
private theorem box12269_11_gram19_checked : box12269_11_gram19.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram19_run box12269_11_gram19_left_eq box12269_11_gram19_right_eq box12269_11_gram20_checked box12269_11_gram25_checked

def box12269_11_gram17 : Tree 12 := .split 0 0x0 2 3 (57732647838023) box12269_11_gram18 box12269_11_gram19
private theorem box12269_11_gram17_checked : box12269_11_gram17.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram17_run box12269_11_gram17_left_eq box12269_11_gram17_right_eq box12269_11_gram18_checked box12269_11_gram19_checked

private def box12269_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram16_right.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_11_gram26_run0 : Option (Grid 12) := box12269_11_gram26_run0Rows.map Grid.ofRows
private theorem box12269_11_gram26_run0_eq : (box12269_11_gram16_right.bind (run row12269Orientation.signs 1 0x6130)) = box12269_11_gram26_run0 := by decide +kernel

private theorem box12269_11_gram26_run : box12269_11_gram16_right.bind (run row12269Orientation.signs 1 0x6130) = box12269_11_gram26_run0 :=
  box12269_11_gram26_run0_eq

private def box12269_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram26_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12269_11_gram26_left : Option (Grid 12) := box12269_11_gram26_leftRows.map Grid.ofRows
private theorem box12269_11_gram26_left_eq : splitChild? row12269Orientation.signs box12269_11_gram26_run0 0 0 2 3 (57732647838023) false = box12269_11_gram26_left := by decide +kernel

private def box12269_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram26_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12269_11_gram26_right : Option (Grid 12) := box12269_11_gram26_rightRows.map Grid.ofRows
private theorem box12269_11_gram26_right_eq : splitChild? row12269Orientation.signs box12269_11_gram26_run0 0 0 2 3 (57732647838023) true = box12269_11_gram26_right := by decide +kernel

private def box12269_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram26_left.bind (run row12269Orientation.signs 3 0x726360322130))).map Grid.toRows)
private def box12269_11_gram27_run0 : Option (Grid 12) := box12269_11_gram27_run0Rows.map Grid.ofRows
private theorem box12269_11_gram27_run0_eq : (box12269_11_gram26_left.bind (run row12269Orientation.signs 3 0x726360322130)) = box12269_11_gram27_run0 := by decide +kernel

private theorem box12269_11_gram27_run : box12269_11_gram26_left.bind (run row12269Orientation.signs 3 0x726360322130) = box12269_11_gram27_run0 :=
  box12269_11_gram27_run0_eq

private def box12269_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram27_run0 0 0 2 8 (-57732647687772) false).map Grid.toRows)
private def box12269_11_gram27_left : Option (Grid 12) := box12269_11_gram27_leftRows.map Grid.ofRows
private theorem box12269_11_gram27_left_eq : splitChild? row12269Orientation.signs box12269_11_gram27_run0 0 0 2 8 (-57732647687772) false = box12269_11_gram27_left := by decide +kernel

private def box12269_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram27_run0 0 0 2 8 (-57732647687772) true).map Grid.toRows)
private def box12269_11_gram27_right : Option (Grid 12) := box12269_11_gram27_rightRows.map Grid.ofRows
private theorem box12269_11_gram27_right_eq : splitChild? row12269Orientation.signs box12269_11_gram27_run0 0 0 2 8 (-57732647687772) true = box12269_11_gram27_right := by decide +kernel

private def box12269_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram27_left.bind (run row12269Orientation.signs 10 0x906393b263b2b682b382b6528620b28565828632))).map Grid.toRows)
private def box12269_11_gram28_run0 : Option (Grid 12) := box12269_11_gram28_run0Rows.map Grid.ofRows
private theorem box12269_11_gram28_run0_eq : (box12269_11_gram27_left.bind (run row12269Orientation.signs 10 0x906393b263b2b682b382b6528620b28565828632)) = box12269_11_gram28_run0 := by decide +kernel

private theorem box12269_11_gram28_run : box12269_11_gram27_left.bind (run row12269Orientation.signs 10 0x906393b263b2b682b382b6528620b28565828632) = box12269_11_gram28_run0 :=
  box12269_11_gram28_run0_eq

def box12269_11_gram28 : Tree 12 := .close 10 0x906393b263b2b682b382b6528620b28565828632
private theorem box12269_11_gram28_checked : box12269_11_gram28.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram28_run (by decide +kernel)

private def box12269_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram27_right.bind (run row12269Orientation.signs 4 0x2183817287628620))).map Grid.toRows)
private def box12269_11_gram29_run0 : Option (Grid 12) := box12269_11_gram29_run0Rows.map Grid.ofRows
private theorem box12269_11_gram29_run0_eq : (box12269_11_gram27_right.bind (run row12269Orientation.signs 4 0x2183817287628620)) = box12269_11_gram29_run0 := by decide +kernel

private theorem box12269_11_gram29_run : box12269_11_gram27_right.bind (run row12269Orientation.signs 4 0x2183817287628620) = box12269_11_gram29_run0 :=
  box12269_11_gram29_run0_eq

def box12269_11_gram29 : Tree 12 := .close 4 0x2183817287628620
private theorem box12269_11_gram29_checked : box12269_11_gram29.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram29_run (by decide +kernel)

def box12269_11_gram27 : Tree 12 := .split 3 0x726360322130 2 8 (-57732647687772) box12269_11_gram28 box12269_11_gram29
private theorem box12269_11_gram27_checked : box12269_11_gram27.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram27_run box12269_11_gram27_left_eq box12269_11_gram27_right_eq box12269_11_gram28_checked box12269_11_gram29_checked

private def box12269_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram26_right.bind (run row12269Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box12269_11_gram30_run0 : Option (Grid 12) := box12269_11_gram30_run0Rows.map Grid.ofRows
private theorem box12269_11_gram30_run0_eq : (box12269_11_gram26_right.bind (run row12269Orientation.signs 2 0x61322130)) = box12269_11_gram30_run0 := by decide +kernel

private theorem box12269_11_gram30_run : box12269_11_gram26_right.bind (run row12269Orientation.signs 2 0x61322130) = box12269_11_gram30_run0 :=
  box12269_11_gram30_run0_eq

private def box12269_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram30_run0 0 0 2 8 (-57732647687772) false).map Grid.toRows)
private def box12269_11_gram30_left : Option (Grid 12) := box12269_11_gram30_leftRows.map Grid.ofRows
private theorem box12269_11_gram30_left_eq : splitChild? row12269Orientation.signs box12269_11_gram30_run0 0 0 2 8 (-57732647687772) false = box12269_11_gram30_left := by decide +kernel

private def box12269_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram30_run0 0 0 2 8 (-57732647687772) true).map Grid.toRows)
private def box12269_11_gram30_right : Option (Grid 12) := box12269_11_gram30_rightRows.map Grid.ofRows
private theorem box12269_11_gram30_right_eq : splitChild? row12269Orientation.signs box12269_11_gram30_run0 0 0 2 8 (-57732647687772) true = box12269_11_gram30_right := by decide +kernel

private def box12269_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram30_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_11_gram31_run0 : Option (Grid 12) := box12269_11_gram31_run0Rows.map Grid.ofRows
private theorem box12269_11_gram31_run0_eq : (box12269_11_gram30_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_11_gram31_run0 := by decide +kernel

private theorem box12269_11_gram31_run : box12269_11_gram30_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_11_gram31_run0 :=
  box12269_11_gram31_run0_eq

private def box12269_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram31_run0 0 0 3 6 (94017899261326) false).map Grid.toRows)
private def box12269_11_gram31_left : Option (Grid 12) := box12269_11_gram31_leftRows.map Grid.ofRows
private theorem box12269_11_gram31_left_eq : splitChild? row12269Orientation.signs box12269_11_gram31_run0 0 0 3 6 (94017899261326) false = box12269_11_gram31_left := by decide +kernel

private def box12269_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram31_run0 0 0 3 6 (94017899261326) true).map Grid.toRows)
private def box12269_11_gram31_right : Option (Grid 12) := box12269_11_gram31_rightRows.map Grid.ofRows
private theorem box12269_11_gram31_right_eq : splitChild? row12269Orientation.signs box12269_11_gram31_run0 0 0 3 6 (94017899261326) true = box12269_11_gram31_right := by decide +kernel

private def box12269_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram31_left.bind (run row12269Orientation.signs 20 0x31828132813080628630608286738721713272b8b782b7218721876372638163b182863261326032))).map Grid.toRows)
private def box12269_11_gram32_run0 : Option (Grid 12) := box12269_11_gram32_run0Rows.map Grid.ofRows
private theorem box12269_11_gram32_run0_eq : (box12269_11_gram31_left.bind (run row12269Orientation.signs 20 0x31828132813080628630608286738721713272b8b782b7218721876372638163b182863261326032)) = box12269_11_gram32_run0 := by decide +kernel

private theorem box12269_11_gram32_run : box12269_11_gram31_left.bind (run row12269Orientation.signs 20 0x31828132813080628630608286738721713272b8b782b7218721876372638163b182863261326032) = box12269_11_gram32_run0 :=
  box12269_11_gram32_run0_eq

def box12269_11_gram32 : Tree 12 := .close 20 0x31828132813080628630608286738721713272b8b782b7218721876372638163b182863261326032
private theorem box12269_11_gram32_checked : box12269_11_gram32.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram32_run (by decide +kernel)

private def box12269_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram31_right.bind (run row12269Orientation.signs 11 0x31828132813081628062867387217263863261326032))).map Grid.toRows)
private def box12269_11_gram33_run0 : Option (Grid 12) := box12269_11_gram33_run0Rows.map Grid.ofRows
private theorem box12269_11_gram33_run0_eq : (box12269_11_gram31_right.bind (run row12269Orientation.signs 11 0x31828132813081628062867387217263863261326032)) = box12269_11_gram33_run0 := by decide +kernel

private theorem box12269_11_gram33_run : box12269_11_gram31_right.bind (run row12269Orientation.signs 11 0x31828132813081628062867387217263863261326032) = box12269_11_gram33_run0 :=
  box12269_11_gram33_run0_eq

def box12269_11_gram33 : Tree 12 := .close 11 0x31828132813081628062867387217263863261326032
private theorem box12269_11_gram33_checked : box12269_11_gram33.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram33_run (by decide +kernel)

def box12269_11_gram31 : Tree 12 := .split 1 0xb285 3 6 (94017899261326) box12269_11_gram32 box12269_11_gram33
private theorem box12269_11_gram31_checked : box12269_11_gram31.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram31_run box12269_11_gram31_left_eq box12269_11_gram31_right_eq box12269_11_gram32_checked box12269_11_gram33_checked

private def box12269_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram30_right.bind (run row12269Orientation.signs 4 0x8163618286328132))).map Grid.toRows)
private def box12269_11_gram34_run0 : Option (Grid 12) := box12269_11_gram34_run0Rows.map Grid.ofRows
private theorem box12269_11_gram34_run0_eq : (box12269_11_gram30_right.bind (run row12269Orientation.signs 4 0x8163618286328132)) = box12269_11_gram34_run0 := by decide +kernel

private theorem box12269_11_gram34_run : box12269_11_gram30_right.bind (run row12269Orientation.signs 4 0x8163618286328132) = box12269_11_gram34_run0 :=
  box12269_11_gram34_run0_eq

def box12269_11_gram34 : Tree 12 := .close 4 0x8163618286328132
private theorem box12269_11_gram34_checked : box12269_11_gram34.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram34_run (by decide +kernel)

def box12269_11_gram30 : Tree 12 := .split 2 0x61322130 2 8 (-57732647687772) box12269_11_gram31 box12269_11_gram34
private theorem box12269_11_gram30_checked : box12269_11_gram30.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram30_run box12269_11_gram30_left_eq box12269_11_gram30_right_eq box12269_11_gram31_checked box12269_11_gram34_checked

def box12269_11_gram26 : Tree 12 := .split 1 0x6130 2 3 (57732647838023) box12269_11_gram27 box12269_11_gram30
private theorem box12269_11_gram26_checked : box12269_11_gram26.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram26_run box12269_11_gram26_left_eq box12269_11_gram26_right_eq box12269_11_gram27_checked box12269_11_gram30_checked

def box12269_11_gram16 : Tree 12 := .split 0 0x0 3 6 (71177256309250) box12269_11_gram17 box12269_11_gram26
private theorem box12269_11_gram16_checked : box12269_11_gram16.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram16_run box12269_11_gram16_left_eq box12269_11_gram16_right_eq box12269_11_gram17_checked box12269_11_gram26_checked

def box12269_11_gram2 : Tree 12 := .split 0 0x0 2 8 (-89969324970445) box12269_11_gram3 box12269_11_gram16
private theorem box12269_11_gram2_checked : box12269_11_gram2.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram2_run box12269_11_gram2_left_eq box12269_11_gram2_right_eq box12269_11_gram3_checked box12269_11_gram16_checked

private def box12269_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram1_right.bind (run row12269Orientation.signs 15 0x321021304210321021303210213032102130321021306120321060322130))).map Grid.toRows)
private def box12269_11_gram35_run0 : Option (Grid 12) := box12269_11_gram35_run0Rows.map Grid.ofRows
private theorem box12269_11_gram35_run0_eq : (box12269_11_gram1_right.bind (run row12269Orientation.signs 15 0x321021304210321021303210213032102130321021306120321060322130)) = box12269_11_gram35_run0 := by decide +kernel

private theorem box12269_11_gram35_run : box12269_11_gram1_right.bind (run row12269Orientation.signs 15 0x321021304210321021303210213032102130321021306120321060322130) = box12269_11_gram35_run0 :=
  box12269_11_gram35_run0_eq

private def box12269_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram35_run0 0 0 2 8 (-86054616641793) false).map Grid.toRows)
private def box12269_11_gram35_left : Option (Grid 12) := box12269_11_gram35_leftRows.map Grid.ofRows
private theorem box12269_11_gram35_left_eq : splitChild? row12269Orientation.signs box12269_11_gram35_run0 0 0 2 8 (-86054616641793) false = box12269_11_gram35_left := by decide +kernel

private def box12269_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram35_run0 0 0 2 8 (-86054616641793) true).map Grid.toRows)
private def box12269_11_gram35_right : Option (Grid 12) := box12269_11_gram35_rightRows.map Grid.ofRows
private theorem box12269_11_gram35_right_eq : splitChild? row12269Orientation.signs box12269_11_gram35_run0 0 0 2 8 (-86054616641793) true = box12269_11_gram35_right := by decide +kernel

private def box12269_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram35_left.bind (run row12269Orientation.signs 30 0xb182a2b5b285b082b652b052503292b172b1502182b5b2856582b18286328132513282b5b28551b2b18282b5b285b183b38282b5b285813282318120))).map Grid.toRows)
private def box12269_11_gram36_run0 : Option (Grid 12) := box12269_11_gram36_run0Rows.map Grid.ofRows
private theorem box12269_11_gram36_run0_eq : (box12269_11_gram35_left.bind (run row12269Orientation.signs 30 0xb182a2b5b285b082b652b052503292b172b1502182b5b2856582b18286328132513282b5b28551b2b18282b5b285b183b38282b5b285813282318120)) = box12269_11_gram36_run0 := by decide +kernel

private theorem box12269_11_gram36_run : box12269_11_gram35_left.bind (run row12269Orientation.signs 30 0xb182a2b5b285b082b652b052503292b172b1502182b5b2856582b18286328132513282b5b28551b2b18282b5b285b183b38282b5b285813282318120) = box12269_11_gram36_run0 :=
  box12269_11_gram36_run0_eq

private def box12269_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram36_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box12269_11_gram36_left : Option (Grid 12) := box12269_11_gram36_leftRows.map Grid.ofRows
private theorem box12269_11_gram36_left_eq : splitChild? row12269Orientation.signs box12269_11_gram36_run0 0 0 3 6 (71177256309250) false = box12269_11_gram36_left := by decide +kernel

private def box12269_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram36_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box12269_11_gram36_right : Option (Grid 12) := box12269_11_gram36_rightRows.map Grid.ofRows
private theorem box12269_11_gram36_right_eq : splitChild? row12269Orientation.signs box12269_11_gram36_run0 0 0 3 6 (71177256309250) true = box12269_11_gram36_right := by decide +kernel

private def box12269_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram36_left.bind (run row12269Orientation.signs 3 0xa671b6326132))).map Grid.toRows)
private def box12269_11_gram37_run0 : Option (Grid 12) := box12269_11_gram37_run0Rows.map Grid.ofRows
private theorem box12269_11_gram37_run0_eq : (box12269_11_gram36_left.bind (run row12269Orientation.signs 3 0xa671b6326132)) = box12269_11_gram37_run0 := by decide +kernel

private theorem box12269_11_gram37_run : box12269_11_gram36_left.bind (run row12269Orientation.signs 3 0xa671b6326132) = box12269_11_gram37_run0 :=
  box12269_11_gram37_run0_eq

private def box12269_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram37_run0 0 0 3 6 (48336613357174) false).map Grid.toRows)
private def box12269_11_gram37_left : Option (Grid 12) := box12269_11_gram37_leftRows.map Grid.ofRows
private theorem box12269_11_gram37_left_eq : splitChild? row12269Orientation.signs box12269_11_gram37_run0 0 0 3 6 (48336613357174) false = box12269_11_gram37_left := by decide +kernel

private def box12269_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram37_run0 0 0 3 6 (48336613357174) true).map Grid.toRows)
private def box12269_11_gram37_right : Option (Grid 12) := box12269_11_gram37_rightRows.map Grid.ofRows
private theorem box12269_11_gram37_right_eq : splitChild? row12269Orientation.signs box12269_11_gram37_run0 0 0 3 6 (48336613357174) true = box12269_11_gram37_right := by decide +kernel

private def box12269_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram37_left.bind (run row12269Orientation.signs 11 0x421040314391a19491b29362a6719276976372636132))).map Grid.toRows)
private def box12269_11_gram38_run0 : Option (Grid 12) := box12269_11_gram38_run0Rows.map Grid.ofRows
private theorem box12269_11_gram38_run0_eq : (box12269_11_gram37_left.bind (run row12269Orientation.signs 11 0x421040314391a19491b29362a6719276976372636132)) = box12269_11_gram38_run0 := by decide +kernel

private theorem box12269_11_gram38_run : box12269_11_gram37_left.bind (run row12269Orientation.signs 11 0x421040314391a19491b29362a6719276976372636132) = box12269_11_gram38_run0 :=
  box12269_11_gram38_run0_eq

private def box12269_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram38_run0 0 0 3 6 (36916291881136) false).map Grid.toRows)
private def box12269_11_gram38_left : Option (Grid 12) := box12269_11_gram38_leftRows.map Grid.ofRows
private theorem box12269_11_gram38_left_eq : splitChild? row12269Orientation.signs box12269_11_gram38_run0 0 0 3 6 (36916291881136) false = box12269_11_gram38_left := by decide +kernel

private def box12269_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram38_run0 0 0 3 6 (36916291881136) true).map Grid.toRows)
private def box12269_11_gram38_right : Option (Grid 12) := box12269_11_gram38_rightRows.map Grid.ofRows
private theorem box12269_11_gram38_right_eq : splitChild? row12269Orientation.signs box12269_11_gram38_run0 0 0 3 6 (36916291881136) true = box12269_11_gram38_right := by decide +kernel

private def box12269_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram38_left.bind (run row12269Orientation.signs 30 0x916464838463869292619241432184906430423042966194406390b2903140314321643042968491439164b991b2b982927697637263936261326032))).map Grid.toRows)
private def box12269_11_gram39_run0 : Option (Grid 12) := box12269_11_gram39_run0Rows.map Grid.ofRows
private theorem box12269_11_gram39_run0_eq : (box12269_11_gram38_left.bind (run row12269Orientation.signs 30 0x916464838463869292619241432184906430423042966194406390b2903140314321643042968491439164b991b2b982927697637263936261326032)) = box12269_11_gram39_run0 := by decide +kernel

private theorem box12269_11_gram39_run : box12269_11_gram38_left.bind (run row12269Orientation.signs 30 0x916464838463869292619241432184906430423042966194406390b2903140314321643042968491439164b991b2b982927697637263936261326032) = box12269_11_gram39_run0 :=
  box12269_11_gram39_run0_eq

def box12269_11_gram39 : Tree 12 := .close 30 0x916464838463869292619241432184906430423042966194406390b2903140314321643042968491439164b991b2b982927697637263936261326032
private theorem box12269_11_gram39_checked : box12269_11_gram39.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram39_run (by decide +kernel)

private def box12269_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram38_right.bind (run row12269Orientation.signs 32 0x94616430431061b9b6a7406391b2b1a292b1a671a2714031b721432142baa276a194a1b2b1a24391a671a271a941a276a1b291b2b1a27132a671a2717130a27692767263706361326032))).map Grid.toRows)
private def box12269_11_gram40_run0 : Option (Grid 12) := box12269_11_gram40_run0Rows.map Grid.ofRows
private theorem box12269_11_gram40_run0_eq : (box12269_11_gram38_right.bind (run row12269Orientation.signs 32 0x94616430431061b9b6a7406391b2b1a292b1a671a2714031b721432142baa276a194a1b2b1a24391a671a271a941a276a1b291b2b1a27132a671a2717130a27692767263706361326032)) = box12269_11_gram40_run0 := by decide +kernel

private def box12269_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram40_run0.bind (run row12269Orientation.signs 5 0x94616430431061b9b6a7))).map Grid.toRows)
private def box12269_11_gram40_run32 : Option (Grid 12) := box12269_11_gram40_run32Rows.map Grid.ofRows
private theorem box12269_11_gram40_run32_eq : (box12269_11_gram40_run0.bind (run row12269Orientation.signs 5 0x94616430431061b9b6a7)) = box12269_11_gram40_run32 := by decide +kernel

private theorem box12269_11_gram40_run : box12269_11_gram38_right.bind (run row12269Orientation.signs 37 0x94616430431061b9b6a7406391b2b1a292b1a671a2714031b721432142baa276a194a1b2b1a24391a671a271a941a276a1b291b2b1a27132a671a2717130a27692767263706361326032) = box12269_11_gram40_run32 :=
  run_from_eq row12269Orientation.signs 32 5 0x94616430431061b9b6a7406391b2b1a292b1a671a2714031b721432142baa276a194a1b2b1a24391a671a271a941a276a1b291b2b1a27132a671a2717130a27692767263706361326032 box12269_11_gram40_run0_eq (box12269_11_gram40_run32_eq)

def box12269_11_gram40 : Tree 12 := .close 37 0x94616430431061b9b6a7406391b2b1a292b1a671a2714031b721432142baa276a194a1b2b1a24391a671a271a941a276a1b291b2b1a27132a671a2717130a27692767263706361326032
private theorem box12269_11_gram40_checked : box12269_11_gram40.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram40_run (by decide +kernel)

def box12269_11_gram38 : Tree 12 := .split 11 0x421040314391a19491b29362a6719276976372636132 3 6 (36916291881136) box12269_11_gram39 box12269_11_gram40
private theorem box12269_11_gram38_checked : box12269_11_gram38.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram38_run box12269_11_gram38_left_eq box12269_11_gram38_right_eq box12269_11_gram39_checked box12269_11_gram40_checked

private def box12269_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram37_right.bind (run row12269Orientation.signs 32 0x321021b992b6b19691b2b982b13292b1b6a792b6b183816386b2b362a671b721b6a7a1b2b162a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132))).map Grid.toRows)
private def box12269_11_gram41_run0 : Option (Grid 12) := box12269_11_gram41_run0Rows.map Grid.ofRows
private theorem box12269_11_gram41_run0_eq : (box12269_11_gram37_right.bind (run row12269Orientation.signs 32 0x321021b992b6b19691b2b982b13292b1b6a792b6b183816386b2b362a671b721b6a7a1b2b162a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132)) = box12269_11_gram41_run0 := by decide +kernel

private def box12269_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram41_run0.bind (run row12269Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12269_11_gram41_run32 : Option (Grid 12) := box12269_11_gram41_run32Rows.map Grid.ofRows
private theorem box12269_11_gram41_run32_eq : (box12269_11_gram41_run0.bind (run row12269Orientation.signs 1 0x3210)) = box12269_11_gram41_run32 := by decide +kernel

private theorem box12269_11_gram41_run : box12269_11_gram37_right.bind (run row12269Orientation.signs 33 0x321021b992b6b19691b2b982b13292b1b6a792b6b183816386b2b362a671b721b6a7a1b2b162a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132) = box12269_11_gram41_run32 :=
  run_from_eq row12269Orientation.signs 32 1 0x321021b992b6b19691b2b982b13292b1b6a792b6b183816386b2b362a671b721b6a7a1b2b162a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132 box12269_11_gram41_run0_eq (box12269_11_gram41_run32_eq)

def box12269_11_gram41 : Tree 12 := .close 33 0x321021b992b6b19691b2b982b13292b1b6a792b6b183816386b2b362a671b721b6a7a1b2b162a671a271b721b6a7a276a1b27132a671a271b721a2767263b6326132
private theorem box12269_11_gram41_checked : box12269_11_gram41.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram41_run (by decide +kernel)

def box12269_11_gram37 : Tree 12 := .split 3 0xa671b6326132 3 6 (48336613357174) box12269_11_gram38 box12269_11_gram41
private theorem box12269_11_gram37_checked : box12269_11_gram37.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram37_run box12269_11_gram37_left_eq box12269_11_gram37_right_eq box12269_11_gram38_checked box12269_11_gram41_checked

private def box12269_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram36_right.bind (run row12269Orientation.signs 32 0x71b2b162b6a772636372713272b1a671b721a1b2b162713272b1a271b6a7a276a194b132713272b1a671b721a1b291b2b362b162713272b1b6a7a2767132a671b721b62172636132))).map Grid.toRows)
private def box12269_11_gram42_run0 : Option (Grid 12) := box12269_11_gram42_run0Rows.map Grid.ofRows
private theorem box12269_11_gram42_run0_eq : (box12269_11_gram36_right.bind (run row12269Orientation.signs 32 0x71b2b162b6a772636372713272b1a671b721a1b2b162713272b1a271b6a7a276a194b132713272b1a671b721a1b291b2b362b162713272b1b6a7a2767132a671b721b62172636132)) = box12269_11_gram42_run0 := by decide +kernel

private def box12269_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram42_run0.bind (run row12269Orientation.signs 4 0x71b2b162b6a77263))).map Grid.toRows)
private def box12269_11_gram42_run32 : Option (Grid 12) := box12269_11_gram42_run32Rows.map Grid.ofRows
private theorem box12269_11_gram42_run32_eq : (box12269_11_gram42_run0.bind (run row12269Orientation.signs 4 0x71b2b162b6a77263)) = box12269_11_gram42_run32 := by decide +kernel

private theorem box12269_11_gram42_run : box12269_11_gram36_right.bind (run row12269Orientation.signs 36 0x71b2b162b6a772636372713272b1a671b721a1b2b162713272b1a271b6a7a276a194b132713272b1a671b721a1b291b2b362b162713272b1b6a7a2767132a671b721b62172636132) = box12269_11_gram42_run32 :=
  run_from_eq row12269Orientation.signs 32 4 0x71b2b162b6a772636372713272b1a671b721a1b2b162713272b1a271b6a7a276a194b132713272b1a671b721a1b291b2b362b162713272b1b6a7a2767132a671b721b62172636132 box12269_11_gram42_run0_eq (box12269_11_gram42_run32_eq)

def box12269_11_gram42 : Tree 12 := .close 36 0x71b2b162b6a772636372713272b1a671b721a1b2b162713272b1a271b6a7a276a194b132713272b1a671b721a1b291b2b362b162713272b1b6a7a2767132a671b721b62172636132
private theorem box12269_11_gram42_checked : box12269_11_gram42.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram42_run (by decide +kernel)

def box12269_11_gram36 : Tree 12 := .split 30 0xb182a2b5b285b082b652b052503292b172b1502182b5b2856582b18286328132513282b5b28551b2b18282b5b285b183b38282b5b285813282318120 3 6 (71177256309250) box12269_11_gram37 box12269_11_gram42
private theorem box12269_11_gram36_checked : box12269_11_gram36.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram36_run box12269_11_gram36_left_eq box12269_11_gram36_right_eq box12269_11_gram37_checked box12269_11_gram42_checked

private def box12269_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram35_right.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_11_gram43_run0 : Option (Grid 12) := box12269_11_gram43_run0Rows.map Grid.ofRows
private theorem box12269_11_gram43_run0_eq : (box12269_11_gram35_right.bind (run row12269Orientation.signs 1 0xb285)) = box12269_11_gram43_run0 := by decide +kernel

private theorem box12269_11_gram43_run : box12269_11_gram35_right.bind (run row12269Orientation.signs 1 0xb285) = box12269_11_gram43_run0 :=
  box12269_11_gram43_run0_eq

private def box12269_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram43_run0 0 0 3 6 (71177256309250) false).map Grid.toRows)
private def box12269_11_gram43_left : Option (Grid 12) := box12269_11_gram43_leftRows.map Grid.ofRows
private theorem box12269_11_gram43_left_eq : splitChild? row12269Orientation.signs box12269_11_gram43_run0 0 0 3 6 (71177256309250) false = box12269_11_gram43_left := by decide +kernel

private def box12269_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram43_run0 0 0 3 6 (71177256309250) true).map Grid.toRows)
private def box12269_11_gram43_right : Option (Grid 12) := box12269_11_gram43_rightRows.map Grid.ofRows
private theorem box12269_11_gram43_right_eq : splitChild? row12269Orientation.signs box12269_11_gram43_run0 0 0 3 6 (71177256309250) true = box12269_11_gram43_right := by decide +kernel

private def box12269_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram43_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032))).map Grid.toRows)
private def box12269_11_gram44_run0 : Option (Grid 12) := box12269_11_gram44_run0Rows.map Grid.ofRows
private theorem box12269_11_gram44_run0_eq : (box12269_11_gram43_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032)) = box12269_11_gram44_run0 := by decide +kernel

private theorem box12269_11_gram44_run : box12269_11_gram43_left.bind (run row12269Orientation.signs 8 0xb1525132a67151205063653261326032) = box12269_11_gram44_run0 :=
  box12269_11_gram44_run0_eq

private def box12269_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram44_run0 0 0 2 8 (-55775293523446) false).map Grid.toRows)
private def box12269_11_gram44_left : Option (Grid 12) := box12269_11_gram44_leftRows.map Grid.ofRows
private theorem box12269_11_gram44_left_eq : splitChild? row12269Orientation.signs box12269_11_gram44_run0 0 0 2 8 (-55775293523446) false = box12269_11_gram44_left := by decide +kernel

private def box12269_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram44_run0 0 0 2 8 (-55775293523446) true).map Grid.toRows)
private def box12269_11_gram44_right : Option (Grid 12) := box12269_11_gram44_rightRows.map Grid.ofRows
private theorem box12269_11_gram44_right_eq : splitChild? row12269Orientation.signs box12269_11_gram44_run0 0 0 2 8 (-55775293523446) true = box12269_11_gram44_right := by decide +kernel

private def box12269_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram44_left.bind (run row12269Orientation.signs 9 0x64b986b2b632b382b321b685b285b1828132))).map Grid.toRows)
private def box12269_11_gram45_run0 : Option (Grid 12) := box12269_11_gram45_run0Rows.map Grid.ofRows
private theorem box12269_11_gram45_run0_eq : (box12269_11_gram44_left.bind (run row12269Orientation.signs 9 0x64b986b2b632b382b321b685b285b1828132)) = box12269_11_gram45_run0 := by decide +kernel

private theorem box12269_11_gram45_run : box12269_11_gram44_left.bind (run row12269Orientation.signs 9 0x64b986b2b632b382b321b685b285b1828132) = box12269_11_gram45_run0 :=
  box12269_11_gram45_run0_eq

private def box12269_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram45_run0 0 0 3 6 (48336613357174) false).map Grid.toRows)
private def box12269_11_gram45_left : Option (Grid 12) := box12269_11_gram45_leftRows.map Grid.ofRows
private theorem box12269_11_gram45_left_eq : splitChild? row12269Orientation.signs box12269_11_gram45_run0 0 0 3 6 (48336613357174) false = box12269_11_gram45_left := by decide +kernel

private def box12269_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram45_run0 0 0 3 6 (48336613357174) true).map Grid.toRows)
private def box12269_11_gram45_right : Option (Grid 12) := box12269_11_gram45_rightRows.map Grid.ofRows
private theorem box12269_11_gram45_right_eq : splitChild? row12269Orientation.signs box12269_11_gram45_run0 0 0 3 6 (48336613357174) true = box12269_11_gram45_right := by decide +kernel

private def box12269_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram45_left.bind (run row12269Orientation.signs 11 0xa271a276a19491b2b182a67192769763726381636132))).map Grid.toRows)
private def box12269_11_gram46_run0 : Option (Grid 12) := box12269_11_gram46_run0Rows.map Grid.ofRows
private theorem box12269_11_gram46_run0_eq : (box12269_11_gram45_left.bind (run row12269Orientation.signs 11 0xa271a276a19491b2b182a67192769763726381636132)) = box12269_11_gram46_run0 := by decide +kernel

private theorem box12269_11_gram46_run : box12269_11_gram45_left.bind (run row12269Orientation.signs 11 0xa271a276a19491b2b182a67192769763726381636132) = box12269_11_gram46_run0 :=
  box12269_11_gram46_run0_eq

private def box12269_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram46_run0 0 0 2 8 (-70914955082620) false).map Grid.toRows)
private def box12269_11_gram46_left : Option (Grid 12) := box12269_11_gram46_leftRows.map Grid.ofRows
private theorem box12269_11_gram46_left_eq : splitChild? row12269Orientation.signs box12269_11_gram46_run0 0 0 2 8 (-70914955082620) false = box12269_11_gram46_left := by decide +kernel

private def box12269_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram46_run0 0 0 2 8 (-70914955082620) true).map Grid.toRows)
private def box12269_11_gram46_right : Option (Grid 12) := box12269_11_gram46_rightRows.map Grid.ofRows
private theorem box12269_11_gram46_right_eq : splitChild? row12269Orientation.signs box12269_11_gram46_run0 0 0 2 8 (-70914955082620) true = box12269_11_gram46_right := by decide +kernel

private def box12269_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram46_left.bind (run row12269Orientation.signs 13 0xa3b2b3a2a241a3214296a1b2b382b1829281b285a19491828132))).map Grid.toRows)
private def box12269_11_gram47_run0 : Option (Grid 12) := box12269_11_gram47_run0Rows.map Grid.ofRows
private theorem box12269_11_gram47_run0_eq : (box12269_11_gram46_left.bind (run row12269Orientation.signs 13 0xa3b2b3a2a241a3214296a1b2b382b1829281b285a19491828132)) = box12269_11_gram47_run0 := by decide +kernel

private theorem box12269_11_gram47_run : box12269_11_gram46_left.bind (run row12269Orientation.signs 13 0xa3b2b3a2a241a3214296a1b2b382b1829281b285a19491828132) = box12269_11_gram47_run0 :=
  box12269_11_gram47_run0_eq

def box12269_11_gram47 : Tree 12 := .close 13 0xa3b2b3a2a241a3214296a1b2b382b1829281b285a19491828132
private theorem box12269_11_gram47_checked : box12269_11_gram47.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram47_run (by decide +kernel)

private def box12269_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram46_right.bind (run row12269Orientation.signs 12 0xb3a7a387a3b6b786b3868763b682b3826382876286328621))).map Grid.toRows)
private def box12269_11_gram48_run0 : Option (Grid 12) := box12269_11_gram48_run0Rows.map Grid.ofRows
private theorem box12269_11_gram48_run0_eq : (box12269_11_gram46_right.bind (run row12269Orientation.signs 12 0xb3a7a387a3b6b786b3868763b682b3826382876286328621)) = box12269_11_gram48_run0 := by decide +kernel

private theorem box12269_11_gram48_run : box12269_11_gram46_right.bind (run row12269Orientation.signs 12 0xb3a7a387a3b6b786b3868763b682b3826382876286328621) = box12269_11_gram48_run0 :=
  box12269_11_gram48_run0_eq

def box12269_11_gram48 : Tree 12 := .close 12 0xb3a7a387a3b6b786b3868763b682b3826382876286328621
private theorem box12269_11_gram48_checked : box12269_11_gram48.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram48_run (by decide +kernel)

def box12269_11_gram46 : Tree 12 := .split 11 0xa271a276a19491b2b182a67192769763726381636132 2 8 (-70914955082620) box12269_11_gram47 box12269_11_gram48
private theorem box12269_11_gram46_checked : box12269_11_gram46.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram46_run box12269_11_gram46_left_eq box12269_11_gram46_right_eq box12269_11_gram47_checked box12269_11_gram48_checked

private def box12269_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram45_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286b2858263a1b28632b132a271862164b9a2767263b6326132))).map Grid.toRows)
private def box12269_11_gram49_run0 : Option (Grid 12) := box12269_11_gram49_run0Rows.map Grid.ofRows
private theorem box12269_11_gram49_run0_eq : (box12269_11_gram45_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286b2858263a1b28632b132a271862164b9a2767263b6326132)) = box12269_11_gram49_run0 := by decide +kernel

private theorem box12269_11_gram49_run : box12269_11_gram45_right.bind (run row12269Orientation.signs 18 0xa3b2a271a241a32142969286b2858263a1b28632b132a271862164b9a2767263b6326132) = box12269_11_gram49_run0 :=
  box12269_11_gram49_run0_eq

def box12269_11_gram49 : Tree 12 := .close 18 0xa3b2a271a241a32142969286b2858263a1b28632b132a271862164b9a2767263b6326132
private theorem box12269_11_gram49_checked : box12269_11_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram49_run (by decide +kernel)

def box12269_11_gram45 : Tree 12 := .split 9 0x64b986b2b632b382b321b685b285b1828132 3 6 (48336613357174) box12269_11_gram46 box12269_11_gram49
private theorem box12269_11_gram45_checked : box12269_11_gram45.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram45_run box12269_11_gram45_left_eq box12269_11_gram45_right_eq box12269_11_gram46_checked box12269_11_gram49_checked

private def box12269_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram44_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_11_gram50_run0 : Option (Grid 12) := box12269_11_gram50_run0Rows.map Grid.ofRows
private theorem box12269_11_gram50_run0_eq : (box12269_11_gram44_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_11_gram50_run0 := by decide +kernel

private theorem box12269_11_gram50_run : box12269_11_gram44_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_11_gram50_run0 :=
  box12269_11_gram50_run0_eq

def box12269_11_gram50 : Tree 12 := .close 2 0x86528632
private theorem box12269_11_gram50_checked : box12269_11_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram50_run (by decide +kernel)

def box12269_11_gram44 : Tree 12 := .split 8 0xb1525132a67151205063653261326032 2 8 (-55775293523446) box12269_11_gram45 box12269_11_gram50
private theorem box12269_11_gram44_checked : box12269_11_gram44.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram44_run box12269_11_gram44_left_eq box12269_11_gram44_right_eq box12269_11_gram45_checked box12269_11_gram50_checked

private def box12269_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram43_right.bind (run row12269Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12269_11_gram51_run0 : Option (Grid 12) := box12269_11_gram51_run0Rows.map Grid.ofRows
private theorem box12269_11_gram51_run0_eq : (box12269_11_gram43_right.bind (run row12269Orientation.signs 1 0x6132)) = box12269_11_gram51_run0 := by decide +kernel

private theorem box12269_11_gram51_run : box12269_11_gram43_right.bind (run row12269Orientation.signs 1 0x6132) = box12269_11_gram51_run0 :=
  box12269_11_gram51_run0_eq

private def box12269_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram51_run0 0 0 2 8 (-55775293523446) false).map Grid.toRows)
private def box12269_11_gram51_left : Option (Grid 12) := box12269_11_gram51_leftRows.map Grid.ofRows
private theorem box12269_11_gram51_left_eq : splitChild? row12269Orientation.signs box12269_11_gram51_run0 0 0 2 8 (-55775293523446) false = box12269_11_gram51_left := by decide +kernel

private def box12269_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram51_run0 0 0 2 8 (-55775293523446) true).map Grid.toRows)
private def box12269_11_gram51_right : Option (Grid 12) := box12269_11_gram51_rightRows.map Grid.ofRows
private theorem box12269_11_gram51_right_eq : splitChild? row12269Orientation.signs box12269_11_gram51_run0 0 0 2 8 (-55775293523446) true = box12269_11_gram51_right := by decide +kernel

private def box12269_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram51_left.bind (run row12269Orientation.signs 5 0x86216183816386328132))).map Grid.toRows)
private def box12269_11_gram52_run0 : Option (Grid 12) := box12269_11_gram52_run0Rows.map Grid.ofRows
private theorem box12269_11_gram52_run0_eq : (box12269_11_gram51_left.bind (run row12269Orientation.signs 5 0x86216183816386328132)) = box12269_11_gram52_run0 := by decide +kernel

private theorem box12269_11_gram52_run : box12269_11_gram51_left.bind (run row12269Orientation.signs 5 0x86216183816386328132) = box12269_11_gram52_run0 :=
  box12269_11_gram52_run0_eq

def box12269_11_gram52 : Tree 12 := .close 5 0x86216183816386328132
private theorem box12269_11_gram52_checked : box12269_11_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram52_run (by decide +kernel)

private def box12269_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram51_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_11_gram53_run0 : Option (Grid 12) := box12269_11_gram53_run0Rows.map Grid.ofRows
private theorem box12269_11_gram53_run0_eq : (box12269_11_gram51_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_11_gram53_run0 := by decide +kernel

private theorem box12269_11_gram53_run : box12269_11_gram51_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_11_gram53_run0 :=
  box12269_11_gram53_run0_eq

def box12269_11_gram53 : Tree 12 := .close 3 0x816286328132
private theorem box12269_11_gram53_checked : box12269_11_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram53_run (by decide +kernel)

def box12269_11_gram51 : Tree 12 := .split 1 0x6132 2 8 (-55775293523446) box12269_11_gram52 box12269_11_gram53
private theorem box12269_11_gram51_checked : box12269_11_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram51_run box12269_11_gram51_left_eq box12269_11_gram51_right_eq box12269_11_gram52_checked box12269_11_gram53_checked

def box12269_11_gram43 : Tree 12 := .split 1 0xb285 3 6 (71177256309250) box12269_11_gram44 box12269_11_gram51
private theorem box12269_11_gram43_checked : box12269_11_gram43.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram43_run box12269_11_gram43_left_eq box12269_11_gram43_right_eq box12269_11_gram44_checked box12269_11_gram51_checked

def box12269_11_gram35 : Tree 12 := .split 15 0x321021304210321021303210213032102130321021306120321060322130 2 8 (-86054616641793) box12269_11_gram36 box12269_11_gram43
private theorem box12269_11_gram35_checked : box12269_11_gram35.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram35_run box12269_11_gram35_left_eq box12269_11_gram35_right_eq box12269_11_gram36_checked box12269_11_gram43_checked

def box12269_11_gram1 : Tree 12 := .split 0 0x0 2 3 (89969325270949) box12269_11_gram2 box12269_11_gram35
private theorem box12269_11_gram1_checked : box12269_11_gram1.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram1_run box12269_11_gram1_left_eq box12269_11_gram1_right_eq box12269_11_gram2_checked box12269_11_gram35_checked

private theorem box12269_11_gram54_run : box12269_11_gram0_right.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram0_right :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram0_right

private def box12269_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_right 0 0 2 3 (89969325270949) false).map Grid.toRows)
private def box12269_11_gram54_left : Option (Grid 12) := box12269_11_gram54_leftRows.map Grid.ofRows
private theorem box12269_11_gram54_left_eq : splitChild? row12269Orientation.signs box12269_11_gram0_right 0 0 2 3 (89969325270949) false = box12269_11_gram54_left := by decide +kernel

private def box12269_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram0_right 0 0 2 3 (89969325270949) true).map Grid.toRows)
private def box12269_11_gram54_right : Option (Grid 12) := box12269_11_gram54_rightRows.map Grid.ofRows
private theorem box12269_11_gram54_right_eq : splitChild? row12269Orientation.signs box12269_11_gram0_right 0 0 2 3 (89969325270949) true = box12269_11_gram54_right := by decide +kernel

private def box12269_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram54_left.bind (run row12269Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12269_11_gram55_run0 : Option (Grid 12) := box12269_11_gram55_run0Rows.map Grid.ofRows
private theorem box12269_11_gram55_run0_eq : (box12269_11_gram54_left.bind (run row12269Orientation.signs 1 0x6032)) = box12269_11_gram55_run0 := by decide +kernel

private theorem box12269_11_gram55_run : box12269_11_gram54_left.bind (run row12269Orientation.signs 1 0x6032) = box12269_11_gram55_run0 :=
  box12269_11_gram55_run0_eq

private def box12269_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram55_run0 0 0 2 8 (-89969324970445) false).map Grid.toRows)
private def box12269_11_gram55_left : Option (Grid 12) := box12269_11_gram55_leftRows.map Grid.ofRows
private theorem box12269_11_gram55_left_eq : splitChild? row12269Orientation.signs box12269_11_gram55_run0 0 0 2 8 (-89969324970445) false = box12269_11_gram55_left := by decide +kernel

private def box12269_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram55_run0 0 0 2 8 (-89969324970445) true).map Grid.toRows)
private def box12269_11_gram55_right : Option (Grid 12) := box12269_11_gram55_rightRows.map Grid.ofRows
private theorem box12269_11_gram55_right_eq : splitChild? row12269Orientation.signs box12269_11_gram55_run0 0 0 2 8 (-89969324970445) true = box12269_11_gram55_right := by decide +kernel

private def box12269_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram55_left.bind (run row12269Orientation.signs 30 0x32b8b386b183b68265828162863261322130612032b8b38682b5b285b6828632213032b8b386b68282b5b285b652863282b5b2856582863282b5b285))).map Grid.toRows)
private def box12269_11_gram56_run0 : Option (Grid 12) := box12269_11_gram56_run0Rows.map Grid.ofRows
private theorem box12269_11_gram56_run0_eq : (box12269_11_gram55_left.bind (run row12269Orientation.signs 30 0x32b8b386b183b68265828162863261322130612032b8b38682b5b285b6828632213032b8b386b68282b5b285b652863282b5b2856582863282b5b285)) = box12269_11_gram56_run0 := by decide +kernel

private theorem box12269_11_gram56_run : box12269_11_gram55_left.bind (run row12269Orientation.signs 30 0x32b8b386b183b68265828162863261322130612032b8b38682b5b285b6828632213032b8b386b68282b5b285b652863282b5b2856582863282b5b285) = box12269_11_gram56_run0 :=
  box12269_11_gram56_run0_eq

private def box12269_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram56_run0 0 0 3 6 (162539828117554) false).map Grid.toRows)
private def box12269_11_gram56_left : Option (Grid 12) := box12269_11_gram56_leftRows.map Grid.ofRows
private theorem box12269_11_gram56_left_eq : splitChild? row12269Orientation.signs box12269_11_gram56_run0 0 0 3 6 (162539828117554) false = box12269_11_gram56_left := by decide +kernel

private def box12269_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram56_run0 0 0 3 6 (162539828117554) true).map Grid.toRows)
private def box12269_11_gram56_right : Option (Grid 12) := box12269_11_gram56_rightRows.map Grid.ofRows
private theorem box12269_11_gram56_right_eq : splitChild? row12269Orientation.signs box12269_11_gram56_run0 0 0 3 6 (162539828117554) true = box12269_11_gram56_right := by decide +kernel

private def box12269_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram56_left.bind (run row12269Orientation.signs 16 0xb182b172b1328130213032b8b386726381628062b65286526532613260322130))).map Grid.toRows)
private def box12269_11_gram57_run0 : Option (Grid 12) := box12269_11_gram57_run0Rows.map Grid.ofRows
private theorem box12269_11_gram57_run0_eq : (box12269_11_gram56_left.bind (run row12269Orientation.signs 16 0xb182b172b1328130213032b8b386726381628062b65286526532613260322130)) = box12269_11_gram57_run0 := by decide +kernel

private theorem box12269_11_gram57_run : box12269_11_gram56_left.bind (run row12269Orientation.signs 16 0xb182b172b1328130213032b8b386726381628062b65286526532613260322130) = box12269_11_gram57_run0 :=
  box12269_11_gram57_run0_eq

def box12269_11_gram57 : Tree 12 := .close 16 0xb182b172b1328130213032b8b386726381628062b65286526532613260322130
private theorem box12269_11_gram57_checked : box12269_11_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram57_run (by decide +kernel)

private def box12269_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram56_right.bind (run row12269Orientation.signs 7 0x632032b8b386b682608286326032))).map Grid.toRows)
private def box12269_11_gram58_run0 : Option (Grid 12) := box12269_11_gram58_run0Rows.map Grid.ofRows
private theorem box12269_11_gram58_run0_eq : (box12269_11_gram56_right.bind (run row12269Orientation.signs 7 0x632032b8b386b682608286326032)) = box12269_11_gram58_run0 := by decide +kernel

private theorem box12269_11_gram58_run : box12269_11_gram56_right.bind (run row12269Orientation.signs 7 0x632032b8b386b682608286326032) = box12269_11_gram58_run0 :=
  box12269_11_gram58_run0_eq

def box12269_11_gram58 : Tree 12 := .close 7 0x632032b8b386b682608286326032
private theorem box12269_11_gram58_checked : box12269_11_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram58_run (by decide +kernel)

def box12269_11_gram56 : Tree 12 := .split 30 0x32b8b386b183b68265828162863261322130612032b8b38682b5b285b6828632213032b8b386b68282b5b285b652863282b5b2856582863282b5b285 3 6 (162539828117554) box12269_11_gram57 box12269_11_gram58
private theorem box12269_11_gram56_checked : box12269_11_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram56_run box12269_11_gram56_left_eq box12269_11_gram56_right_eq box12269_11_gram57_checked box12269_11_gram58_checked

private theorem box12269_11_gram59_run : box12269_11_gram55_right.bind (run row12269Orientation.signs 0 0x0) = box12269_11_gram55_right :=
  run_from_zero row12269Orientation.signs 0 box12269_11_gram55_right

private def box12269_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram55_right 0 0 3 6 (162539828117554) false).map Grid.toRows)
private def box12269_11_gram59_left : Option (Grid 12) := box12269_11_gram59_leftRows.map Grid.ofRows
private theorem box12269_11_gram59_left_eq : splitChild? row12269Orientation.signs box12269_11_gram55_right 0 0 3 6 (162539828117554) false = box12269_11_gram59_left := by decide +kernel

private def box12269_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram55_right 0 0 3 6 (162539828117554) true).map Grid.toRows)
private def box12269_11_gram59_right : Option (Grid 12) := box12269_11_gram59_rightRows.map Grid.ofRows
private theorem box12269_11_gram59_right_eq : splitChild? row12269Orientation.signs box12269_11_gram55_right 0 0 3 6 (162539828117554) true = box12269_11_gram59_right := by decide +kernel

private def box12269_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram59_left.bind (run row12269Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12269_11_gram60_run0 : Option (Grid 12) := box12269_11_gram60_run0Rows.map Grid.ofRows
private theorem box12269_11_gram60_run0_eq : (box12269_11_gram59_left.bind (run row12269Orientation.signs 1 0x6130)) = box12269_11_gram60_run0 := by decide +kernel

private theorem box12269_11_gram60_run : box12269_11_gram59_left.bind (run row12269Orientation.signs 1 0x6130) = box12269_11_gram60_run0 :=
  box12269_11_gram60_run0_eq

private def box12269_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram60_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box12269_11_gram60_left : Option (Grid 12) := box12269_11_gram60_leftRows.map Grid.ofRows
private theorem box12269_11_gram60_left_eq : splitChild? row12269Orientation.signs box12269_11_gram60_run0 0 0 2 3 (57732647838023) false = box12269_11_gram60_left := by decide +kernel

private def box12269_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram60_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box12269_11_gram60_right : Option (Grid 12) := box12269_11_gram60_rightRows.map Grid.ofRows
private theorem box12269_11_gram60_right_eq : splitChild? row12269Orientation.signs box12269_11_gram60_run0 0 0 2 3 (57732647838023) true = box12269_11_gram60_right := by decide +kernel

private def box12269_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram60_left.bind (run row12269Orientation.signs 13 0x6052653250323210658321838163613086206082863260322130))).map Grid.toRows)
private def box12269_11_gram61_run0 : Option (Grid 12) := box12269_11_gram61_run0Rows.map Grid.ofRows
private theorem box12269_11_gram61_run0_eq : (box12269_11_gram60_left.bind (run row12269Orientation.signs 13 0x6052653250323210658321838163613086206082863260322130)) = box12269_11_gram61_run0 := by decide +kernel

private theorem box12269_11_gram61_run : box12269_11_gram60_left.bind (run row12269Orientation.signs 13 0x6052653250323210658321838163613086206082863260322130) = box12269_11_gram61_run0 :=
  box12269_11_gram61_run0_eq

def box12269_11_gram61 : Tree 12 := .close 13 0x6052653250323210658321838163613086206082863260322130
private theorem box12269_11_gram61_checked : box12269_11_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram61_run (by decide +kernel)

private def box12269_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram60_right.bind (run row12269Orientation.signs 8 0x21838162823121838162863261322130))).map Grid.toRows)
private def box12269_11_gram62_run0 : Option (Grid 12) := box12269_11_gram62_run0Rows.map Grid.ofRows
private theorem box12269_11_gram62_run0_eq : (box12269_11_gram60_right.bind (run row12269Orientation.signs 8 0x21838162823121838162863261322130)) = box12269_11_gram62_run0 := by decide +kernel

private theorem box12269_11_gram62_run : box12269_11_gram60_right.bind (run row12269Orientation.signs 8 0x21838162823121838162863261322130) = box12269_11_gram62_run0 :=
  box12269_11_gram62_run0_eq

def box12269_11_gram62 : Tree 12 := .close 8 0x21838162823121838162863261322130
private theorem box12269_11_gram62_checked : box12269_11_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram62_run (by decide +kernel)

def box12269_11_gram60 : Tree 12 := .split 1 0x6130 2 3 (57732647838023) box12269_11_gram61 box12269_11_gram62
private theorem box12269_11_gram60_checked : box12269_11_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram60_run box12269_11_gram60_left_eq box12269_11_gram60_right_eq box12269_11_gram61_checked box12269_11_gram62_checked

private def box12269_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram59_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630))).map Grid.toRows)
private def box12269_11_gram63_run0 : Option (Grid 12) := box12269_11_gram63_run0Rows.map Grid.ofRows
private theorem box12269_11_gram63_run0_eq : (box12269_11_gram59_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630)) = box12269_11_gram63_run0 := by decide +kernel

private theorem box12269_11_gram63_run : box12269_11_gram59_right.bind (run row12269Orientation.signs 8 0x62808260863086206082806260328630) = box12269_11_gram63_run0 :=
  box12269_11_gram63_run0_eq

def box12269_11_gram63 : Tree 12 := .close 8 0x62808260863086206082806260328630
private theorem box12269_11_gram63_checked : box12269_11_gram63.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram63_run (by decide +kernel)

def box12269_11_gram59 : Tree 12 := .split 0 0x0 3 6 (162539828117554) box12269_11_gram60 box12269_11_gram63
private theorem box12269_11_gram59_checked : box12269_11_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram59_run box12269_11_gram59_left_eq box12269_11_gram59_right_eq box12269_11_gram60_checked box12269_11_gram63_checked

def box12269_11_gram55 : Tree 12 := .split 1 0x6032 2 8 (-89969324970445) box12269_11_gram56 box12269_11_gram59
private theorem box12269_11_gram55_checked : box12269_11_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box12269_11_gram55_run box12269_11_gram55_left_eq box12269_11_gram55_right_eq box12269_11_gram56_checked box12269_11_gram59_checked

private def box12269_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram54_right.bind (run row12269Orientation.signs 18 0x703272617132613272617132726121303210613221303210213061203210213032102130))).map Grid.toRows)
private def box12269_11_gram64_run0 : Option (Grid 12) := box12269_11_gram64_run0Rows.map Grid.ofRows
private theorem box12269_11_gram64_run0_eq : (box12269_11_gram54_right.bind (run row12269Orientation.signs 18 0x703272617132613272617132726121303210613221303210213061203210213032102130)) = box12269_11_gram64_run0 := by decide +kernel

private theorem box12269_11_gram64_run : box12269_11_gram54_right.bind (run row12269Orientation.signs 18 0x703272617132613272617132726121303210613221303210213061203210213032102130) = box12269_11_gram64_run0 :=
  box12269_11_gram64_run0_eq

private def box12269_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram64_run0 0 0 2 8 (-85425995648944) false).map Grid.toRows)
private def box12269_11_gram64_left : Option (Grid 12) := box12269_11_gram64_leftRows.map Grid.ofRows
private theorem box12269_11_gram64_left_eq : splitChild? row12269Orientation.signs box12269_11_gram64_run0 0 0 2 8 (-85425995648944) false = box12269_11_gram64_left := by decide +kernel

private def box12269_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_11_gram64_run0 0 0 2 8 (-85425995648944) true).map Grid.toRows)
private def box12269_11_gram64_right : Option (Grid 12) := box12269_11_gram64_rightRows.map Grid.ofRows
private theorem box12269_11_gram64_right_eq : splitChild? row12269Orientation.signs box12269_11_gram64_run0 0 0 2 8 (-85425995648944) true = box12269_11_gram64_right := by decide +kernel

private def box12269_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram64_left.bind (run row12269Orientation.signs 8 0x217371b2b1828162863282b5b2858231))).map Grid.toRows)
private def box12269_11_gram65_run0 : Option (Grid 12) := box12269_11_gram65_run0Rows.map Grid.ofRows
private theorem box12269_11_gram65_run0_eq : (box12269_11_gram64_left.bind (run row12269Orientation.signs 8 0x217371b2b1828162863282b5b2858231)) = box12269_11_gram65_run0 := by decide +kernel

private theorem box12269_11_gram65_run : box12269_11_gram64_left.bind (run row12269Orientation.signs 8 0x217371b2b1828162863282b5b2858231) = box12269_11_gram65_run0 :=
  box12269_11_gram65_run0_eq

def box12269_11_gram65 : Tree 12 := .close 8 0x217371b2b1828162863282b5b2858231
private theorem box12269_11_gram65_checked : box12269_11_gram65.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box12269_11_gram65_run (by decide +kernel)

private def box12269_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_11_gram64_right.bind (run row12269Orientation.signs 6 0x816281328673827387218170))).map Grid.toRows)
private def box12269_11_gram66_run0 : Option (Grid 12) := box12269_11_gram66_run0Rows.map Grid.ofRows
private theorem box12269_11_gram66_run0_eq : (box12269_11_gram64_right.bind (run row12269Orientation.signs 6 0x816281328673827387218170)) = box12269_11_gram66_run0 := by decide +kernel

private theorem box12269_11_gram66_run : box12269_11_gram64_right.bind (run row12269Orientation.signs 6 0x816281328673827387218170) = box12269_11_gram66_run0 :=
  box12269_11_gram66_run0_eq

def box12269_11_gram66 : Tree 12 := .close 6 0x816281328673827387218170
private theorem box12269_11_gram66_checked : box12269_11_gram66.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box12269_11_gram66_run (by decide +kernel)

def box12269_11_gram64 : Tree 12 := .split 18 0x703272617132613272617132726121303210613221303210213061203210213032102130 2 8 (-85425995648944) box12269_11_gram65 box12269_11_gram66
private theorem box12269_11_gram64_checked : box12269_11_gram64.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram64_run box12269_11_gram64_left_eq box12269_11_gram64_right_eq box12269_11_gram65_checked box12269_11_gram66_checked

def box12269_11_gram54 : Tree 12 := .split 0 0x0 2 3 (89969325270949) box12269_11_gram55 box12269_11_gram64
private theorem box12269_11_gram54_checked : box12269_11_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12269_11_gram54_run box12269_11_gram54_left_eq box12269_11_gram54_right_eq box12269_11_gram55_checked box12269_11_gram64_checked

def box12269_11_gram0 : Tree 12 := .split 2 0x3210b1a4 3 6 (116858542213402) box12269_11_gram1 box12269_11_gram54
private theorem box12269_11_gram0_checked : box12269_11_gram0.checkToFrom row12269Orientation.signs (fun _ => false) box12269_11_start = true :=
  Tree.checkToFrom_split_eq box12269_11_gram0_run box12269_11_gram0_left_eq box12269_11_gram0_right_eq box12269_11_gram1_checked box12269_11_gram54_checked

def box12269_11 : CoherenceTree 12 := .box box12269_11_gram0

theorem box12269_11_checked : box12269_11.withAngles row12269Pattern row12269Orientation.signs row12269Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12269Pattern) (s := row12269Orientation.signs) (cuts := row12269Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box12269_11_gram0)
    box12269_11_start_eq box12269_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
