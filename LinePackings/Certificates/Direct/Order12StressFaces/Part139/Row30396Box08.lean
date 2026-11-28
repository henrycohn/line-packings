module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30396_8_start : Option (Grid 12) := box30396_8_startRows.map Grid.ofRows
private theorem box30396_8_start_eq : (some (angleStart row30396Pattern row30396Cuts (207482242207841, 207851678114774))) = box30396_8_start := by decide +kernel

private def box30396_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8b697a2637263a063))).map Grid.toRows)
private def box30396_8_gram0_run0 : Option (Grid 12) := box30396_8_gram0_run0Rows.map Grid.ofRows
private theorem box30396_8_gram0_run0_eq : (box30396_8_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8b697a2637263a063)) = box30396_8_gram0_run0 := by decide +kernel

private theorem box30396_8_gram0_run : box30396_8_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8b697a2637263a063) = box30396_8_gram0_run0 :=
  box30396_8_gram0_run0_eq

private def box30396_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram0_run0 0 0 0 6 (69426939212290) false).map Grid.toRows)
private def box30396_8_gram0_left : Option (Grid 12) := box30396_8_gram0_leftRows.map Grid.ofRows
private theorem box30396_8_gram0_left_eq : splitChild? row30396Orientation.signs box30396_8_gram0_run0 0 0 0 6 (69426939212290) false = box30396_8_gram0_left := by decide +kernel

private def box30396_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram0_run0 0 0 0 6 (69426939212290) true).map Grid.toRows)
private def box30396_8_gram0_right : Option (Grid 12) := box30396_8_gram0_rightRows.map Grid.ofRows
private theorem box30396_8_gram0_right_eq : splitChild? row30396Orientation.signs box30396_8_gram0_run0 0 0 0 6 (69426939212290) true = box30396_8_gram0_right := by decide +kernel

private def box30396_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram0_left.bind (run row30396Orientation.signs 6 0x914040818093906390866120))).map Grid.toRows)
private def box30396_8_gram1_run0 : Option (Grid 12) := box30396_8_gram1_run0Rows.map Grid.ofRows
private theorem box30396_8_gram1_run0_eq : (box30396_8_gram0_left.bind (run row30396Orientation.signs 6 0x914040818093906390866120)) = box30396_8_gram1_run0 := by decide +kernel

private theorem box30396_8_gram1_run : box30396_8_gram0_left.bind (run row30396Orientation.signs 6 0x914040818093906390866120) = box30396_8_gram1_run0 :=
  box30396_8_gram1_run0_eq

private def box30396_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram1_run0 0 0 0 6 (46916329038270) false).map Grid.toRows)
private def box30396_8_gram1_left : Option (Grid 12) := box30396_8_gram1_leftRows.map Grid.ofRows
private theorem box30396_8_gram1_left_eq : splitChild? row30396Orientation.signs box30396_8_gram1_run0 0 0 0 6 (46916329038270) false = box30396_8_gram1_left := by decide +kernel

private def box30396_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram1_run0 0 0 0 6 (46916329038270) true).map Grid.toRows)
private def box30396_8_gram1_right : Option (Grid 12) := box30396_8_gram1_rightRows.map Grid.ofRows
private theorem box30396_8_gram1_right_eq : splitChild? row30396Orientation.signs box30396_8_gram1_run0 0 0 0 6 (46916329038270) true = box30396_8_gram1_right := by decide +kernel

private def box30396_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram1_left.bind (run row30396Orientation.signs 15 0x42a6b0413180a2603160439671b5b195a081408164809180618080939063))).map Grid.toRows)
private def box30396_8_gram2_run0 : Option (Grid 12) := box30396_8_gram2_run0Rows.map Grid.ofRows
private theorem box30396_8_gram2_run0_eq : (box30396_8_gram1_left.bind (run row30396Orientation.signs 15 0x42a6b0413180a2603160439671b5b195a081408164809180618080939063)) = box30396_8_gram2_run0 := by decide +kernel

private theorem box30396_8_gram2_run : box30396_8_gram1_left.bind (run row30396Orientation.signs 15 0x42a6b0413180a2603160439671b5b195a081408164809180618080939063) = box30396_8_gram2_run0 :=
  box30396_8_gram2_run0_eq

private def box30396_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram2_run0 0 0 0 6 (35661023951260) false).map Grid.toRows)
private def box30396_8_gram2_left : Option (Grid 12) := box30396_8_gram2_leftRows.map Grid.ofRows
private theorem box30396_8_gram2_left_eq : splitChild? row30396Orientation.signs box30396_8_gram2_run0 0 0 0 6 (35661023951260) false = box30396_8_gram2_left := by decide +kernel

private def box30396_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram2_run0 0 0 0 6 (35661023951260) true).map Grid.toRows)
private def box30396_8_gram2_right : Option (Grid 12) := box30396_8_gram2_rightRows.map Grid.ofRows
private theorem box30396_8_gram2_right_eq : splitChild? row30396Orientation.signs box30396_8_gram2_run0 0 0 0 6 (35661023951260) true = box30396_8_gram2_right := by decide +kernel

private def box30396_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram2_left.bind (run row30396Orientation.signs 32 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b3607160706376a1b0417160b62070b971b5406376a1a361b041b190648043803160713070634063b092b041439064806180316076a3809390634063a36164806180))).map Grid.toRows)
private def box30396_8_gram3_run0 : Option (Grid 12) := box30396_8_gram3_run0Rows.map Grid.ofRows
private theorem box30396_8_gram3_run0_eq : (box30396_8_gram2_left.bind (run row30396Orientation.signs 32 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b3607160706376a1b0417160b62070b971b5406376a1a361b041b190648043803160713070634063b092b041439064806180316076a3809390634063a36164806180)) = box30396_8_gram3_run0 := by decide +kernel

private def box30396_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram3_run0.bind (run row30396Orientation.signs 32 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b360))).map Grid.toRows)
private def box30396_8_gram3_run32 : Option (Grid 12) := box30396_8_gram3_run32Rows.map Grid.ofRows
private theorem box30396_8_gram3_run32_eq : (box30396_8_gram3_run0.bind (run row30396Orientation.signs 32 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b360)) = box30396_8_gram3_run32 := by decide +kernel

private def box30396_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram3_run32.bind (run row30396Orientation.signs 30 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360))).map Grid.toRows)
private def box30396_8_gram3_run64 : Option (Grid 12) := box30396_8_gram3_run64Rows.map Grid.ofRows
private theorem box30396_8_gram3_run64_eq : (box30396_8_gram3_run32.bind (run row30396Orientation.signs 30 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360)) = box30396_8_gram3_run64 := by decide +kernel

private theorem box30396_8_gram3_run : box30396_8_gram2_left.bind (run row30396Orientation.signs 94 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b3607160706376a1b0417160b62070b971b5406376a1a361b041b190648043803160713070634063b092b041439064806180316076a3809390634063a36164806180) = box30396_8_gram3_run64 :=
  run_from_eq row30396Orientation.signs 32 62 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b3607160706376a1b0417160b62070b971b5406376a1a361b041b190648043803160713070634063b092b041439064806180316076a3809390634063a36164806180 box30396_8_gram3_run0_eq (run_from_eq row30396Orientation.signs 32 30 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b360 box30396_8_gram3_run32_eq (box30396_8_gram3_run64_eq))

private def box30396_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram3_run64 0 0 0 6 (30033371407755) false).map Grid.toRows)
private def box30396_8_gram3_left : Option (Grid 12) := box30396_8_gram3_leftRows.map Grid.ofRows
private theorem box30396_8_gram3_left_eq : splitChild? row30396Orientation.signs box30396_8_gram3_run64 0 0 0 6 (30033371407755) false = box30396_8_gram3_left := by decide +kernel

private def box30396_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram3_run64 0 0 0 6 (30033371407755) true).map Grid.toRows)
private def box30396_8_gram3_right : Option (Grid 12) := box30396_8_gram3_rightRows.map Grid.ofRows
private theorem box30396_8_gram3_right_eq : splitChild? row30396Orientation.signs box30396_8_gram3_run64 0 0 0 6 (30033371407755) true = box30396_8_gram3_right := by decide +kernel

private def box30396_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram3_left.bind (run row30396Orientation.signs 32 0xb67376a16180b3607160b630763070b9b3a7b097a1b471b4b6a4809397837483ba738763b16390637063ba4376a1a361643161808760b360716031607630b620))).map Grid.toRows)
private def box30396_8_gram4_run0 : Option (Grid 12) := box30396_8_gram4_run0Rows.map Grid.ofRows
private theorem box30396_8_gram4_run0_eq : (box30396_8_gram3_left.bind (run row30396Orientation.signs 32 0xb67376a16180b3607160b630763070b9b3a7b097a1b471b4b6a4809397837483ba738763b16390637063ba4376a1a361643161808760b360716031607630b620)) = box30396_8_gram4_run0 := by decide +kernel

private theorem box30396_8_gram4_run : box30396_8_gram3_left.bind (run row30396Orientation.signs 32 0xb67376a16180b3607160b630763070b9b3a7b097a1b471b4b6a4809397837483ba738763b16390637063ba4376a1a361643161808760b360716031607630b620) = box30396_8_gram4_run0 :=
  box30396_8_gram4_run0_eq

def box30396_8_gram4 : Tree 12 := .close 32 0xb67376a16180b3607160b630763070b9b3a7b097a1b471b4b6a4809397837483ba738763b16390637063ba4376a1a361643161808760b360716031607630b620
private theorem box30396_8_gram4_checked : box30396_8_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30396_8_gram4_run (by decide +kernel)

private def box30396_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram3_right.bind (run row30396Orientation.signs 20 0x60a770a6706376a1a06161807160763070b971b4a08480939783748387639063706376a161808760))).map Grid.toRows)
private def box30396_8_gram5_run0 : Option (Grid 12) := box30396_8_gram5_run0Rows.map Grid.ofRows
private theorem box30396_8_gram5_run0_eq : (box30396_8_gram3_right.bind (run row30396Orientation.signs 20 0x60a770a6706376a1a06161807160763070b971b4a08480939783748387639063706376a161808760)) = box30396_8_gram5_run0 := by decide +kernel

private theorem box30396_8_gram5_run : box30396_8_gram3_right.bind (run row30396Orientation.signs 20 0x60a770a6706376a1a06161807160763070b971b4a08480939783748387639063706376a161808760) = box30396_8_gram5_run0 :=
  box30396_8_gram5_run0_eq

def box30396_8_gram5 : Tree 12 := .close 20 0x60a770a6706376a1a06161807160763070b971b4a08480939783748387639063706376a161808760
private theorem box30396_8_gram5_checked : box30396_8_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30396_8_gram5_run (by decide +kernel)

def box30396_8_gram3 : Tree 12 := .split 94 0xb3a7ba43b360b6a4ba73ba43b360b3a7b097a376b6a4ba737063ba4376a1b3607160b3a7b6a4ba737063ba43b360b3a7a376b6a4ba73ba4376a1b360716070b9b3a7b097a376b6a4ba737063ba4376a1b041b3607160b3a7a376b6a470634063ba4376a1b0414380b3607160b6a470634063ba4376a164804380b3607160706376a1b0417160b62070b971b5406376a1a361b041b190648043803160713070634063b092b041439064806180316076a3809390634063a36164806180 0 6 (30033371407755) box30396_8_gram4 box30396_8_gram5
private theorem box30396_8_gram3_checked : box30396_8_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30396_8_gram3_run box30396_8_gram3_left_eq box30396_8_gram3_right_eq box30396_8_gram4_checked box30396_8_gram5_checked

private def box30396_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram2_right.bind (run row30396Orientation.signs 32 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a17160706376a1716071b5b163706376a17160b3a771b5b6a4ba43b39276a1a361b1909180618031607130928676a380938263906370638243b092a3616180926032603160))).map Grid.toRows)
private def box30396_8_gram6_run0 : Option (Grid 12) := box30396_8_gram6_run0Rows.map Grid.ofRows
private theorem box30396_8_gram6_run0_eq : (box30396_8_gram2_right.bind (run row30396Orientation.signs 32 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a17160706376a1716071b5b163706376a17160b3a771b5b6a4ba43b39276a1a361b1909180618031607130928676a380938263906370638243b092a3616180926032603160)) = box30396_8_gram6_run0 := by decide +kernel

private def box30396_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram6_run0.bind (run row30396Orientation.signs 18 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a171607063))).map Grid.toRows)
private def box30396_8_gram6_run32 : Option (Grid 12) := box30396_8_gram6_run32Rows.map Grid.ofRows
private theorem box30396_8_gram6_run32_eq : (box30396_8_gram6_run0.bind (run row30396Orientation.signs 18 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a171607063)) = box30396_8_gram6_run32 := by decide +kernel

private theorem box30396_8_gram6_run : box30396_8_gram2_right.bind (run row30396Orientation.signs 50 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a17160706376a1716071b5b163706376a17160b3a771b5b6a4ba43b39276a1a361b1909180618031607130928676a380938263906370638243b092a3616180926032603160) = box30396_8_gram6_run32 :=
  run_from_eq row30396Orientation.signs 32 18 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a17160706376a1716071b5b163706376a17160b3a771b5b6a4ba43b39276a1a361b1909180618031607130928676a380938263906370638243b092a3616180926032603160 box30396_8_gram6_run0_eq (box30396_8_gram6_run32_eq)

def box30396_8_gram6 : Tree 12 := .close 50 0x63a7763272b997838763726376a1873071b57063759276a171607263706376a17160706376a1716071b5b163706376a17160b3a771b5b6a4ba43b39276a1a361b1909180618031607130928676a380938263906370638243b092a3616180926032603160
private theorem box30396_8_gram6_checked : box30396_8_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30396_8_gram6_run (by decide +kernel)

def box30396_8_gram2 : Tree 12 := .split 15 0x42a6b0413180a2603160439671b5b195a081408164809180618080939063 0 6 (35661023951260) box30396_8_gram3 box30396_8_gram6
private theorem box30396_8_gram2_checked : box30396_8_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_8_gram2_run box30396_8_gram2_left_eq box30396_8_gram2_right_eq box30396_8_gram3_checked box30396_8_gram6_checked

private def box30396_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram1_right.bind (run row30396Orientation.signs 14 0x6592928671b5b1959180618082608293809382639063706332607630))).map Grid.toRows)
private def box30396_8_gram7_run0 : Option (Grid 12) := box30396_8_gram7_run0Rows.map Grid.ofRows
private theorem box30396_8_gram7_run0_eq : (box30396_8_gram1_right.bind (run row30396Orientation.signs 14 0x6592928671b5b1959180618082608293809382639063706332607630)) = box30396_8_gram7_run0 := by decide +kernel

private theorem box30396_8_gram7_run : box30396_8_gram1_right.bind (run row30396Orientation.signs 14 0x6592928671b5b1959180618082608293809382639063706332607630) = box30396_8_gram7_run0 :=
  box30396_8_gram7_run0_eq

private def box30396_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram7_run0 0 0 0 6 (58171634125280) false).map Grid.toRows)
private def box30396_8_gram7_left : Option (Grid 12) := box30396_8_gram7_leftRows.map Grid.ofRows
private theorem box30396_8_gram7_left_eq : splitChild? row30396Orientation.signs box30396_8_gram7_run0 0 0 0 6 (58171634125280) false = box30396_8_gram7_left := by decide +kernel

private def box30396_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram7_run0 0 0 0 6 (58171634125280) true).map Grid.toRows)
private def box30396_8_gram7_right : Option (Grid 12) := box30396_8_gram7_rightRows.map Grid.ofRows
private theorem box30396_8_gram7_right_eq : splitChild? row30396Orientation.signs box30396_8_gram7_run0 0 0 0 6 (58171634125280) true = box30396_8_gram7_right := by decide +kernel

private def box30396_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram7_left.bind (run row30396Orientation.signs 32 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160b3a7508671b5b195b6a45093ba43b8926592b3925392b092b63276a14081a361b0517190648091806180713072b992865086809382639063b392506232603160))).map Grid.toRows)
private def box30396_8_gram8_run0 : Option (Grid 12) := box30396_8_gram8_run0Rows.map Grid.ofRows
private theorem box30396_8_gram8_run0_eq : (box30396_8_gram7_left.bind (run row30396Orientation.signs 32 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160b3a7508671b5b195b6a45093ba43b8926592b3925392b092b63276a14081a361b0517190648091806180713072b992865086809382639063b392506232603160)) = box30396_8_gram8_run0 := by decide +kernel

private def box30396_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram8_run0.bind (run row30396Orientation.signs 32 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160))).map Grid.toRows)
private def box30396_8_gram8_run32 : Option (Grid 12) := box30396_8_gram8_run32Rows.map Grid.ofRows
private theorem box30396_8_gram8_run32_eq : (box30396_8_gram8_run0.bind (run row30396Orientation.signs 32 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160)) = box30396_8_gram8_run32 := by decide +kernel

private def box30396_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram8_run32.bind (run row30396Orientation.signs 26 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b57263706375929732))).map Grid.toRows)
private def box30396_8_gram8_run64 : Option (Grid 12) := box30396_8_gram8_run64Rows.map Grid.ofRows
private theorem box30396_8_gram8_run64_eq : (box30396_8_gram8_run32.bind (run row30396Orientation.signs 26 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b57263706375929732)) = box30396_8_gram8_run64 := by decide +kernel

private theorem box30396_8_gram8_run : box30396_8_gram7_left.bind (run row30396Orientation.signs 90 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160b3a7508671b5b195b6a45093ba43b8926592b3925392b092b63276a14081a361b0517190648091806180713072b992865086809382639063b392506232603160) = box30396_8_gram8_run64 :=
  run_from_eq row30396Orientation.signs 32 58 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160b3a7508671b5b195b6a45093ba43b8926592b3925392b092b63276a14081a361b0517190648091806180713072b992865086809382639063b392506232603160 box30396_8_gram8_run0_eq (run_from_eq row30396Orientation.signs 32 26 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160 box30396_8_gram8_run32_eq (box30396_8_gram8_run64_eq))

def box30396_8_gram8 : Tree 12 := .close 90 0x92b7b2859783b87387637263763287a176a1716072b971b57263706375929732763276a1716075b972b971b5726370637592973276a1b1607160b09771b57263706376a1b1607160b09771b57063b63276a1b051b1607160b3a771b5b6a47063ba435062b63276a1a361b0516480b16071603160b3a7508671b5b195b6a45093ba43b8926592b3925392b092b63276a14081a361b0517190648091806180713072b992865086809382639063b392506232603160
private theorem box30396_8_gram8_checked : box30396_8_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30396_8_gram8_run (by decide +kernel)

private def box30396_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram7_right.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b772637063ba43b892b392b092b632713276a1b051713072b9b2957132a3613160216095866592b392539265825062618072b992862186508680938263906370633260))).map Grid.toRows)
private def box30396_8_gram9_run0 : Option (Grid 12) := box30396_8_gram9_run0Rows.map Grid.ofRows
private theorem box30396_8_gram9_run0_eq : (box30396_8_gram7_right.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b772637063ba43b892b392b092b632713276a1b051713072b9b2957132a3613160216095866592b392539265825062618072b992862186508680938263906370633260)) = box30396_8_gram9_run0 := by decide +kernel

private def box30396_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram9_run0.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b77263))).map Grid.toRows)
private def box30396_8_gram9_run32 : Option (Grid 12) := box30396_8_gram9_run32Rows.map Grid.ofRows
private theorem box30396_8_gram9_run32_eq : (box30396_8_gram9_run0.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b77263)) = box30396_8_gram9_run32 := by decide +kernel

private def box30396_8_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram9_run32.bind (run row30396Orientation.signs 7 0xb285b8757583b873b27387637263))).map Grid.toRows)
private def box30396_8_gram9_run64 : Option (Grid 12) := box30396_8_gram9_run64Rows.map Grid.ofRows
private theorem box30396_8_gram9_run64_eq : (box30396_8_gram9_run32.bind (run row30396Orientation.signs 7 0xb285b8757583b873b27387637263)) = box30396_8_gram9_run64 := by decide +kernel

private theorem box30396_8_gram9_run : box30396_8_gram7_right.bind (run row30396Orientation.signs 71 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b772637063ba43b892b392b092b632713276a1b051713072b9b2957132a3613160216095866592b392539265825062618072b992862186508680938263906370633260) = box30396_8_gram9_run64 :=
  run_from_eq row30396Orientation.signs 32 39 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b772637063ba43b892b392b092b632713276a1b051713072b9b2957132a3613160216095866592b392539265825062618072b992862186508680938263906370633260 box30396_8_gram9_run0_eq (run_from_eq row30396Orientation.signs 32 7 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b77263 box30396_8_gram9_run32_eq (box30396_8_gram9_run64_eq))

def box30396_8_gram9 : Tree 12 := .close 71 0xb285b8757583b873b27387637263b392b372763287a176a1716071b5b285b8a4726370637592ba329732763276a1b160716075b972b9b097b673a273a263726370639732763276a17160a3b772637063ba43b892b392b092b632713276a1b051713072b9b2957132a3613160216095866592b392539265825062618072b992862186508680938263906370633260
private theorem box30396_8_gram9_checked : box30396_8_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30396_8_gram9_run (by decide +kernel)

def box30396_8_gram7 : Tree 12 := .split 14 0x6592928671b5b1959180618082608293809382639063706332607630 0 6 (58171634125280) box30396_8_gram8 box30396_8_gram9
private theorem box30396_8_gram7_checked : box30396_8_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_8_gram7_run box30396_8_gram7_left_eq box30396_8_gram7_right_eq box30396_8_gram8_checked box30396_8_gram9_checked

def box30396_8_gram1 : Tree 12 := .split 6 0x914040818093906390866120 0 6 (46916329038270) box30396_8_gram2 box30396_8_gram7
private theorem box30396_8_gram1_checked : box30396_8_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_8_gram1_run box30396_8_gram1_left_eq box30396_8_gram1_right_eq box30396_8_gram2_checked box30396_8_gram7_checked

private def box30396_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram0_right.bind (run row30396Orientation.signs 32 0x6592b3926032326072b99286b0958263b063b39250925062b6326032a0813260928621868093826390636592b3926032326061209086829380637063603261803260))).map Grid.toRows)
private def box30396_8_gram10_run0 : Option (Grid 12) := box30396_8_gram10_run0Rows.map Grid.ofRows
private theorem box30396_8_gram10_run0_eq : (box30396_8_gram0_right.bind (run row30396Orientation.signs 32 0x6592b3926032326072b99286b0958263b063b39250925062b6326032a0813260928621868093826390636592b3926032326061209086829380637063603261803260)) = box30396_8_gram10_run0 := by decide +kernel

private def box30396_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram10_run0.bind (run row30396Orientation.signs 1 0x6592))).map Grid.toRows)
private def box30396_8_gram10_run32 : Option (Grid 12) := box30396_8_gram10_run32Rows.map Grid.ofRows
private theorem box30396_8_gram10_run32_eq : (box30396_8_gram10_run0.bind (run row30396Orientation.signs 1 0x6592)) = box30396_8_gram10_run32 := by decide +kernel

private theorem box30396_8_gram10_run : box30396_8_gram0_right.bind (run row30396Orientation.signs 33 0x6592b3926032326072b99286b0958263b063b39250925062b6326032a0813260928621868093826390636592b3926032326061209086829380637063603261803260) = box30396_8_gram10_run32 :=
  run_from_eq row30396Orientation.signs 32 1 0x6592b3926032326072b99286b0958263b063b39250925062b6326032a0813260928621868093826390636592b3926032326061209086829380637063603261803260 box30396_8_gram10_run0_eq (box30396_8_gram10_run32_eq)

private def box30396_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram10_run32 0 0 0 6 (85810957517450) false).map Grid.toRows)
private def box30396_8_gram10_left : Option (Grid 12) := box30396_8_gram10_leftRows.map Grid.ofRows
private theorem box30396_8_gram10_left_eq : splitChild? row30396Orientation.signs box30396_8_gram10_run32 0 0 0 6 (85810957517450) false = box30396_8_gram10_left := by decide +kernel

private def box30396_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_8_gram10_run32 0 0 0 6 (85810957517450) true).map Grid.toRows)
private def box30396_8_gram10_right : Option (Grid 12) := box30396_8_gram10_rightRows.map Grid.ofRows
private theorem box30396_8_gram10_right_eq : splitChild? row30396Orientation.signs box30396_8_gram10_run32 0 0 0 6 (85810957517450) true = box30396_8_gram10_right := by decide +kernel

private def box30396_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram10_left.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b29572637063509297327632713276a16480316021609586a08472636592b3926582713276a1408191806180713072b99286809382639063713232603160216076306120))).map Grid.toRows)
private def box30396_8_gram11_run0 : Option (Grid 12) := box30396_8_gram11_run0Rows.map Grid.ofRows
private theorem box30396_8_gram11_run0_eq : (box30396_8_gram10_left.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b29572637063509297327632713276a16480316021609586a08472636592b3926582713276a1408191806180713072b99286809382639063713232603160216076306120)) = box30396_8_gram11_run0 := by decide +kernel

private def box30396_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram11_run0.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b2957263))).map Grid.toRows)
private def box30396_8_gram11_run32 : Option (Grid 12) := box30396_8_gram11_run32Rows.map Grid.ofRows
private theorem box30396_8_gram11_run32_eq : (box30396_8_gram11_run0.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b2957263)) = box30396_8_gram11_run32 := by decide +kernel

private def box30396_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram11_run32.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32))).map Grid.toRows)
private def box30396_8_gram11_run64 : Option (Grid 12) := box30396_8_gram11_run64Rows.map Grid.ofRows
private theorem box30396_8_gram11_run64_eq : (box30396_8_gram11_run32.bind (run row30396Orientation.signs 32 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32)) = box30396_8_gram11_run64 := by decide +kernel

private def box30396_8_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram11_run64.bind (run row30396Orientation.signs 11 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96))).map Grid.toRows)
private def box30396_8_gram11_run96 : Option (Grid 12) := box30396_8_gram11_run96Rows.map Grid.ofRows
private theorem box30396_8_gram11_run96_eq : (box30396_8_gram11_run64.bind (run row30396Orientation.signs 11 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96)) = box30396_8_gram11_run96 := by decide +kernel

private theorem box30396_8_gram11_run : box30396_8_gram10_left.bind (run row30396Orientation.signs 107 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b29572637063509297327632713276a16480316021609586a08472636592b3926582713276a1408191806180713072b99286809382639063713232603160216076306120) = box30396_8_gram11_run96 :=
  run_from_eq row30396Orientation.signs 32 75 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b29572637063509297327632713276a16480316021609586a08472636592b3926582713276a1408191806180713072b99286809382639063713232603160216076306120 box30396_8_gram11_run0_eq (run_from_eq row30396Orientation.signs 32 43 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b2957263 box30396_8_gram11_run32_eq (run_from_eq row30396Orientation.signs 32 11 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32 box30396_8_gram11_run64_eq (box30396_8_gram11_run96_eq)))

def box30396_8_gram11 : Tree 12 := .close 107 0xa273a263726376a1a3617160712072b9a3b7b3a7ba96b285b9a4a194a963b892b3927092ba32a9329732b632763272b9a3b7b6a7b285b8a4a2637263b892b392ba329732763276a172b9a3b7b285b8a4a263b892ba32973272b9a3b7a2637263713276a1ba60a3b7b097b295b6a49732ba6072b9b0979586b0737263b692b392b09270929732b632713276a16580713072b9b29572637063509297327632713276a16480316021609586a08472636592b3926582713276a1408191806180713072b99286809382639063713232603160216076306120
private theorem box30396_8_gram11_checked : box30396_8_gram11.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box30396_8_gram11_run (by decide +kernel)

private def box30396_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram10_right.bind (run row30396Orientation.signs 32 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a26032603160b8507630713061203120a3b7b0972186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120))).map Grid.toRows)
private def box30396_8_gram12_run0 : Option (Grid 12) := box30396_8_gram12_run0Rows.map Grid.ofRows
private theorem box30396_8_gram12_run0_eq : (box30396_8_gram10_right.bind (run row30396Orientation.signs 32 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a26032603160b8507630713061203120a3b7b0972186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120)) = box30396_8_gram12_run0 := by decide +kernel

private def box30396_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_8_gram12_run0.bind (run row30396Orientation.signs 27 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a2603260))).map Grid.toRows)
private def box30396_8_gram12_run32 : Option (Grid 12) := box30396_8_gram12_run32Rows.map Grid.ofRows
private theorem box30396_8_gram12_run32_eq : (box30396_8_gram12_run0.bind (run row30396Orientation.signs 27 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a2603260)) = box30396_8_gram12_run32 := by decide +kernel

private theorem box30396_8_gram12_run : box30396_8_gram10_right.bind (run row30396Orientation.signs 59 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a26032603160b8507630713061203120a3b7b0972186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120) = box30396_8_gram12_run32 :=
  run_from_eq row30396Orientation.signs 32 27 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a26032603160b8507630713061203120a3b7b0972186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120 box30396_8_gram12_run0_eq (box30396_8_gram12_run32_eq)

def box30396_8_gram12 : Tree 12 := .close 59 0x907397639063706397b270627632603276a132607130612072b99286b285b8a4826372637063ba32603276a1a861a3616180a26032603160b8507630713061203120a3b7b0972186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120
private theorem box30396_8_gram12_checked : box30396_8_gram12.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30396_8_gram12_run (by decide +kernel)

def box30396_8_gram10 : Tree 12 := .split 33 0x6592b3926032326072b99286b0958263b063b39250925062b6326032a0813260928621868093826390636592b3926032326061209086829380637063603261803260 0 6 (85810957517450) box30396_8_gram11 box30396_8_gram12
private theorem box30396_8_gram10_checked : box30396_8_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_8_gram10_run box30396_8_gram10_left_eq box30396_8_gram10_right_eq box30396_8_gram11_checked box30396_8_gram12_checked

def box30396_8_gram0 : Tree 12 := .split 8 0x6032326075b943a8b697a2637263a063 0 6 (69426939212290) box30396_8_gram1 box30396_8_gram10
private theorem box30396_8_gram0_checked : box30396_8_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_8_start = true :=
  Tree.checkToFrom_split_eq box30396_8_gram0_run box30396_8_gram0_left_eq box30396_8_gram0_right_eq box30396_8_gram1_checked box30396_8_gram10_checked

def box30396_8 : CoherenceTree 12 := .box box30396_8_gram0

theorem box30396_8_checked : box30396_8.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30396_8_gram0)
    box30396_8_start_eq box30396_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
