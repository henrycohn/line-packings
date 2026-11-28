module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Box12.Bounds

/-! # Gram checks for row 30396 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30396_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram1_left.bind (run row30396Orientation.signs 3 0x618080939063))).map Grid.toRows)
private def box30396_12_gram2_run0 : Option (Grid 12) := box30396_12_gram2_run0Rows.map Grid.ofRows
private theorem box30396_12_gram2_run0_eq : (box30396_12_gram1_left.bind (run row30396Orientation.signs 3 0x618080939063)) = box30396_12_gram2_run0 := by decide +kernel

private theorem box30396_12_gram2_run : box30396_12_gram1_left.bind (run row30396Orientation.signs 3 0x618080939063) = box30396_12_gram2_run0 :=
  box30396_12_gram2_run0_eq

private def box30396_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram2_run0 0 0 0 6 (39240826294147) false).map Grid.toRows)
private def box30396_12_gram2_left : Option (Grid 12) := box30396_12_gram2_leftRows.map Grid.ofRows
private theorem box30396_12_gram2_left_eq : splitChild? row30396Orientation.signs box30396_12_gram2_run0 0 0 0 6 (39240826294147) false = box30396_12_gram2_left := by decide +kernel

private def box30396_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram2_run0 0 0 0 6 (39240826294147) true).map Grid.toRows)
private def box30396_12_gram2_right : Option (Grid 12) := box30396_12_gram2_rightRows.map Grid.ofRows
private theorem box30396_12_gram2_right_eq : splitChild? row30396Orientation.signs box30396_12_gram2_run0 0 0 0 6 (39240826294147) true = box30396_12_gram2_right := by decide +kernel

private def box30396_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram2_left.bind (run row30396Orientation.signs 5 0x43907130906331607630))).map Grid.toRows)
private def box30396_12_gram3_run0 : Option (Grid 12) := box30396_12_gram3_run0Rows.map Grid.ofRows
private theorem box30396_12_gram3_run0_eq : (box30396_12_gram2_left.bind (run row30396Orientation.signs 5 0x43907130906331607630)) = box30396_12_gram3_run0 := by decide +kernel

private theorem box30396_12_gram3_run : box30396_12_gram2_left.bind (run row30396Orientation.signs 5 0x43907130906331607630) = box30396_12_gram3_run0 :=
  box30396_12_gram3_run0_eq

private def box30396_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram3_run0 0 0 0 6 (34009594276428) false).map Grid.toRows)
private def box30396_12_gram3_left : Option (Grid 12) := box30396_12_gram3_leftRows.map Grid.ofRows
private theorem box30396_12_gram3_left_eq : splitChild? row30396Orientation.signs box30396_12_gram3_run0 0 0 0 6 (34009594276428) false = box30396_12_gram3_left := by decide +kernel

private def box30396_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram3_run0 0 0 0 6 (34009594276428) true).map Grid.toRows)
private def box30396_12_gram3_right : Option (Grid 12) := box30396_12_gram3_rightRows.map Grid.ofRows
private theorem box30396_12_gram3_right_eq : splitChild? row30396Orientation.signs box30396_12_gram3_run0 0 0 0 6 (34009594276428) true = box30396_12_gram3_right := by decide +kernel

private def box30396_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram3_left.bind (run row30396Orientation.signs 19 0xb051b190b680b051b19050865093b8925392b092658291806180926082608093826390633260))).map Grid.toRows)
private def box30396_12_gram4_run0 : Option (Grid 12) := box30396_12_gram4_run0Rows.map Grid.ofRows
private theorem box30396_12_gram4_run0_eq : (box30396_12_gram3_left.bind (run row30396Orientation.signs 19 0xb051b190b680b051b19050865093b8925392b092658291806180926082608093826390633260)) = box30396_12_gram4_run0 := by decide +kernel

private theorem box30396_12_gram4_run : box30396_12_gram3_left.bind (run row30396Orientation.signs 19 0xb051b190b680b051b19050865093b8925392b092658291806180926082608093826390633260) = box30396_12_gram4_run0 :=
  box30396_12_gram4_run0_eq

private def box30396_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram4_run0 0 0 0 6 (31393978267569) false).map Grid.toRows)
private def box30396_12_gram4_left : Option (Grid 12) := box30396_12_gram4_leftRows.map Grid.ofRows
private theorem box30396_12_gram4_left_eq : splitChild? row30396Orientation.signs box30396_12_gram4_run0 0 0 0 6 (31393978267569) false = box30396_12_gram4_left := by decide +kernel

private def box30396_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram4_run0 0 0 0 6 (31393978267569) true).map Grid.toRows)
private def box30396_12_gram4_right : Option (Grid 12) := box30396_12_gram4_rightRows.map Grid.ofRows
private theorem box30396_12_gram4_right_eq : splitChild? row30396Orientation.signs box30396_12_gram4_run0 0 0 0 6 (31393978267569) true = box30396_12_gram4_right := by decide +kernel

private def box30396_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram4_left.bind (run row30396Orientation.signs 32 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a781b5a1b4ba73ba43b092a361b051b8906180b860b360b620a3b7508681b58093b163b0639063ba43b892b3926582a3616180b860b3609260826032603160b620))).map Grid.toRows)
private def box30396_12_gram5_run0 : Option (Grid 12) := box30396_12_gram5_run0Rows.map Grid.ofRows
private theorem box30396_12_gram5_run0_eq : (box30396_12_gram4_left.bind (run row30396Orientation.signs 32 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a781b5a1b4ba73ba43b092a361b051b8906180b860b360b620a3b7508681b58093b163b0639063ba43b892b3926582a3616180b860b3609260826032603160b620)) = box30396_12_gram5_run0 := by decide +kernel

private def box30396_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram5_run0.bind (run row30396Orientation.signs 16 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a7))).map Grid.toRows)
private def box30396_12_gram5_run32 : Option (Grid 12) := box30396_12_gram5_run32Rows.map Grid.ofRows
private theorem box30396_12_gram5_run32_eq : (box30396_12_gram5_run0.bind (run row30396Orientation.signs 16 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a7)) = box30396_12_gram5_run32 := by decide +kernel

private theorem box30396_12_gram5_run : box30396_12_gram4_left.bind (run row30396Orientation.signs 48 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a781b5a1b4ba73ba43b092a361b051b8906180b860b360b620a3b7508681b58093b163b0639063ba43b892b3926582a3616180b860b3609260826032603160b620) = box30396_12_gram5_run32 :=
  run_from_eq row30396Orientation.signs 32 16 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a781b5a1b4ba73ba43b092a361b051b8906180b860b360b620a3b7508681b58093b163b0639063ba43b892b3926582a3616180b860b3609260826032603160b620 box30396_12_gram5_run0_eq (box30396_12_gram5_run32_eq)

def box30396_12_gram5 : Tree 12 := .close 48 0xa3616180a3b781b5a1b4ba73ba43a361b8906180b860b3603160b620a3b7b3a781b5a1b4ba73ba43b092a361b051b8906180b860b360b620a3b7508681b58093b163b0639063ba43b892b3926582a3616180b860b3609260826032603160b620
private theorem box30396_12_gram5_checked : box30396_12_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30396_12_gram5_run (by decide +kernel)

private def box30396_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram4_right.bind (run row30396Orientation.signs 31 0xba73ba63a36161803160b630a3b7b3a781b5a1b4ba73ba43a361b8906180b860b3603160b62081b5b892b392b05192865086658282608093826390633260))).map Grid.toRows)
private def box30396_12_gram6_run0 : Option (Grid 12) := box30396_12_gram6_run0Rows.map Grid.ofRows
private theorem box30396_12_gram6_run0_eq : (box30396_12_gram4_right.bind (run row30396Orientation.signs 31 0xba73ba63a36161803160b630a3b7b3a781b5a1b4ba73ba43a361b8906180b860b3603160b62081b5b892b392b05192865086658282608093826390633260)) = box30396_12_gram6_run0 := by decide +kernel

private theorem box30396_12_gram6_run : box30396_12_gram4_right.bind (run row30396Orientation.signs 31 0xba73ba63a36161803160b630a3b7b3a781b5a1b4ba73ba43a361b8906180b860b3603160b62081b5b892b392b05192865086658282608093826390633260) = box30396_12_gram6_run0 :=
  box30396_12_gram6_run0_eq

def box30396_12_gram6 : Tree 12 := .close 31 0xba73ba63a36161803160b630a3b7b3a781b5a1b4ba73ba43a361b8906180b860b3603160b62081b5b892b392b05192865086658282608093826390633260
private theorem box30396_12_gram6_checked : box30396_12_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box30396_12_gram6_run (by decide +kernel)

def box30396_12_gram4 : Tree 12 := .split 19 0xb051b190b680b051b19050865093b8925392b092658291806180926082608093826390633260 0 6 (31393978267569) box30396_12_gram5 box30396_12_gram6
private theorem box30396_12_gram4_checked : box30396_12_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30396_12_gram4_run box30396_12_gram4_left_eq box30396_12_gram4_right_eq box30396_12_gram5_checked box30396_12_gram6_checked

private def box30396_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram3_right.bind (run row30396Orientation.signs 32 0x706376a171607063439276a1423171604263706376a17160706376a17160706376a17160706376a171b5b051b19075b9b0929582b6327132b05164803160216072b992865086b39265824081918061802180826092868093826390633260))).map Grid.toRows)
private def box30396_12_gram7_run0 : Option (Grid 12) := box30396_12_gram7_run0Rows.map Grid.ofRows
private theorem box30396_12_gram7_run0_eq : (box30396_12_gram3_right.bind (run row30396Orientation.signs 32 0x706376a171607063439276a1423171604263706376a17160706376a17160706376a17160706376a171b5b051b19075b9b0929582b6327132b05164803160216072b992865086b39265824081918061802180826092868093826390633260)) = box30396_12_gram7_run0 := by decide +kernel

private def box30396_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram7_run0.bind (run row30396Orientation.signs 15 0x706376a171607063439276a1423171604263706376a17160706376a17160))).map Grid.toRows)
private def box30396_12_gram7_run32 : Option (Grid 12) := box30396_12_gram7_run32Rows.map Grid.ofRows
private theorem box30396_12_gram7_run32_eq : (box30396_12_gram7_run0.bind (run row30396Orientation.signs 15 0x706376a171607063439276a1423171604263706376a17160706376a17160)) = box30396_12_gram7_run32 := by decide +kernel

private theorem box30396_12_gram7_run : box30396_12_gram3_right.bind (run row30396Orientation.signs 47 0x706376a171607063439276a1423171604263706376a17160706376a17160706376a17160706376a171b5b051b19075b9b0929582b6327132b05164803160216072b992865086b39265824081918061802180826092868093826390633260) = box30396_12_gram7_run32 :=
  run_from_eq row30396Orientation.signs 32 15 0x706376a171607063439276a1423171604263706376a17160706376a17160706376a17160706376a171b5b051b19075b9b0929582b6327132b05164803160216072b992865086b39265824081918061802180826092868093826390633260 box30396_12_gram7_run0_eq (box30396_12_gram7_run32_eq)

private def box30396_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram7_run32 0 0 0 6 (36625210285287) false).map Grid.toRows)
private def box30396_12_gram7_left : Option (Grid 12) := box30396_12_gram7_leftRows.map Grid.ofRows
private theorem box30396_12_gram7_left_eq : splitChild? row30396Orientation.signs box30396_12_gram7_run32 0 0 0 6 (36625210285287) false = box30396_12_gram7_left := by decide +kernel

private def box30396_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram7_run32 0 0 0 6 (36625210285287) true).map Grid.toRows)
private def box30396_12_gram7_right : Option (Grid 12) := box30396_12_gram7_rightRows.map Grid.ofRows
private theorem box30396_12_gram7_right_eq : splitChild? row30396Orientation.signs box30396_12_gram7_run32 0 0 0 6 (36625210285287) true = box30396_12_gram7_right := by decide +kernel

private def box30396_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram7_left.bind (run row30396Orientation.signs 32 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1a061b0514231b190918061802180b36082607160958692865086809342639063706343926582a062b632b03276a142316180b36082603260716031602160b620))).map Grid.toRows)
private def box30396_12_gram8_run0 : Option (Grid 12) := box30396_12_gram8_run0Rows.map Grid.ofRows
private theorem box30396_12_gram8_run0_eq : (box30396_12_gram7_left.bind (run row30396Orientation.signs 32 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1a061b0514231b190918061802180b36082607160958692865086809342639063706343926582a062b632b03276a142316180b36082603260716031602160b620)) = box30396_12_gram8_run0 := by decide +kernel

private def box30396_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram8_run0.bind (run row30396Orientation.signs 32 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1))).map Grid.toRows)
private def box30396_12_gram8_run32 : Option (Grid 12) := box30396_12_gram8_run32Rows.map Grid.ofRows
private theorem box30396_12_gram8_run32_eq : (box30396_12_gram8_run0.bind (run row30396Orientation.signs 32 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1)) = box30396_12_gram8_run32 := by decide +kernel

private def box30396_12_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram8_run32.bind (run row30396Orientation.signs 26 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063))).map Grid.toRows)
private def box30396_12_gram8_run64 : Option (Grid 12) := box30396_12_gram8_run64Rows.map Grid.ofRows
private theorem box30396_12_gram8_run64_eq : (box30396_12_gram8_run32.bind (run row30396Orientation.signs 26 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063)) = box30396_12_gram8_run64 := by decide +kernel

private theorem box30396_12_gram8_run : box30396_12_gram7_left.bind (run row30396Orientation.signs 90 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1a061b0514231b190918061802180b36082607160958692865086809342639063706343926582a062b632b03276a142316180b36082603260716031602160b620) = box30396_12_gram8_run64 :=
  run_from_eq row30396Orientation.signs 32 58 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1a061b0514231b190918061802180b36082607160958692865086809342639063706343926582a062b632b03276a142316180b36082603260716031602160b620 box30396_12_gram8_run0_eq (run_from_eq row30396Orientation.signs 32 26 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1 box30396_12_gram8_run32_eq (box30396_12_gram8_run64_eq))

def box30396_12_gram8 : Tree 12 := .close 90 0x60a770b676a3b673a0637063b63276a1a361a06161807160763070b9a3b7b3a7b09781b5b285a1b471b497837483ba7387637063ba43b392439287a176a1a361b0514231b8906180b860a860b360b160716031602160b62071b692865086a37681b5b69542637063b8924392b0926582b63276a1a061b0514231b190918061802180b36082607160958692865086809342639063706343926582a062b632b03276a142316180b36082603260716031602160b620
private theorem box30396_12_gram8_checked : box30396_12_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30396_12_gram8_run (by decide +kernel)

private def box30396_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram7_right.bind (run row30396Orientation.signs 32 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582b632b03276a1b0514231b19061802180b36082607160316075b992865086b295809390637063b392439295826582b63276a142316180b360826032607160b620))).map Grid.toRows)
private def box30396_12_gram9_run0 : Option (Grid 12) := box30396_12_gram9_run0Rows.map Grid.ofRows
private theorem box30396_12_gram9_run0_eq : (box30396_12_gram7_right.bind (run row30396Orientation.signs 32 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582b632b03276a1b0514231b19061802180b36082607160316075b992865086b295809390637063b392439295826582b63276a142316180b360826032607160b620)) = box30396_12_gram9_run0 := by decide +kernel

private def box30396_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram9_run0.bind (run row30396Orientation.signs 32 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582))).map Grid.toRows)
private def box30396_12_gram9_run32 : Option (Grid 12) := box30396_12_gram9_run32Rows.map Grid.ofRows
private theorem box30396_12_gram9_run32_eq : (box30396_12_gram9_run0.bind (run row30396Orientation.signs 32 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582)) = box30396_12_gram9_run32 := by decide +kernel

private def box30396_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram9_run32.bind (run row30396Orientation.signs 24 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b1906180))).map Grid.toRows)
private def box30396_12_gram9_run64 : Option (Grid 12) := box30396_12_gram9_run64Rows.map Grid.ofRows
private theorem box30396_12_gram9_run64_eq : (box30396_12_gram9_run32.bind (run row30396Orientation.signs 24 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b1906180)) = box30396_12_gram9_run64 := by decide +kernel

private theorem box30396_12_gram9_run : box30396_12_gram7_right.bind (run row30396Orientation.signs 88 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582b632b03276a1b0514231b19061802180b36082607160316075b992865086b295809390637063b392439295826582b63276a142316180b360826032607160b620) = box30396_12_gram9_run64 :=
  run_from_eq row30396Orientation.signs 32 56 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582b632b03276a1b0514231b19061802180b36082607160316075b992865086b295809390637063b392439295826582b63276a142316180b360826032607160b620 box30396_12_gram9_run0_eq (run_from_eq row30396Orientation.signs 32 24 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582 box30396_12_gram9_run32_eq (box30396_12_gram9_run64_eq))

def box30396_12_gram9 : Tree 12 := .close 88 0xb285b873b2738763726376a16180b360716072b9b37681b5b28571b497837483b873b6738763706376a1b890b19061808760b3607160b62071b6b07681b5b6957063b8924392b63276a1b0514231b360b16071602160b62071b695869286508671b5b695b29542637063439295826582b632b03276a1b0514231b19061802180b36082607160316075b992865086b295809390637063b392439295826582b63276a142316180b360826032607160b620
private theorem box30396_12_gram9_checked : box30396_12_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30396_12_gram9_run (by decide +kernel)

def box30396_12_gram7 : Tree 12 := .split 47 0x706376a171607063439276a1423171604263706376a17160706376a17160706376a17160706376a171b5b051b19075b9b0929582b6327132b05164803160216072b992865086b39265824081918061802180826092868093826390633260 0 6 (36625210285287) box30396_12_gram8 box30396_12_gram9
private theorem box30396_12_gram7_checked : box30396_12_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30396_12_gram7_run box30396_12_gram7_left_eq box30396_12_gram7_right_eq box30396_12_gram8_checked box30396_12_gram9_checked

def box30396_12_gram3 : Tree 12 := .split 5 0x43907130906331607630 0 6 (34009594276428) box30396_12_gram4 box30396_12_gram7
private theorem box30396_12_gram3_checked : box30396_12_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30396_12_gram3_run box30396_12_gram3_left_eq box30396_12_gram3_right_eq box30396_12_gram4_checked box30396_12_gram7_checked

private def box30396_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram2_right.bind (run row30396Orientation.signs 6 0x439071308263326031607630))).map Grid.toRows)
private def box30396_12_gram10_run0 : Option (Grid 12) := box30396_12_gram10_run0Rows.map Grid.ofRows
private theorem box30396_12_gram10_run0_eq : (box30396_12_gram2_right.bind (run row30396Orientation.signs 6 0x439071308263326031607630)) = box30396_12_gram10_run0 := by decide +kernel

private theorem box30396_12_gram10_run : box30396_12_gram2_right.bind (run row30396Orientation.signs 6 0x439071308263326031607630) = box30396_12_gram10_run0 :=
  box30396_12_gram10_run0_eq

private def box30396_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram10_run0 0 0 0 6 (44472058311865) false).map Grid.toRows)
private def box30396_12_gram10_left : Option (Grid 12) := box30396_12_gram10_leftRows.map Grid.ofRows
private theorem box30396_12_gram10_left_eq : splitChild? row30396Orientation.signs box30396_12_gram10_run0 0 0 0 6 (44472058311865) false = box30396_12_gram10_left := by decide +kernel

private def box30396_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram10_run0 0 0 0 6 (44472058311865) true).map Grid.toRows)
private def box30396_12_gram10_right : Option (Grid 12) := box30396_12_gram10_rightRows.map Grid.ofRows
private theorem box30396_12_gram10_right_eq : splitChild? row30396Orientation.signs box30396_12_gram10_run0 0 0 0 6 (44472058311865) true = box30396_12_gram10_right := by decide +kernel

private def box30396_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram10_left.bind (run row30396Orientation.signs 32 0x706376a17160706376a171604263706376a17160706376a1716076a17160706376a1716071b576a1b190716075b9958671b5659276a1b051b1906480716075b9958692865086b09265824081b05191806180218082608093509390635062))).map Grid.toRows)
private def box30396_12_gram11_run0 : Option (Grid 12) := box30396_12_gram11_run0Rows.map Grid.ofRows
private theorem box30396_12_gram11_run0_eq : (box30396_12_gram10_left.bind (run row30396Orientation.signs 32 0x706376a17160706376a171604263706376a17160706376a1716076a17160706376a1716071b576a1b190716075b9958671b5659276a1b051b1906480716075b9958692865086b09265824081b05191806180218082608093509390635062)) = box30396_12_gram11_run0 := by decide +kernel

private def box30396_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram11_run0.bind (run row30396Orientation.signs 15 0x706376a17160706376a171604263706376a17160706376a1716076a17160))).map Grid.toRows)
private def box30396_12_gram11_run32 : Option (Grid 12) := box30396_12_gram11_run32Rows.map Grid.ofRows
private theorem box30396_12_gram11_run32_eq : (box30396_12_gram11_run0.bind (run row30396Orientation.signs 15 0x706376a17160706376a171604263706376a17160706376a1716076a17160)) = box30396_12_gram11_run32 := by decide +kernel

private theorem box30396_12_gram11_run : box30396_12_gram10_left.bind (run row30396Orientation.signs 47 0x706376a17160706376a171604263706376a17160706376a1716076a17160706376a1716071b576a1b190716075b9958671b5659276a1b051b1906480716075b9958692865086b09265824081b05191806180218082608093509390635062) = box30396_12_gram11_run32 :=
  run_from_eq row30396Orientation.signs 32 15 0x706376a17160706376a171604263706376a17160706376a1716076a17160706376a1716071b576a1b190716075b9958671b5659276a1b051b1906480716075b9958692865086b09265824081b05191806180218082608093509390635062 box30396_12_gram11_run0_eq (box30396_12_gram11_run32_eq)

private def box30396_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram11_run32 0 0 0 6 (41856442303006) false).map Grid.toRows)
private def box30396_12_gram11_left : Option (Grid 12) := box30396_12_gram11_leftRows.map Grid.ofRows
private theorem box30396_12_gram11_left_eq : splitChild? row30396Orientation.signs box30396_12_gram11_run32 0 0 0 6 (41856442303006) false = box30396_12_gram11_left := by decide +kernel

private def box30396_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram11_run32 0 0 0 6 (41856442303006) true).map Grid.toRows)
private def box30396_12_gram11_right : Option (Grid 12) := box30396_12_gram11_rightRows.map Grid.ofRows
private theorem box30396_12_gram11_right_eq : splitChild? row30396Orientation.signs box30396_12_gram11_run32 0 0 0 6 (41856442303006) true = box30396_12_gram11_right := by decide +kernel

private def box30396_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram11_left.bind (run row30396Orientation.signs 32 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160873071b6508671b5b695b295706343929582b63276a1423161808260716075b995869286809390637063b3924392658276a14231618082603260716031602160))).map Grid.toRows)
private def box30396_12_gram12_run0 : Option (Grid 12) := box30396_12_gram12_run0Rows.map Grid.ofRows
private theorem box30396_12_gram12_run0_eq : (box30396_12_gram11_left.bind (run row30396Orientation.signs 32 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160873071b6508671b5b695b295706343929582b63276a1423161808260716075b995869286809390637063b3924392658276a14231618082603260716031602160)) = box30396_12_gram12_run0 := by decide +kernel

private def box30396_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram12_run0.bind (run row30396Orientation.signs 26 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160))).map Grid.toRows)
private def box30396_12_gram12_run32 : Option (Grid 12) := box30396_12_gram12_run32Rows.map Grid.ofRows
private theorem box30396_12_gram12_run32_eq : (box30396_12_gram12_run0.bind (run row30396Orientation.signs 26 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160)) = box30396_12_gram12_run32 := by decide +kernel

private theorem box30396_12_gram12_run : box30396_12_gram11_left.bind (run row30396Orientation.signs 58 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160873071b6508671b5b695b295706343929582b63276a1423161808260716075b995869286809390637063b3924392658276a14231618082603260716031602160) = box30396_12_gram12_run32 :=
  run_from_eq row30396Orientation.signs 32 26 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160873071b6508671b5b695b295706343929582b63276a1423161808260716075b995869286809390637063b3924392658276a14231618082603260716031602160 box30396_12_gram12_run0_eq (box30396_12_gram12_run32_eq)

def box30396_12_gram12 : Tree 12 := .close 58 0x60b770b6b6737063b63276a1b051b34161807160b120b097b37671b4978374838763706343925062815276a14231716031602160873071b6508671b5b695b295706343929582b63276a1423161808260716075b995869286809390637063b3924392658276a14231618082603260716031602160
private theorem box30396_12_gram12_checked : box30396_12_gram12.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box30396_12_gram12_run (by decide +kernel)

private def box30396_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram11_right.bind (run row30396Orientation.signs 32 0x63a77632a361618072b9b2959783876372639582815276a16180716031602160873071b6928671b5b6957063b692958265828152b63276a1618082607160216075b99286b2958093826390637063958276a16180826032607160))).map Grid.toRows)
private def box30396_12_gram13_run0 : Option (Grid 12) := box30396_12_gram13_run0Rows.map Grid.ofRows
private theorem box30396_12_gram13_run0_eq : (box30396_12_gram11_right.bind (run row30396Orientation.signs 32 0x63a77632a361618072b9b2959783876372639582815276a16180716031602160873071b6928671b5b6957063b692958265828152b63276a1618082607160216075b99286b2958093826390637063958276a16180826032607160)) = box30396_12_gram13_run0 := by decide +kernel

private def box30396_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram13_run0.bind (run row30396Orientation.signs 13 0x63a77632a361618072b9b2959783876372639582815276a16180))).map Grid.toRows)
private def box30396_12_gram13_run32 : Option (Grid 12) := box30396_12_gram13_run32Rows.map Grid.ofRows
private theorem box30396_12_gram13_run32_eq : (box30396_12_gram13_run0.bind (run row30396Orientation.signs 13 0x63a77632a361618072b9b2959783876372639582815276a16180)) = box30396_12_gram13_run32 := by decide +kernel

private theorem box30396_12_gram13_run : box30396_12_gram11_right.bind (run row30396Orientation.signs 45 0x63a77632a361618072b9b2959783876372639582815276a16180716031602160873071b6928671b5b6957063b692958265828152b63276a1618082607160216075b99286b2958093826390637063958276a16180826032607160) = box30396_12_gram13_run32 :=
  run_from_eq row30396Orientation.signs 32 13 0x63a77632a361618072b9b2959783876372639582815276a16180716031602160873071b6928671b5b6957063b692958265828152b63276a1618082607160216075b99286b2958093826390637063958276a16180826032607160 box30396_12_gram13_run0_eq (box30396_12_gram13_run32_eq)

def box30396_12_gram13 : Tree 12 := .close 45 0x63a77632a361618072b9b2959783876372639582815276a16180716031602160873071b6928671b5b6957063b692958265828152b63276a1618082607160216075b99286b2958093826390637063958276a16180826032607160
private theorem box30396_12_gram13_checked : box30396_12_gram13.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box30396_12_gram13_run (by decide +kernel)

def box30396_12_gram11 : Tree 12 := .split 47 0x706376a17160706376a171604263706376a17160706376a1716076a17160706376a1716071b576a1b190716075b9958671b5659276a1b051b1906480716075b9958692865086b09265824081b05191806180218082608093509390635062 0 6 (41856442303006) box30396_12_gram12 box30396_12_gram13
private theorem box30396_12_gram11_checked : box30396_12_gram11.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box30396_12_gram11_run box30396_12_gram11_left_eq box30396_12_gram11_right_eq box30396_12_gram12_checked box30396_12_gram13_checked

private def box30396_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram10_right.bind (run row30396Orientation.signs 32 0x76a1716076a1716071b576a1b160716075b99586b092b63276a1b0519286508650936592b3925392958265826180826071607130928680938263906370632180826032603160))).map Grid.toRows)
private def box30396_12_gram14_run0 : Option (Grid 12) := box30396_12_gram14_run0Rows.map Grid.ofRows
private theorem box30396_12_gram14_run0_eq : (box30396_12_gram10_right.bind (run row30396Orientation.signs 32 0x76a1716076a1716071b576a1b160716075b99586b092b63276a1b0519286508650936592b3925392958265826180826071607130928680938263906370632180826032603160)) = box30396_12_gram14_run0 := by decide +kernel

private def box30396_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram14_run0.bind (run row30396Orientation.signs 3 0x76a1716076a1))).map Grid.toRows)
private def box30396_12_gram14_run32 : Option (Grid 12) := box30396_12_gram14_run32Rows.map Grid.ofRows
private theorem box30396_12_gram14_run32_eq : (box30396_12_gram14_run0.bind (run row30396Orientation.signs 3 0x76a1716076a1)) = box30396_12_gram14_run32 := by decide +kernel

private theorem box30396_12_gram14_run : box30396_12_gram10_right.bind (run row30396Orientation.signs 35 0x76a1716076a1716071b576a1b160716075b99586b092b63276a1b0519286508650936592b3925392958265826180826071607130928680938263906370632180826032603160) = box30396_12_gram14_run32 :=
  run_from_eq row30396Orientation.signs 32 3 0x76a1716076a1716071b576a1b160716075b99586b092b63276a1b0519286508650936592b3925392958265826180826071607130928680938263906370632180826032603160 box30396_12_gram14_run0_eq (box30396_12_gram14_run32_eq)

private def box30396_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram14_run32 0 0 0 6 (47087674320724) false).map Grid.toRows)
private def box30396_12_gram14_left : Option (Grid 12) := box30396_12_gram14_leftRows.map Grid.ofRows
private theorem box30396_12_gram14_left_eq : splitChild? row30396Orientation.signs box30396_12_gram14_run32 0 0 0 6 (47087674320724) false = box30396_12_gram14_left := by decide +kernel

private def box30396_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram14_run32 0 0 0 6 (47087674320724) true).map Grid.toRows)
private def box30396_12_gram14_right : Option (Grid 12) := box30396_12_gram14_rightRows.map Grid.ofRows
private theorem box30396_12_gram14_right_eq : splitChild? row30396Orientation.signs box30396_12_gram14_run32 0 0 0 6 (47087674320724) true = box30396_12_gram14_right := by decide +kernel

private def box30396_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram14_left.bind (run row30396Orientation.signs 32 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b295706397536592b3925392b0929582658253628152b03276a161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160))).map Grid.toRows)
private def box30396_12_gram15_run0 : Option (Grid 12) := box30396_12_gram15_run0Rows.map Grid.ofRows
private theorem box30396_12_gram15_run0_eq : (box30396_12_gram14_left.bind (run row30396Orientation.signs 32 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b295706397536592b3925392b0929582658253628152b03276a161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160)) = box30396_12_gram15_run0 := by decide +kernel

private def box30396_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram15_run0.bind (run row30396Orientation.signs 32 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b2957063))).map Grid.toRows)
private def box30396_12_gram15_run32 : Option (Grid 12) := box30396_12_gram15_run32Rows.map Grid.ofRows
private theorem box30396_12_gram15_run32_eq : (box30396_12_gram15_run0.bind (run row30396Orientation.signs 32 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b2957063)) = box30396_12_gram15_run32 := by decide +kernel

private def box30396_12_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram15_run32.bind (run row30396Orientation.signs 12 0x32a772a6a276a2737263763276a1a36161807160316072b9))).map Grid.toRows)
private def box30396_12_gram15_run64 : Option (Grid 12) := box30396_12_gram15_run64Rows.map Grid.ofRows
private theorem box30396_12_gram15_run64_eq : (box30396_12_gram15_run32.bind (run row30396Orientation.signs 12 0x32a772a6a276a2737263763276a1a36161807160316072b9)) = box30396_12_gram15_run64 := by decide +kernel

private theorem box30396_12_gram15_run : box30396_12_gram14_left.bind (run row30396Orientation.signs 76 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b295706397536592b3925392b0929582658253628152b03276a161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160) = box30396_12_gram15_run64 :=
  run_from_eq row30396Orientation.signs 32 44 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b295706397536592b3925392b0929582658253628152b03276a161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160 box30396_12_gram15_run0_eq (run_from_eq row30396Orientation.signs 32 12 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b2957063 box30396_12_gram15_run32_eq (box30396_12_gram15_run64_eq))

def box30396_12_gram15 : Tree 12 := .close 76 0x32a772a6a276a2737263763276a1a36161807160316072b9a37671b597838763756372638152763276a1618071602160873075b972b971b67263706397538152b63276a1618071602160b12075b95386928671b5b295706397536592b3925392b0929582658253628152b03276a161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160
private theorem box30396_12_gram15_checked : box30396_12_gram15.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box30396_12_gram15_run (by decide +kernel)

private def box30396_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram14_right.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5b295706397536592b392539295826582815276a1b05161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160))).map Grid.toRows)
private def box30396_12_gram16_run0 : Option (Grid 12) := box30396_12_gram16_run0Rows.map Grid.ofRows
private theorem box30396_12_gram16_run0_eq : (box30396_12_gram14_right.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5b295706397536592b392539295826582815276a1b05161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160)) = box30396_12_gram16_run0 := by decide +kernel

private def box30396_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram16_run0.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5))).map Grid.toRows)
private def box30396_12_gram16_run32 : Option (Grid 12) := box30396_12_gram16_run32Rows.map Grid.ofRows
private theorem box30396_12_gram16_run32_eq : (box30396_12_gram16_run0.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5)) = box30396_12_gram16_run32 := by decide +kernel

private def box30396_12_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram16_run32.bind (run row30396Orientation.signs 18 0xb297b2859783b87387637263763276a16180716072b970b9b07671b59783876375637263))).map Grid.toRows)
private def box30396_12_gram16_run64 : Option (Grid 12) := box30396_12_gram16_run64Rows.map Grid.ofRows
private theorem box30396_12_gram16_run64_eq : (box30396_12_gram16_run32.bind (run row30396Orientation.signs 18 0xb297b2859783b87387637263763276a16180716072b970b9b07671b59783876375637263)) = box30396_12_gram16_run64 := by decide +kernel

private theorem box30396_12_gram16_run : box30396_12_gram14_right.bind (run row30396Orientation.signs 82 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5b295706397536592b392539295826582815276a1b05161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160) = box30396_12_gram16_run64 :=
  run_from_eq row30396Orientation.signs 32 50 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5b295706397536592b392539295826582815276a1b05161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160 box30396_12_gram16_run0_eq (run_from_eq row30396Orientation.signs 32 18 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5 box30396_12_gram16_run32_eq (box30396_12_gram16_run64_eq))

def box30396_12_gram16 : Tree 12 := .close 82 0xb297b2859783b87387637263763276a16180716072b970b9b07671b597838763756372637063b3928152763287a176a1b051a86071602160615075b972b971b6b2955093726370639753539295825062b63276a1a0616180b160716075b95386928671b5b295706397536592b392539295826582815276a1b05161808260b1607160216075b995869286b695b29580938263906370639582658276a16180826032607160
private theorem box30396_12_gram16_checked : box30396_12_gram16.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box30396_12_gram16_run (by decide +kernel)

def box30396_12_gram14 : Tree 12 := .split 35 0x76a1716076a1716071b576a1b160716075b99586b092b63276a1b0519286508650936592b3925392958265826180826071607130928680938263906370632180826032603160 0 6 (47087674320724) box30396_12_gram15 box30396_12_gram16
private theorem box30396_12_gram14_checked : box30396_12_gram14.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30396_12_gram14_run box30396_12_gram14_left_eq box30396_12_gram14_right_eq box30396_12_gram15_checked box30396_12_gram16_checked

def box30396_12_gram10 : Tree 12 := .split 6 0x439071308263326031607630 0 6 (44472058311865) box30396_12_gram11 box30396_12_gram14
private theorem box30396_12_gram10_checked : box30396_12_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box30396_12_gram10_run box30396_12_gram10_left_eq box30396_12_gram10_right_eq box30396_12_gram11_checked box30396_12_gram14_checked

def box30396_12_gram2 : Tree 12 := .split 3 0x618080939063 0 6 (39240826294147) box30396_12_gram3 box30396_12_gram10
theorem box30396_12_gram2_checked : box30396_12_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_12_gram2_run box30396_12_gram2_left_eq box30396_12_gram2_right_eq box30396_12_gram3_checked box30396_12_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
