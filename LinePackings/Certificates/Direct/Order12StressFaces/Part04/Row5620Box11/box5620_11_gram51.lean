module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram50_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_11_gram51_run0 : Option (Grid 12) := box5620_11_gram51_run0Rows.map Grid.ofRows
private theorem box5620_11_gram51_run0_eq : (box5620_11_gram50_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_11_gram51_run0 := by decide +kernel

private theorem box5620_11_gram51_run : box5620_11_gram50_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_11_gram51_run0 :=
  box5620_11_gram51_run0_eq

private def box5620_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram51_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5620_11_gram51_left : Option (Grid 12) := box5620_11_gram51_leftRows.map Grid.ofRows
private theorem box5620_11_gram51_left_eq : splitChild? row5620Orientation.signs box5620_11_gram51_run0 0 0 1 9 (46168416962190) false = box5620_11_gram51_left := by decide +kernel

private def box5620_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram51_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5620_11_gram51_right : Option (Grid 12) := box5620_11_gram51_rightRows.map Grid.ofRows
private theorem box5620_11_gram51_right_eq : splitChild? row5620Orientation.signs box5620_11_gram51_run0 0 0 1 9 (46168416962190) true = box5620_11_gram51_right := by decide +kernel

private def box5620_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram51_left.bind (run row5620Orientation.signs 1 0x9261))).map Grid.toRows)
private def box5620_11_gram52_run0 : Option (Grid 12) := box5620_11_gram52_run0Rows.map Grid.ofRows
private theorem box5620_11_gram52_run0_eq : (box5620_11_gram51_left.bind (run row5620Orientation.signs 1 0x9261)) = box5620_11_gram52_run0 := by decide +kernel

private theorem box5620_11_gram52_run : box5620_11_gram51_left.bind (run row5620Orientation.signs 1 0x9261) = box5620_11_gram52_run0 :=
  box5620_11_gram52_run0_eq

private def box5620_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram52_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram52_left : Option (Grid 12) := box5620_11_gram52_leftRows.map Grid.ofRows
private theorem box5620_11_gram52_left_eq : splitChild? row5620Orientation.signs box5620_11_gram52_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram52_left := by decide +kernel

private def box5620_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram52_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram52_right : Option (Grid 12) := box5620_11_gram52_rightRows.map Grid.ofRows
private theorem box5620_11_gram52_right_eq : splitChild? row5620Orientation.signs box5620_11_gram52_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram52_right := by decide +kernel

private def box5620_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram52_left.bind (run row5620Orientation.signs 5 0xa1737163769390639031))).map Grid.toRows)
private def box5620_11_gram53_run0 : Option (Grid 12) := box5620_11_gram53_run0Rows.map Grid.ofRows
private theorem box5620_11_gram53_run0_eq : (box5620_11_gram52_left.bind (run row5620Orientation.signs 5 0xa1737163769390639031)) = box5620_11_gram53_run0 := by decide +kernel

private theorem box5620_11_gram53_run : box5620_11_gram52_left.bind (run row5620Orientation.signs 5 0xa1737163769390639031) = box5620_11_gram53_run0 :=
  box5620_11_gram53_run0_eq

private def box5620_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram53_run0 0 0 7 9 (-151119506641517) false).map Grid.toRows)
private def box5620_11_gram53_left : Option (Grid 12) := box5620_11_gram53_leftRows.map Grid.ofRows
private theorem box5620_11_gram53_left_eq : splitChild? row5620Orientation.signs box5620_11_gram53_run0 0 0 7 9 (-151119506641517) false = box5620_11_gram53_left := by decide +kernel

private def box5620_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram53_run0 0 0 7 9 (-151119506641517) true).map Grid.toRows)
private def box5620_11_gram53_right : Option (Grid 12) := box5620_11_gram53_rightRows.map Grid.ofRows
private theorem box5620_11_gram53_right_eq : splitChild? row5620Orientation.signs box5620_11_gram53_run0 0 0 7 9 (-151119506641517) true = box5620_11_gram53_right := by decide +kernel

private def box5620_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram53_left.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063603221903210a697a397769392612190))).map Grid.toRows)
private def box5620_11_gram54_run0 : Option (Grid 12) := box5620_11_gram54_run0Rows.map Grid.ofRows
private theorem box5620_11_gram54_run0_eq : (box5620_11_gram53_left.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063603221903210a697a397769392612190)) = box5620_11_gram54_run0 := by decide +kernel

private def box5620_11_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run0.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063))).map Grid.toRows)
private def box5620_11_gram54_run8 : Option (Grid 12) := box5620_11_gram54_run8Rows.map Grid.ofRows
private theorem box5620_11_gram54_run8_eq : (box5620_11_gram54_run0.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063)) = box5620_11_gram54_run8 := by decide +kernel

private def box5620_11_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run8.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a132))).map Grid.toRows)
private def box5620_11_gram54_run16 : Option (Grid 12) := box5620_11_gram54_run16Rows.map Grid.ofRows
private theorem box5620_11_gram54_run16_eq : (box5620_11_gram54_run8.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a132)) = box5620_11_gram54_run16 := by decide +kernel

private def box5620_11_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run16.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a132))).map Grid.toRows)
private def box5620_11_gram54_run24 : Option (Grid 12) := box5620_11_gram54_run24Rows.map Grid.ofRows
private theorem box5620_11_gram54_run24_eq : (box5620_11_gram54_run16.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a132)) = box5620_11_gram54_run24 := by decide +kernel

private def box5620_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run24.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a291))).map Grid.toRows)
private def box5620_11_gram54_run32 : Option (Grid 12) := box5620_11_gram54_run32Rows.map Grid.ofRows
private theorem box5620_11_gram54_run32_eq : (box5620_11_gram54_run24.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a291)) = box5620_11_gram54_run32 := by decide +kernel

private def box5620_11_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run32.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a291))).map Grid.toRows)
private def box5620_11_gram54_run40 : Option (Grid 12) := box5620_11_gram54_run40Rows.map Grid.ofRows
private theorem box5620_11_gram54_run40_eq : (box5620_11_gram54_run32.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a95120a295906395a250626032a291)) = box5620_11_gram54_run40 := by decide +kernel

private def box5620_11_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_run40.bind (run row5620Orientation.signs 4 0x51a9a295a1329521))).map Grid.toRows)
private def box5620_11_gram54_run48 : Option (Grid 12) := box5620_11_gram54_run48Rows.map Grid.ofRows
private theorem box5620_11_gram54_run48_eq : (box5620_11_gram54_run40.bind (run row5620Orientation.signs 4 0x51a9a295a1329521)) = box5620_11_gram54_run48 := by decide +kernel

private theorem box5620_11_gram54_run : box5620_11_gram53_left.bind (run row5620Orientation.signs 52 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063603221903210a697a397769392612190) = box5620_11_gram54_run48 :=
  run_from_eq row5620Orientation.signs 8 44 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063603221903210a697a397769392612190 box5620_11_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 36 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063 box5620_11_gram54_run8_eq (run_from_eq row5620Orientation.signs 8 28 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a132 box5620_11_gram54_run16_eq (run_from_eq row5620Orientation.signs 8 20 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a132 box5620_11_gram54_run24_eq (run_from_eq row5620Orientation.signs 8 12 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a291 box5620_11_gram54_run32_eq (run_from_eq row5620Orientation.signs 8 4 0x51a9a295a132952151a95120a295906395a250626032a291 box5620_11_gram54_run40_eq (box5620_11_gram54_run48_eq))))))

private def box5620_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram54_run48 0 0 1 9 (35832193683644) false).map Grid.toRows)
private def box5620_11_gram54_left : Option (Grid 12) := box5620_11_gram54_leftRows.map Grid.ofRows
private theorem box5620_11_gram54_left_eq : splitChild? row5620Orientation.signs box5620_11_gram54_run48 0 0 1 9 (35832193683644) false = box5620_11_gram54_left := by decide +kernel

private def box5620_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram54_run48 0 0 1 9 (35832193683644) true).map Grid.toRows)
private def box5620_11_gram54_right : Option (Grid 12) := box5620_11_gram54_rightRows.map Grid.ofRows
private theorem box5620_11_gram54_right_eq : splitChild? row5620Orientation.signs box5620_11_gram54_run48 0 0 1 9 (35832193683644) true = box5620_11_gram54_right := by decide +kernel

private def box5620_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261326195212190))).map Grid.toRows)
private def box5620_11_gram55_run0 : Option (Grid 12) := box5620_11_gram55_run0Rows.map Grid.ofRows
private theorem box5620_11_gram55_run0_eq : (box5620_11_gram54_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261326195212190)) = box5620_11_gram55_run0 := by decide +kernel

private def box5620_11_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram55_run0.bind (run row5620Orientation.signs 2 0x72a992a5))).map Grid.toRows)
private def box5620_11_gram55_run8 : Option (Grid 12) := box5620_11_gram55_run8Rows.map Grid.ofRows
private theorem box5620_11_gram55_run8_eq : (box5620_11_gram55_run0.bind (run row5620Orientation.signs 2 0x72a992a5)) = box5620_11_gram55_run8 := by decide +kernel

private theorem box5620_11_gram55_run : box5620_11_gram54_left.bind (run row5620Orientation.signs 10 0x72a992a5a295729395a2a2919261326195212190) = box5620_11_gram55_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x72a992a5a295729395a2a2919261326195212190 box5620_11_gram55_run0_eq (box5620_11_gram55_run8_eq)

def box5620_11_gram55 : Tree 12 := .close 10 0x72a992a5a295729395a2a2919261326195212190
private theorem box5620_11_gram55_checked : box5620_11_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram55_run (by decide +kernel)

private def box5620_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram54_right.bind (run row5620Orientation.signs 8 0x92a5a29192619521512051a99521219092619031))).map Grid.toRows)
private def box5620_11_gram56_run0 : Option (Grid 12) := box5620_11_gram56_run0Rows.map Grid.ofRows
private theorem box5620_11_gram56_run0_eq : (box5620_11_gram54_right.bind (run row5620Orientation.signs 8 0x92a5a29192619521512051a99521219092619031)) = box5620_11_gram56_run0 := by decide +kernel

private def box5620_11_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram56_run0.bind (run row5620Orientation.signs 2 0x92a5a291))).map Grid.toRows)
private def box5620_11_gram56_run8 : Option (Grid 12) := box5620_11_gram56_run8Rows.map Grid.ofRows
private theorem box5620_11_gram56_run8_eq : (box5620_11_gram56_run0.bind (run row5620Orientation.signs 2 0x92a5a291)) = box5620_11_gram56_run8 := by decide +kernel

private theorem box5620_11_gram56_run : box5620_11_gram54_right.bind (run row5620Orientation.signs 10 0x92a5a29192619521512051a99521219092619031) = box5620_11_gram56_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x92a5a29192619521512051a99521219092619031 box5620_11_gram56_run0_eq (box5620_11_gram56_run8_eq)

def box5620_11_gram56 : Tree 12 := .close 10 0x92a5a29192619521512051a99521219092619031
private theorem box5620_11_gram56_checked : box5620_11_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram56_run (by decide +kernel)

def box5620_11_gram54 : Tree 12 := .split 52 0x51a9a295a132952151a95120a295906395a250626032a2913210a1322190a295906395a26032a2919261326121903210a295906395a2a1326032a29121903210a295906395a2a1326032a2919261326121903210a1769063603221903210a697a397769392612190 1 9 (35832193683644) box5620_11_gram55 box5620_11_gram56
private theorem box5620_11_gram54_checked : box5620_11_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram54_run box5620_11_gram54_left_eq box5620_11_gram54_right_eq box5620_11_gram55_checked box5620_11_gram56_checked

private def box5620_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram53_right.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a17671639063603221903210a697a3977693926132612190))).map Grid.toRows)
private def box5620_11_gram57_run0 : Option (Grid 12) := box5620_11_gram57_run0Rows.map Grid.ofRows
private theorem box5620_11_gram57_run0_eq : (box5620_11_gram53_right.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a17671639063603221903210a697a3977693926132612190)) = box5620_11_gram57_run0 := by decide +kernel

private def box5620_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run0.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a176716390636032))).map Grid.toRows)
private def box5620_11_gram57_run8 : Option (Grid 12) := box5620_11_gram57_run8Rows.map Grid.ofRows
private theorem box5620_11_gram57_run8_eq : (box5620_11_gram57_run0.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a176716390636032)) = box5620_11_gram57_run8 := by decide +kernel

private def box5620_11_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run8.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a2912190321090636032))).map Grid.toRows)
private def box5620_11_gram57_run16 : Option (Grid 12) := box5620_11_gram57_run16Rows.map Grid.ofRows
private theorem box5620_11_gram57_run16_eq : (box5620_11_gram57_run8.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a2912190321090636032)) = box5620_11_gram57_run16 := by decide +kernel

private def box5620_11_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run16.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295))).map Grid.toRows)
private def box5620_11_gram57_run24 : Option (Grid 12) := box5620_11_gram57_run24Rows.map Grid.ofRows
private theorem box5620_11_gram57_run24_eq : (box5620_11_gram57_run16.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295)) = box5620_11_gram57_run24 := by decide +kernel

private def box5620_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run24.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2))).map Grid.toRows)
private def box5620_11_gram57_run32 : Option (Grid 12) := box5620_11_gram57_run32Rows.map Grid.ofRows
private theorem box5620_11_gram57_run32_eq : (box5620_11_gram57_run24.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2)) = box5620_11_gram57_run32 := by decide +kernel

private def box5620_11_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run32.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210))).map Grid.toRows)
private def box5620_11_gram57_run40 : Option (Grid 12) := box5620_11_gram57_run40Rows.map Grid.ofRows
private theorem box5620_11_gram57_run40_eq : (box5620_11_gram57_run32.bind (run row5620Orientation.signs 8 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210)) = box5620_11_gram57_run40 := by decide +kernel

private def box5620_11_gram57_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_run40.bind (run row5620Orientation.signs 6 0x51a9a29595a2a132a2915120))).map Grid.toRows)
private def box5620_11_gram57_run48 : Option (Grid 12) := box5620_11_gram57_run48Rows.map Grid.ofRows
private theorem box5620_11_gram57_run48_eq : (box5620_11_gram57_run40.bind (run row5620Orientation.signs 6 0x51a9a29595a2a132a2915120)) = box5620_11_gram57_run48 := by decide +kernel

private theorem box5620_11_gram57_run : box5620_11_gram53_right.bind (run row5620Orientation.signs 54 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a17671639063603221903210a697a3977693926132612190) = box5620_11_gram57_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a17671639063603221903210a697a3977693926132612190 box5620_11_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 38 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a176716390636032 box5620_11_gram57_run8_eq (run_from_eq row5620Orientation.signs 8 30 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a2912190321090636032 box5620_11_gram57_run16_eq (run_from_eq row5620Orientation.signs 8 22 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295 box5620_11_gram57_run24_eq (run_from_eq row5620Orientation.signs 8 14 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2 box5620_11_gram57_run32_eq (run_from_eq row5620Orientation.signs 8 6 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210 box5620_11_gram57_run40_eq (box5620_11_gram57_run48_eq))))))

private def box5620_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram57_run48 0 0 1 9 (35832193683644) false).map Grid.toRows)
private def box5620_11_gram57_left : Option (Grid 12) := box5620_11_gram57_leftRows.map Grid.ofRows
private theorem box5620_11_gram57_left_eq : splitChild? row5620Orientation.signs box5620_11_gram57_run48 0 0 1 9 (35832193683644) false = box5620_11_gram57_left := by decide +kernel

private def box5620_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram57_run48 0 0 1 9 (35832193683644) true).map Grid.toRows)
private def box5620_11_gram57_right : Option (Grid 12) := box5620_11_gram57_rightRows.map Grid.ofRows
private theorem box5620_11_gram57_right_eq : splitChild? row5620Orientation.signs box5620_11_gram57_run48 0 0 1 9 (35832193683644) true = box5620_11_gram57_right := by decide +kernel

private def box5620_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_left.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a291926195212190))).map Grid.toRows)
private def box5620_11_gram58_run0 : Option (Grid 12) := box5620_11_gram58_run0Rows.map Grid.ofRows
private theorem box5620_11_gram58_run0_eq : (box5620_11_gram57_left.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a291926195212190)) = box5620_11_gram58_run0 := by decide +kernel

private def box5620_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram58_run0.bind (run row5620Orientation.signs 4 0x9732321072a932a9))).map Grid.toRows)
private def box5620_11_gram58_run8 : Option (Grid 12) := box5620_11_gram58_run8Rows.map Grid.ofRows
private theorem box5620_11_gram58_run8_eq : (box5620_11_gram58_run0.bind (run row5620Orientation.signs 4 0x9732321072a932a9)) = box5620_11_gram58_run8 := by decide +kernel

private theorem box5620_11_gram58_run : box5620_11_gram57_left.bind (run row5620Orientation.signs 12 0x9732321072a932a992a5a295729395a2a291926195212190) = box5620_11_gram58_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x9732321072a932a992a5a295729395a2a291926195212190 box5620_11_gram58_run0_eq (box5620_11_gram58_run8_eq)

def box5620_11_gram58 : Tree 12 := .close 12 0x9732321072a932a992a5a295729395a2a291926195212190
private theorem box5620_11_gram58_checked : box5620_11_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram58_run (by decide +kernel)

private def box5620_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram57_right.bind (run row5620Orientation.signs 8 0x92a5952121305120a297329772a572937590219095a2a29192619031))).map Grid.toRows)
private def box5620_11_gram59_run0 : Option (Grid 12) := box5620_11_gram59_run0Rows.map Grid.ofRows
private theorem box5620_11_gram59_run0_eq : (box5620_11_gram57_right.bind (run row5620Orientation.signs 8 0x92a5952121305120a297329772a572937590219095a2a29192619031)) = box5620_11_gram59_run0 := by decide +kernel

private def box5620_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram59_run0.bind (run row5620Orientation.signs 6 0x92a5952121305120a2973297))).map Grid.toRows)
private def box5620_11_gram59_run8 : Option (Grid 12) := box5620_11_gram59_run8Rows.map Grid.ofRows
private theorem box5620_11_gram59_run8_eq : (box5620_11_gram59_run0.bind (run row5620Orientation.signs 6 0x92a5952121305120a2973297)) = box5620_11_gram59_run8 := by decide +kernel

private theorem box5620_11_gram59_run : box5620_11_gram57_right.bind (run row5620Orientation.signs 14 0x92a5952121305120a297329772a572937590219095a2a29192619031) = box5620_11_gram59_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x92a5952121305120a297329772a572937590219095a2a29192619031 box5620_11_gram59_run0_eq (box5620_11_gram59_run8_eq)

def box5620_11_gram59 : Tree 12 := .close 14 0x92a5952121305120a297329772a572937590219095a2a29192619031
private theorem box5620_11_gram59_checked : box5620_11_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram59_run (by decide +kernel)

def box5620_11_gram57 : Tree 12 := .split 54 0x51a9a29595a2a132a2915120a295906395a25062a1326032a2913210a29595a2a132a2912190a295906395a2a1326032a2919261326121903210a295906395a26032a29121903210906360329261326121903210a17671639063603221903210a697a3977693926132612190 1 9 (35832193683644) box5620_11_gram58 box5620_11_gram59
private theorem box5620_11_gram57_checked : box5620_11_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram57_run box5620_11_gram57_left_eq box5620_11_gram57_right_eq box5620_11_gram58_checked box5620_11_gram59_checked

def box5620_11_gram53 : Tree 12 := .split 5 0xa1737163769390639031 7 9 (-151119506641517) box5620_11_gram54 box5620_11_gram57
private theorem box5620_11_gram53_checked : box5620_11_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram53_run box5620_11_gram53_left_eq box5620_11_gram53_right_eq box5620_11_gram54_checked box5620_11_gram57_checked

private def box5620_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram52_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a26592926171902130a39732967693a293))).map Grid.toRows)
private def box5620_11_gram60_run0 : Option (Grid 12) := box5620_11_gram60_run0Rows.map Grid.ofRows
private theorem box5620_11_gram60_run0_eq : (box5620_11_gram52_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a26592926171902130a39732967693a293)) = box5620_11_gram60_run0 := by decide +kernel

private def box5620_11_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram60_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a2))).map Grid.toRows)
private def box5620_11_gram60_run8 : Option (Grid 12) := box5620_11_gram60_run8Rows.map Grid.ofRows
private theorem box5620_11_gram60_run8_eq : (box5620_11_gram60_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a2)) = box5620_11_gram60_run8 := by decide +kernel

private def box5620_11_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram60_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a1326032329192612130))).map Grid.toRows)
private def box5620_11_gram60_run16 : Option (Grid 12) := box5620_11_gram60_run16Rows.map Grid.ofRows
private theorem box5620_11_gram60_run16_eq : (box5620_11_gram60_run8.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a29261952121305120321051a9a2935062a1326032329192612130)) = box5620_11_gram60_run16 := by decide +kernel

private def box5620_11_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram60_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a292619521213051203210))).map Grid.toRows)
private def box5620_11_gram60_run24 : Option (Grid 12) := box5620_11_gram60_run24Rows.map Grid.ofRows
private theorem box5620_11_gram60_run24_eq : (box5620_11_gram60_run16.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a292619521213051203210)) = box5620_11_gram60_run24 := by decide +kernel

private def box5620_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram60_run24.bind (run row5620Orientation.signs 2 0x32a992a5))).map Grid.toRows)
private def box5620_11_gram60_run32 : Option (Grid 12) := box5620_11_gram60_run32Rows.map Grid.ofRows
private theorem box5620_11_gram60_run32_eq : (box5620_11_gram60_run24.bind (run row5620Orientation.signs 2 0x32a992a5)) = box5620_11_gram60_run32 := by decide +kernel

private theorem box5620_11_gram60_run : box5620_11_gram52_right.bind (run row5620Orientation.signs 34 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a26592926171902130a39732967693a293) = box5620_11_gram60_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a26592926171902130a39732967693a293 box5620_11_gram60_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a2 box5620_11_gram60_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x32a992a5a295a29395a29261952121305120321051a9a2935062a1326032329192612130 box5620_11_gram60_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x32a992a5a295a29395a292619521213051203210 box5620_11_gram60_run24_eq (box5620_11_gram60_run32_eq))))

def box5620_11_gram60 : Tree 12 := .close 34 0x32a992a5a295a29395a29261952121305120321051a9a2935062a132603232919261213032103296a176a295a693a293a17395a26592926171902130a39732967693a293
private theorem box5620_11_gram60_checked : box5620_11_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram60_run (by decide +kernel)

def box5620_11_gram52 : Tree 12 := .split 1 0x9261 3 9 (-148983501351281) box5620_11_gram53 box5620_11_gram60
private theorem box5620_11_gram52_checked : box5620_11_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram52_run box5620_11_gram52_left_eq box5620_11_gram52_right_eq box5620_11_gram53_checked box5620_11_gram60_checked

private def box5620_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram51_right.bind (run row5620Orientation.signs 4 0x8031403181944391))).map Grid.toRows)
private def box5620_11_gram61_run0 : Option (Grid 12) := box5620_11_gram61_run0Rows.map Grid.ofRows
private theorem box5620_11_gram61_run0_eq : (box5620_11_gram51_right.bind (run row5620Orientation.signs 4 0x8031403181944391)) = box5620_11_gram61_run0 := by decide +kernel

private theorem box5620_11_gram61_run : box5620_11_gram51_right.bind (run row5620Orientation.signs 4 0x8031403181944391) = box5620_11_gram61_run0 :=
  box5620_11_gram61_run0_eq

private def box5620_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram61_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram61_left : Option (Grid 12) := box5620_11_gram61_leftRows.map Grid.ofRows
private theorem box5620_11_gram61_left_eq : splitChild? row5620Orientation.signs box5620_11_gram61_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram61_left := by decide +kernel

private def box5620_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram61_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram61_right : Option (Grid 12) := box5620_11_gram61_rightRows.map Grid.ofRows
private theorem box5620_11_gram61_right_eq : splitChild? row5620Orientation.signs box5620_11_gram61_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram61_right := by decide +kernel

private def box5620_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram61_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a397839681947693a19390639843439140919031))).map Grid.toRows)
private def box5620_11_gram62_run0 : Option (Grid 12) := box5620_11_gram62_run0Rows.map Grid.ofRows
private theorem box5620_11_gram62_run0_eq : (box5620_11_gram61_left.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a397839681947693a19390639843439140919031)) = box5620_11_gram62_run0 := by decide +kernel

private def box5620_11_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram62_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a3978396))).map Grid.toRows)
private def box5620_11_gram62_run8 : Option (Grid 12) := box5620_11_gram62_run8Rows.map Grid.ofRows
private theorem box5620_11_gram62_run8_eq : (box5620_11_gram62_run0.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a3978396)) = box5620_11_gram62_run8 := by decide +kernel

private def box5620_11_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram62_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210))).map Grid.toRows)
private def box5620_11_gram62_run16 : Option (Grid 12) := box5620_11_gram62_run16Rows.map Grid.ofRows
private theorem box5620_11_gram62_run16_eq : (box5620_11_gram62_run8.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210)) = box5620_11_gram62_run16 := by decide +kernel

private def box5620_11_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram62_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829142919841429021908130))).map Grid.toRows)
private def box5620_11_gram62_run24 : Option (Grid 12) := box5620_11_gram62_run24Rows.map Grid.ofRows
private theorem box5620_11_gram62_run24_eq : (box5620_11_gram62_run16.bind (run row5620Orientation.signs 8 0x312032a99286a2952194428395a2a291829142919841429021908130)) = box5620_11_gram62_run24 := by decide +kernel

private def box5620_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram62_run24.bind (run row5620Orientation.signs 6 0x312032a99286a29521944283))).map Grid.toRows)
private def box5620_11_gram62_run32 : Option (Grid 12) := box5620_11_gram62_run32Rows.map Grid.ofRows
private theorem box5620_11_gram62_run32_eq : (box5620_11_gram62_run24.bind (run row5620Orientation.signs 6 0x312032a99286a29521944283)) = box5620_11_gram62_run32 := by decide +kernel

private theorem box5620_11_gram62_run : box5620_11_gram61_left.bind (run row5620Orientation.signs 38 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a397839681947693a19390639843439140919031) = box5620_11_gram62_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a397839681947693a19390639843439140919031 box5620_11_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a3978396 box5620_11_gram62_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210 box5620_11_gram62_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x312032a99286a2952194428395a2a291829142919841429021908130 box5620_11_gram62_run24_eq (box5620_11_gram62_run32_eq))))

def box5620_11_gram62 : Tree 12 := .close 38 0x312032a99286a2952194428395a2a29182914291984142902190813083963296928680628291984181303210a17371638043806282912190a397839681947693a19390639843439140919031
private theorem box5620_11_gram62_checked : box5620_11_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram62_run (by decide +kernel)

private def box5620_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram61_right.bind (run row5620Orientation.signs 8 0x8162321081949832829121303210819498328291213032108194983221303210213032108291429021303296a1939063))).map Grid.toRows)
private def box5620_11_gram63_run0 : Option (Grid 12) := box5620_11_gram63_run0Rows.map Grid.ofRows
private theorem box5620_11_gram63_run0_eq : (box5620_11_gram61_right.bind (run row5620Orientation.signs 8 0x8162321081949832829121303210819498328291213032108194983221303210213032108291429021303296a1939063)) = box5620_11_gram63_run0 := by decide +kernel

private def box5620_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram63_run0.bind (run row5620Orientation.signs 8 0x8162321081949832829121303210819498328291213032108194983221303210))).map Grid.toRows)
private def box5620_11_gram63_run8 : Option (Grid 12) := box5620_11_gram63_run8Rows.map Grid.ofRows
private theorem box5620_11_gram63_run8_eq : (box5620_11_gram63_run0.bind (run row5620Orientation.signs 8 0x8162321081949832829121303210819498328291213032108194983221303210)) = box5620_11_gram63_run8 := by decide +kernel

private def box5620_11_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram63_run8.bind (run row5620Orientation.signs 8 0x81623210819498328291213032108194))).map Grid.toRows)
private def box5620_11_gram63_run16 : Option (Grid 12) := box5620_11_gram63_run16Rows.map Grid.ofRows
private theorem box5620_11_gram63_run16_eq : (box5620_11_gram63_run8.bind (run row5620Orientation.signs 8 0x81623210819498328291213032108194)) = box5620_11_gram63_run16 := by decide +kernel

private theorem box5620_11_gram63_run : box5620_11_gram61_right.bind (run row5620Orientation.signs 24 0x8162321081949832829121303210819498328291213032108194983221303210213032108291429021303296a1939063) = box5620_11_gram63_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x8162321081949832829121303210819498328291213032108194983221303210213032108291429021303296a1939063 box5620_11_gram63_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x8162321081949832829121303210819498328291213032108194983221303210 box5620_11_gram63_run8_eq (box5620_11_gram63_run16_eq))

private def box5620_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram63_run16 0 0 7 9 (-151119506641517) false).map Grid.toRows)
private def box5620_11_gram63_left : Option (Grid 12) := box5620_11_gram63_leftRows.map Grid.ofRows
private theorem box5620_11_gram63_left_eq : splitChild? row5620Orientation.signs box5620_11_gram63_run16 0 0 7 9 (-151119506641517) false = box5620_11_gram63_left := by decide +kernel

private def box5620_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram63_run16 0 0 7 9 (-151119506641517) true).map Grid.toRows)
private def box5620_11_gram63_right : Option (Grid 12) := box5620_11_gram63_rightRows.map Grid.ofRows
private theorem box5620_11_gram63_right_eq : splitChild? row5620Orientation.signs box5620_11_gram63_run16 0 0 7 9 (-151119506641517) true = box5620_11_gram63_right := by decide +kernel

private def box5620_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram63_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_11_gram64_run0 : Option (Grid 12) := box5620_11_gram64_run0Rows.map Grid.ofRows
private theorem box5620_11_gram64_run0_eq : (box5620_11_gram63_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_11_gram64_run0 := by decide +kernel

private theorem box5620_11_gram64_run : box5620_11_gram63_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_11_gram64_run0 :=
  box5620_11_gram64_run0_eq

private def box5620_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram64_run0 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram64_left : Option (Grid 12) := box5620_11_gram64_leftRows.map Grid.ofRows
private theorem box5620_11_gram64_left_eq : splitChild? row5620Orientation.signs box5620_11_gram64_run0 0 0 1 9 (56504640240736) false = box5620_11_gram64_left := by decide +kernel

private def box5620_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram64_run0 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram64_right : Option (Grid 12) := box5620_11_gram64_rightRows.map Grid.ofRows
private theorem box5620_11_gram64_right_eq : splitChild? row5620Orientation.signs box5620_11_gram64_run0 0 0 1 9 (56504640240736) true = box5620_11_gram64_right := by decide +kernel

private def box5620_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram64_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841213032968194a2938162983282919261))).map Grid.toRows)
private def box5620_11_gram65_run0 : Option (Grid 12) := box5620_11_gram65_run0Rows.map Grid.ofRows
private theorem box5620_11_gram65_run0_eq : (box5620_11_gram64_left.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841213032968194a2938162983282919261)) = box5620_11_gram65_run0 := by decide +kernel

private def box5620_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841))).map Grid.toRows)
private def box5620_11_gram65_run8 : Option (Grid 12) := box5620_11_gram65_run8Rows.map Grid.ofRows
private theorem box5620_11_gram65_run8_eq : (box5620_11_gram65_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841)) = box5620_11_gram65_run8 := by decide +kernel

private def box5620_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a29581948162983282919261984121303210))).map Grid.toRows)
private def box5620_11_gram65_run16 : Option (Grid 12) := box5620_11_gram65_run16Rows.map Grid.ofRows
private theorem box5620_11_gram65_run16_eq : (box5620_11_gram65_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a29581948162983282919261984121303210)) = box5620_11_gram65_run16 := by decide +kernel

private def box5620_11_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295))).map Grid.toRows)
private def box5620_11_gram65_run24 : Option (Grid 12) := box5620_11_gram65_run24Rows.map Grid.ofRows
private theorem box5620_11_gram65_run24_eq : (box5620_11_gram65_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295)) = box5620_11_gram65_run24 := by decide +kernel

private def box5620_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a26592))).map Grid.toRows)
private def box5620_11_gram65_run32 : Option (Grid 12) := box5620_11_gram65_run32Rows.map Grid.ofRows
private theorem box5620_11_gram65_run32_eq : (box5620_11_gram65_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a26592)) = box5620_11_gram65_run32 := by decide +kernel

private def box5620_11_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run32.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130))).map Grid.toRows)
private def box5620_11_gram65_run40 : Option (Grid 12) := box5620_11_gram65_run40Rows.map Grid.ofRows
private theorem box5620_11_gram65_run40_eq : (box5620_11_gram65_run32.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130)) = box5620_11_gram65_run40 := by decide +kernel

private def box5620_11_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run40.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592))).map Grid.toRows)
private def box5620_11_gram65_run48 : Option (Grid 12) := box5620_11_gram65_run48Rows.map Grid.ofRows
private theorem box5620_11_gram65_run48_eq : (box5620_11_gram65_run40.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592)) = box5620_11_gram65_run48 := by decide +kernel

private def box5620_11_gram65_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run48.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132829198419521213051203210))).map Grid.toRows)
private def box5620_11_gram65_run56 : Option (Grid 12) := box5620_11_gram65_run56Rows.map Grid.ofRows
private theorem box5620_11_gram65_run56_eq : (box5620_11_gram65_run48.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132829198419521213051203210)) = box5620_11_gram65_run56 := by decide +kernel

private def box5620_11_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run56.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692865062))).map Grid.toRows)
private def box5620_11_gram65_run64 : Option (Grid 12) := box5620_11_gram65_run64Rows.map Grid.ofRows
private theorem box5620_11_gram65_run64_eq : (box5620_11_gram65_run56.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a9329692865062)) = box5620_11_gram65_run64 := by decide +kernel

private def box5620_11_gram65_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram65_run64.bind (run row5620Orientation.signs 2 0x92a5a293))).map Grid.toRows)
private def box5620_11_gram65_run72 : Option (Grid 12) := box5620_11_gram65_run72Rows.map Grid.ofRows
private theorem box5620_11_gram65_run72_eq : (box5620_11_gram65_run64.bind (run row5620Orientation.signs 2 0x92a5a293)) = box5620_11_gram65_run72 := by decide +kernel

private theorem box5620_11_gram65_run : box5620_11_gram64_left.bind (run row5620Orientation.signs 74 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841213032968194a2938162983282919261) = box5620_11_gram65_run72 :=
  run_from_eq row5620Orientation.signs 8 66 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841213032968194a2938162983282919261 box5620_11_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 58 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841 box5620_11_gram65_run8_eq (run_from_eq row5620Orientation.signs 8 50 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a29581948162983282919261984121303210 box5620_11_gram65_run16_eq (run_from_eq row5620Orientation.signs 8 42 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295 box5620_11_gram65_run24_eq (run_from_eq row5620Orientation.signs 8 34 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a26592 box5620_11_gram65_run32_eq (run_from_eq row5620Orientation.signs 8 26 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130 box5620_11_gram65_run40_eq (run_from_eq row5620Orientation.signs 8 18 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592 box5620_11_gram65_run48_eq (run_from_eq row5620Orientation.signs 8 10 0x92a5a293952121305120321051a93296928650629832a132829198419521213051203210 box5620_11_gram65_run56_eq (run_from_eq row5620Orientation.signs 8 2 0x92a5a293952121305120321051a9329692865062 box5620_11_gram65_run64_eq (box5620_11_gram65_run72_eq)))))))))

def box5620_11_gram65 : Tree 12 := .close 74 0x92a5a293952121305120321051a93296928650629832a13282919841952121305120321051a932969286a2958194a29395a26592816250629832a1326032829198412130321032969286a2958194a29395a265928162983282919841213032103296a295819481629832829192619841213032103296819495a281629832829192619841213032968194a2938162983282919261
private theorem box5620_11_gram65_checked : box5620_11_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram65_run (by decide +kernel)

private def box5620_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram64_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram66_run0 : Option (Grid 12) := box5620_11_gram66_run0Rows.map Grid.ofRows
private theorem box5620_11_gram66_run0_eq : (box5620_11_gram64_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031)) = box5620_11_gram66_run0 := by decide +kernel

private def box5620_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram66_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043))).map Grid.toRows)
private def box5620_11_gram66_run8 : Option (Grid 12) := box5620_11_gram66_run8Rows.map Grid.ofRows
private theorem box5620_11_gram66_run8_eq : (box5620_11_gram66_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043)) = box5620_11_gram66_run8 := by decide +kernel

private def box5620_11_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram66_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821))).map Grid.toRows)
private def box5620_11_gram66_run16 : Option (Grid 12) := box5620_11_gram66_run16Rows.map Grid.ofRows
private theorem box5620_11_gram66_run16_eq : (box5620_11_gram66_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821)) = box5620_11_gram66_run16 := by decide +kernel

private theorem box5620_11_gram66_run : box5620_11_gram64_right.bind (run row5620Orientation.signs 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031) = box5620_11_gram66_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031 box5620_11_gram66_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3296928432844283829142919841982142308130213083963296928681948043 box5620_11_gram66_run8_eq (box5620_11_gram66_run16_eq))

def box5620_11_gram66 : Tree 12 := .close 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_11_gram66_checked : box5620_11_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram66_run (by decide +kernel)

def box5620_11_gram64 : Tree 12 := .split 1 0xa397 1 9 (56504640240736) box5620_11_gram65 box5620_11_gram66
private theorem box5620_11_gram64_checked : box5620_11_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram64_run box5620_11_gram64_left_eq box5620_11_gram64_right_eq box5620_11_gram65_checked box5620_11_gram66_checked

private def box5620_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram63_right.bind (run row5620Orientation.signs 5 0xa1767163a697a3977693))).map Grid.toRows)
private def box5620_11_gram67_run0 : Option (Grid 12) := box5620_11_gram67_run0Rows.map Grid.ofRows
private theorem box5620_11_gram67_run0_eq : (box5620_11_gram63_right.bind (run row5620Orientation.signs 5 0xa1767163a697a3977693)) = box5620_11_gram67_run0 := by decide +kernel

private theorem box5620_11_gram67_run : box5620_11_gram63_right.bind (run row5620Orientation.signs 5 0xa1767163a697a3977693) = box5620_11_gram67_run0 :=
  box5620_11_gram67_run0_eq

private def box5620_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram67_run0 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram67_left : Option (Grid 12) := box5620_11_gram67_leftRows.map Grid.ofRows
private theorem box5620_11_gram67_left_eq : splitChild? row5620Orientation.signs box5620_11_gram67_run0 0 0 1 9 (56504640240736) false = box5620_11_gram67_left := by decide +kernel

private def box5620_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram67_run0 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram67_right : Option (Grid 12) := box5620_11_gram67_rightRows.map Grid.ofRows
private theorem box5620_11_gram67_right_eq : splitChild? row5620Orientation.signs box5620_11_gram67_run0 0 0 1 9 (56504640240736) true = box5620_11_gram67_right := by decide +kernel

private def box5620_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram67_left.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a2958194a29395a281629832a29182919261))).map Grid.toRows)
private def box5620_11_gram68_run0 : Option (Grid 12) := box5620_11_gram68_run0Rows.map Grid.ofRows
private theorem box5620_11_gram68_run0_eq : (box5620_11_gram67_left.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a2958194a29395a281629832a29182919261)) = box5620_11_gram68_run0 := by decide +kernel

private def box5620_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run0.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a295))).map Grid.toRows)
private def box5620_11_gram68_run8 : Option (Grid 12) := box5620_11_gram68_run8Rows.map Grid.ofRows
private theorem box5620_11_gram68_run8_eq : (box5620_11_gram68_run0.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a295)) = box5620_11_gram68_run8 := by decide +kernel

private def box5620_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run8.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a2))).map Grid.toRows)
private def box5620_11_gram68_run16 : Option (Grid 12) := box5620_11_gram68_run16Rows.map Grid.ofRows
private theorem box5620_11_gram68_run16_eq : (box5620_11_gram68_run8.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a2)) = box5620_11_gram68_run16 := by decide +kernel

private def box5620_11_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run16.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832))).map Grid.toRows)
private def box5620_11_gram68_run24 : Option (Grid 12) := box5620_11_gram68_run24Rows.map Grid.ofRows
private theorem box5620_11_gram68_run24_eq : (box5620_11_gram68_run16.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832)) = box5620_11_gram68_run24 := by decide +kernel

private def box5620_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run24.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a13282919261))).map Grid.toRows)
private def box5620_11_gram68_run32 : Option (Grid 12) := box5620_11_gram68_run32Rows.map Grid.ofRows
private theorem box5620_11_gram68_run32_eq : (box5620_11_gram68_run24.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a13282919261)) = box5620_11_gram68_run32 := by decide +kernel

private def box5620_11_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run32.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286))).map Grid.toRows)
private def box5620_11_gram68_run40 : Option (Grid 12) := box5620_11_gram68_run40Rows.map Grid.ofRows
private theorem box5620_11_gram68_run40_eq : (box5620_11_gram68_run32.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286)) = box5620_11_gram68_run40 := by decide +kernel

private def box5620_11_gram68_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run40.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832))).map Grid.toRows)
private def box5620_11_gram68_run48 : Option (Grid 12) := box5620_11_gram68_run48Rows.map Grid.ofRows
private theorem box5620_11_gram68_run48_eq : (box5620_11_gram68_run40.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832)) = box5620_11_gram68_run48 := by decide +kernel

private def box5620_11_gram68_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run48.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a2918291984121303210))).map Grid.toRows)
private def box5620_11_gram68_run56 : Option (Grid 12) := box5620_11_gram68_run56Rows.map Grid.ofRows
private theorem box5620_11_gram68_run56_eq : (box5620_11_gram68_run48.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a2918291984121303210)) = box5620_11_gram68_run56 := by decide +kernel

private def box5620_11_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run56.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a9329692865062))).map Grid.toRows)
private def box5620_11_gram68_run64 : Option (Grid 12) := box5620_11_gram68_run64Rows.map Grid.ofRows
private theorem box5620_11_gram68_run64_eq : (box5620_11_gram68_run56.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a9329692865062)) = box5620_11_gram68_run64 := by decide +kernel

private def box5620_11_gram68_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run64.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291))).map Grid.toRows)
private def box5620_11_gram68_run72 : Option (Grid 12) := box5620_11_gram68_run72Rows.map Grid.ofRows
private theorem box5620_11_gram68_run72_eq : (box5620_11_gram68_run64.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291)) = box5620_11_gram68_run72 := by decide +kernel

private def box5620_11_gram68_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run72.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a9))).map Grid.toRows)
private def box5620_11_gram68_run80 : Option (Grid 12) := box5620_11_gram68_run80Rows.map Grid.ofRows
private theorem box5620_11_gram68_run80_eq : (box5620_11_gram68_run72.bind (run row5620Orientation.signs 8 0x917371a2a19271929372a152a2912130321072a932a9)) = box5620_11_gram68_run80 := by decide +kernel

private def box5620_11_gram68_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram68_run80.bind (run row5620Orientation.signs 3 0x917371a2a192))).map Grid.toRows)
private def box5620_11_gram68_run88 : Option (Grid 12) := box5620_11_gram68_run88Rows.map Grid.ofRows
private theorem box5620_11_gram68_run88_eq : (box5620_11_gram68_run80.bind (run row5620Orientation.signs 3 0x917371a2a192)) = box5620_11_gram68_run88 := by decide +kernel

private theorem box5620_11_gram68_run : box5620_11_gram67_left.bind (run row5620Orientation.signs 91 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a2958194a29395a281629832a29182919261) = box5620_11_gram68_run88 :=
  run_from_eq row5620Orientation.signs 8 83 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a2958194a29395a281629832a29182919261 box5620_11_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 75 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a295 box5620_11_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 67 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a2 box5620_11_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 59 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832 box5620_11_gram68_run24_eq (run_from_eq row5620Orientation.signs 8 51 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a13282919261 box5620_11_gram68_run32_eq (run_from_eq row5620Orientation.signs 8 43 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286 box5620_11_gram68_run40_eq (run_from_eq row5620Orientation.signs 8 35 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832 box5620_11_gram68_run48_eq (run_from_eq row5620Orientation.signs 8 27 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a2918291984121303210 box5620_11_gram68_run56_eq (run_from_eq row5620Orientation.signs 8 19 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a9329692865062 box5620_11_gram68_run64_eq (run_from_eq row5620Orientation.signs 8 11 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291 box5620_11_gram68_run72_eq (run_from_eq row5620Orientation.signs 8 3 0x917371a2a19271929372a152a2912130321072a932a9 box5620_11_gram68_run80_eq (box5620_11_gram68_run88_eq)))))))))))

def box5620_11_gram68 : Tree 12 := .close 91 0x917371a2a19271929372a152a2912130321072a932a951a992a5a295a293729395a2a132a291952121305120321051a93296928650629832a1326032a291829198412130321032969286a295819495a2659281629832a132a291829198412130321032969286a295819495a281629832a132829192619841213032103296a295819481629832829192619841213032103296819495a28162983282919261984121303296a2958194a29395a281629832a29182919261
private theorem box5620_11_gram68_checked : box5620_11_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram68_run (by decide +kernel)

private def box5620_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram67_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram69_run0 : Option (Grid 12) := box5620_11_gram69_run0Rows.map Grid.ofRows
private theorem box5620_11_gram69_run0_eq : (box5620_11_gram67_right.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031)) = box5620_11_gram69_run0 := by decide +kernel

private def box5620_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram69_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043))).map Grid.toRows)
private def box5620_11_gram69_run8 : Option (Grid 12) := box5620_11_gram69_run8Rows.map Grid.ofRows
private theorem box5620_11_gram69_run8_eq : (box5620_11_gram69_run0.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681948043)) = box5620_11_gram69_run8 := by decide +kernel

private def box5620_11_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram69_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821))).map Grid.toRows)
private def box5620_11_gram69_run16 : Option (Grid 12) := box5620_11_gram69_run16Rows.map Grid.ofRows
private theorem box5620_11_gram69_run16_eq : (box5620_11_gram69_run8.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821)) = box5620_11_gram69_run16 := by decide +kernel

private theorem box5620_11_gram69_run : box5620_11_gram67_right.bind (run row5620Orientation.signs 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031) = box5620_11_gram69_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031 box5620_11_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x3296928432844283829142919841982142308130213083963296928681948043 box5620_11_gram69_run8_eq (box5620_11_gram69_run16_eq))

def box5620_11_gram69 : Tree 12 := .close 24 0x329692843284428382914291984198214230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_11_gram69_checked : box5620_11_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram69_run (by decide +kernel)

def box5620_11_gram67 : Tree 12 := .split 5 0xa1767163a697a3977693 1 9 (56504640240736) box5620_11_gram68 box5620_11_gram69
private theorem box5620_11_gram67_checked : box5620_11_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram67_run box5620_11_gram67_left_eq box5620_11_gram67_right_eq box5620_11_gram68_checked box5620_11_gram69_checked

def box5620_11_gram63 : Tree 12 := .split 24 0x8162321081949832829121303210819498328291213032108194983221303210213032108291429021303296a1939063 7 9 (-151119506641517) box5620_11_gram64 box5620_11_gram67
private theorem box5620_11_gram63_checked : box5620_11_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram63_run box5620_11_gram63_left_eq box5620_11_gram63_right_eq box5620_11_gram64_checked box5620_11_gram67_checked

def box5620_11_gram61 : Tree 12 := .split 4 0x8031403181944391 3 9 (-148983501351281) box5620_11_gram62 box5620_11_gram63
private theorem box5620_11_gram61_checked : box5620_11_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram61_run box5620_11_gram61_left_eq box5620_11_gram61_right_eq box5620_11_gram62_checked box5620_11_gram63_checked

def box5620_11_gram51 : Tree 12 := .split 1 0xa397 1 9 (46168416962190) box5620_11_gram52 box5620_11_gram61
theorem box5620_11_gram51_checked : box5620_11_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram51_run box5620_11_gram51_left_eq box5620_11_gram51_right_eq box5620_11_gram52_checked box5620_11_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
