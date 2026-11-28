module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box07.Bounds

/-! # Gram checks for row 5674 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram1_right.bind (run row5674Orientation.signs 8 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329693212130321032969321213032103296916293212130329681949321))).map Grid.toRows)
private def box5674_7_gram63_run0 : Option (Grid 12) := box5674_7_gram63_run0Rows.map Grid.ofRows
private theorem box5674_7_gram63_run0_eq : (box5674_7_gram1_right.bind (run row5674Orientation.signs 8 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329693212130321032969321213032103296916293212130329681949321)) = box5674_7_gram63_run0 := by decide +kernel

private def box5674_7_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run0.bind (run row5674Orientation.signs 8 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296932121303210329693212130))).map Grid.toRows)
private def box5674_7_gram63_run8 : Option (Grid 12) := box5674_7_gram63_run8Rows.map Grid.ofRows
private theorem box5674_7_gram63_run8_eq : (box5674_7_gram63_run0.bind (run row5674Orientation.signs 8 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296932121303210329693212130)) = box5674_7_gram63_run8 := by decide +kernel

private def box5674_7_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run8.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram63_run16 : Option (Grid 12) := box5674_7_gram63_run16Rows.map Grid.ofRows
private theorem box5674_7_gram63_run16_eq : (box5674_7_gram63_run8.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296916293212130)) = box5674_7_gram63_run16 := by decide +kernel

private def box5674_7_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run16.bind (run row5674Orientation.signs 8 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296))).map Grid.toRows)
private def box5674_7_gram63_run24 : Option (Grid 12) := box5674_7_gram63_run24Rows.map Grid.ofRows
private theorem box5674_7_gram63_run24_eq : (box5674_7_gram63_run16.bind (run row5674Orientation.signs 8 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296)) = box5674_7_gram63_run24 := by decide +kernel

private def box5674_7_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run24.bind (run row5674Orientation.signs 8 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162))).map Grid.toRows)
private def box5674_7_gram63_run32 : Option (Grid 12) := box5674_7_gram63_run32Rows.map Grid.ofRows
private theorem box5674_7_gram63_run32_eq : (box5674_7_gram63_run24.bind (run row5674Orientation.signs 8 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162)) = box5674_7_gram63_run32 := by decide +kernel

private def box5674_7_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run32.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210329691629321))).map Grid.toRows)
private def box5674_7_gram63_run40 : Option (Grid 12) := box5674_7_gram63_run40Rows.map Grid.ofRows
private theorem box5674_7_gram63_run40_eq : (box5674_7_gram63_run32.bind (run row5674Orientation.signs 8 0x329691629321213032103296932121303210329691629321)) = box5674_7_gram63_run40 := by decide +kernel

private def box5674_7_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_run40.bind (run row5674Orientation.signs 4 0x3296916293212130))).map Grid.toRows)
private def box5674_7_gram63_run48 : Option (Grid 12) := box5674_7_gram63_run48Rows.map Grid.ofRows
private theorem box5674_7_gram63_run48_eq : (box5674_7_gram63_run40.bind (run row5674Orientation.signs 4 0x3296916293212130)) = box5674_7_gram63_run48 := by decide +kernel

private theorem box5674_7_gram63_run : box5674_7_gram1_right.bind (run row5674Orientation.signs 52 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329693212130321032969321213032103296916293212130329681949321) = box5674_7_gram63_run48 :=
  run_from_eq row5674Orientation.signs 8 44 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329693212130321032969321213032103296916293212130329681949321 box5674_7_gram63_run0_eq (run_from_eq row5674Orientation.signs 8 36 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296932121303210329693212130 box5674_7_gram63_run8_eq (run_from_eq row5674Orientation.signs 8 28 0x329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296932121303210329691629321213032103296916293212130 box5674_7_gram63_run16_eq (run_from_eq row5674Orientation.signs 8 20 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296 box5674_7_gram63_run24_eq (run_from_eq row5674Orientation.signs 8 12 0x32969162932121303210329693212130321032969162932121303210329693212130321032969162 box5674_7_gram63_run32_eq (run_from_eq row5674Orientation.signs 8 4 0x329691629321213032103296932121303210329691629321 box5674_7_gram63_run40_eq (box5674_7_gram63_run48_eq))))))

private def box5674_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram63_run48 0 0 7 9 (-160344178163677) false).map Grid.toRows)
private def box5674_7_gram63_left : Option (Grid 12) := box5674_7_gram63_leftRows.map Grid.ofRows
private theorem box5674_7_gram63_left_eq : splitChild? row5674Orientation.signs box5674_7_gram63_run48 0 0 7 9 (-160344178163677) false = box5674_7_gram63_left := by decide +kernel

private def box5674_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram63_run48 0 0 7 9 (-160344178163677) true).map Grid.toRows)
private def box5674_7_gram63_right : Option (Grid 12) := box5674_7_gram63_rightRows.map Grid.ofRows
private theorem box5674_7_gram63_right_eq : splitChild? row5674Orientation.signs box5674_7_gram63_run48 0 0 7 9 (-160344178163677) true = box5674_7_gram63_right := by decide +kernel

private def box5674_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_left.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210))).map Grid.toRows)
private def box5674_7_gram64_run0 : Option (Grid 12) := box5674_7_gram64_run0Rows.map Grid.ofRows
private theorem box5674_7_gram64_run0_eq : (box5674_7_gram63_left.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210)) = box5674_7_gram64_run0 := by decide +kernel

private def box5674_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run0.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram64_run8 : Option (Grid 12) := box5674_7_gram64_run8Rows.map Grid.ofRows
private theorem box5674_7_gram64_run8_eq : (box5674_7_gram64_run0.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_7_gram64_run8 := by decide +kernel

private def box5674_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run8.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_7_gram64_run16 : Option (Grid 12) := box5674_7_gram64_run16Rows.map Grid.ofRows
private theorem box5674_7_gram64_run16_eq : (box5674_7_gram64_run8.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_7_gram64_run16 := by decide +kernel

private def box5674_7_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run16.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_7_gram64_run24 : Option (Grid 12) := box5674_7_gram64_run24Rows.map Grid.ofRows
private theorem box5674_7_gram64_run24_eq : (box5674_7_gram64_run16.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_7_gram64_run24 := by decide +kernel

private def box5674_7_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run24.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_7_gram64_run32 : Option (Grid 12) := box5674_7_gram64_run32Rows.map Grid.ofRows
private theorem box5674_7_gram64_run32_eq : (box5674_7_gram64_run24.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_7_gram64_run32 := by decide +kernel

private def box5674_7_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run32.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_7_gram64_run40 : Option (Grid 12) := box5674_7_gram64_run40Rows.map Grid.ofRows
private theorem box5674_7_gram64_run40_eq : (box5674_7_gram64_run32.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162)) = box5674_7_gram64_run40 := by decide +kernel

private def box5674_7_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run40.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram64_run48 : Option (Grid 12) := box5674_7_gram64_run48Rows.map Grid.ofRows
private theorem box5674_7_gram64_run48_eq : (box5674_7_gram64_run40.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130)) = box5674_7_gram64_run48 := by decide +kernel

private def box5674_7_gram64_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run48.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362))).map Grid.toRows)
private def box5674_7_gram64_run56 : Option (Grid 12) := box5674_7_gram64_run56Rows.map Grid.ofRows
private theorem box5674_7_gram64_run56_eq : (box5674_7_gram64_run48.bind (run row5674Orientation.signs 8 0xb4973296b2939162b9329321213032103296b2939362)) = box5674_7_gram64_run56 := by decide +kernel

private def box5674_7_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_run56.bind (run row5674Orientation.signs 3 0xb4973296b293))).map Grid.toRows)
private def box5674_7_gram64_run64 : Option (Grid 12) := box5674_7_gram64_run64Rows.map Grid.ofRows
private theorem box5674_7_gram64_run64_eq : (box5674_7_gram64_run56.bind (run row5674Orientation.signs 3 0xb4973296b293)) = box5674_7_gram64_run64 := by decide +kernel

private theorem box5674_7_gram64_run : box5674_7_gram63_left.bind (run row5674Orientation.signs 67 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210) = box5674_7_gram64_run64 :=
  run_from_eq row5674Orientation.signs 8 59 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210 box5674_7_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 51 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_7_gram64_run8_eq (run_from_eq row5674Orientation.signs 8 43 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_7_gram64_run16_eq (run_from_eq row5674Orientation.signs 8 35 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_7_gram64_run24_eq (run_from_eq row5674Orientation.signs 8 27 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_7_gram64_run32_eq (run_from_eq row5674Orientation.signs 8 19 0xb4973296b2939162b9329321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162 box5674_7_gram64_run40_eq (run_from_eq row5674Orientation.signs 8 11 0xb4973296b2939162b9329321213032103296b293936291629321213032103296916293212130 box5674_7_gram64_run48_eq (run_from_eq row5674Orientation.signs 8 3 0xb4973296b2939162b9329321213032103296b2939362 box5674_7_gram64_run56_eq (box5674_7_gram64_run64_eq))))))))

private def box5674_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram64_run64 0 0 3 9 (-98099704096957) false).map Grid.toRows)
private def box5674_7_gram64_left : Option (Grid 12) := box5674_7_gram64_leftRows.map Grid.ofRows
private theorem box5674_7_gram64_left_eq : splitChild? row5674Orientation.signs box5674_7_gram64_run64 0 0 3 9 (-98099704096957) false = box5674_7_gram64_left := by decide +kernel

private def box5674_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram64_run64 0 0 3 9 (-98099704096957) true).map Grid.toRows)
private def box5674_7_gram64_right : Option (Grid 12) := box5674_7_gram64_rightRows.map Grid.ofRows
private theorem box5674_7_gram64_right_eq : splitChild? row5674Orientation.signs box5674_7_gram64_run64 0 0 3 9 (-98099704096957) true = box5674_7_gram64_right := by decide +kernel

private def box5674_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_left.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b29372937193b162b9329132932121303210))).map Grid.toRows)
private def box5674_7_gram65_run0 : Option (Grid 12) := box5674_7_gram65_run0Rows.map Grid.ofRows
private theorem box5674_7_gram65_run0_eq : (box5674_7_gram64_left.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b29372937193b162b9329132932121303210)) = box5674_7_gram65_run0 := by decide +kernel

private def box5674_7_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram65_run0.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b293))).map Grid.toRows)
private def box5674_7_gram65_run8 : Option (Grid 12) := box5674_7_gram65_run8Rows.map Grid.ofRows
private theorem box5674_7_gram65_run8_eq : (box5674_7_gram65_run0.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b293)) = box5674_7_gram65_run8 := by decide +kernel

private def box5674_7_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram65_run8.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b741932121303210))).map Grid.toRows)
private def box5674_7_gram65_run16 : Option (Grid 12) := box5674_7_gram65_run16Rows.map Grid.ofRows
private theorem box5674_7_gram65_run16_eq : (box5674_7_gram65_run8.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b741932121303210)) = box5674_7_gram65_run16 := by decide +kernel

private def box5674_7_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram65_run16.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b932))).map Grid.toRows)
private def box5674_7_gram65_run24 : Option (Grid 12) := box5674_7_gram65_run24Rows.map Grid.ofRows
private theorem box5674_7_gram65_run24_eq : (box5674_7_gram65_run16.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b932)) = box5674_7_gram65_run24 := by decide +kernel

private def box5674_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram65_run24.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3))).map Grid.toRows)
private def box5674_7_gram65_run32 : Option (Grid 12) := box5674_7_gram65_run32Rows.map Grid.ofRows
private theorem box5674_7_gram65_run32_eq : (box5674_7_gram65_run24.bind (run row5674Orientation.signs 8 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3)) = box5674_7_gram65_run32 := by decide +kernel

private def box5674_7_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram65_run32.bind (run row5674Orientation.signs 7 0xb791b941b721b740b43021303210))).map Grid.toRows)
private def box5674_7_gram65_run40 : Option (Grid 12) := box5674_7_gram65_run40Rows.map Grid.ofRows
private theorem box5674_7_gram65_run40_eq : (box5674_7_gram65_run32.bind (run row5674Orientation.signs 7 0xb791b941b721b740b43021303210)) = box5674_7_gram65_run40 := by decide +kernel

private theorem box5674_7_gram65_run : box5674_7_gram64_left.bind (run row5674Orientation.signs 47 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b29372937193b162b9329132932121303210) = box5674_7_gram65_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b29372937193b162b9329132932121303210 box5674_7_gram65_run0_eq (run_from_eq row5674Orientation.signs 8 31 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b293 box5674_7_gram65_run8_eq (run_from_eq row5674Orientation.signs 8 23 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b741932121303210 box5674_7_gram65_run16_eq (run_from_eq row5674Orientation.signs 8 15 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b932 box5674_7_gram65_run24_eq (run_from_eq row5674Orientation.signs 8 7 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3 box5674_7_gram65_run32_eq (box5674_7_gram65_run40_eq)))))

def box5674_7_gram65 : Tree 12 := .close 47 0xb791b941b721b740b4302130321072a921b6b3963296a295b184b07471b3b793b293729371938192b162b062b93291324391b4714071b74193212130321095b88297b3963296b19471b3b793b29372937193b162b9329132932121303210
private theorem box5674_7_gram65_checked : box5674_7_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram64_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram65_run (by decide +kernel)

private def box5674_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram64_right.bind (run row5674Orientation.signs 6 0x312021b63296b194b293b932))).map Grid.toRows)
private def box5674_7_gram66_run0 : Option (Grid 12) := box5674_7_gram66_run0Rows.map Grid.ofRows
private theorem box5674_7_gram66_run0_eq : (box5674_7_gram64_right.bind (run row5674Orientation.signs 6 0x312021b63296b194b293b932)) = box5674_7_gram66_run0 := by decide +kernel

private theorem box5674_7_gram66_run : box5674_7_gram64_right.bind (run row5674Orientation.signs 6 0x312021b63296b194b293b932) = box5674_7_gram66_run0 :=
  box5674_7_gram66_run0_eq

def box5674_7_gram66 : Tree 12 := .close 6 0x312021b63296b194b293b932
private theorem box5674_7_gram66_checked : box5674_7_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram64_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram66_run (by decide +kernel)

def box5674_7_gram64 : Tree 12 := .split 67 0xb4973296b2939162b9329321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321074a998a732969162932121303210 3 9 (-98099704096957) box5674_7_gram65 box5674_7_gram66
private theorem box5674_7_gram64_checked : box5674_7_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box5674_7_gram64_run box5674_7_gram64_left_eq box5674_7_gram64_right_eq box5674_7_gram65_checked box5674_7_gram66_checked

private def box5674_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram63_right.bind (run row5674Orientation.signs 8 0xa39732969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_7_gram67_run0 : Option (Grid 12) := box5674_7_gram67_run0Rows.map Grid.ofRows
private theorem box5674_7_gram67_run0_eq : (box5674_7_gram63_right.bind (run row5674Orientation.signs 8 0xa39732969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_7_gram67_run0 := by decide +kernel

private def box5674_7_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_run0.bind (run row5674Orientation.signs 8 0xa397329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_7_gram67_run8 : Option (Grid 12) := box5674_7_gram67_run8Rows.map Grid.ofRows
private theorem box5674_7_gram67_run8_eq : (box5674_7_gram67_run0.bind (run row5674Orientation.signs 8 0xa397329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_7_gram67_run8 := by decide +kernel

private def box5674_7_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_run8.bind (run row5674Orientation.signs 8 0xa3973296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_7_gram67_run16 : Option (Grid 12) := box5674_7_gram67_run16Rows.map Grid.ofRows
private theorem box5674_7_gram67_run16_eq : (box5674_7_gram67_run8.bind (run row5674Orientation.signs 8 0xa3973296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_7_gram67_run16 := by decide +kernel

private def box5674_7_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_run16.bind (run row5674Orientation.signs 8 0xa39732969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_7_gram67_run24 : Option (Grid 12) := box5674_7_gram67_run24Rows.map Grid.ofRows
private theorem box5674_7_gram67_run24_eq : (box5674_7_gram67_run16.bind (run row5674Orientation.signs 8 0xa39732969162932121303210329691629321213032103296)) = box5674_7_gram67_run24 := by decide +kernel

private def box5674_7_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_run24.bind (run row5674Orientation.signs 4 0xa397329691629321))).map Grid.toRows)
private def box5674_7_gram67_run32 : Option (Grid 12) := box5674_7_gram67_run32Rows.map Grid.ofRows
private theorem box5674_7_gram67_run32_eq : (box5674_7_gram67_run24.bind (run row5674Orientation.signs 4 0xa397329691629321)) = box5674_7_gram67_run32 := by decide +kernel

private theorem box5674_7_gram67_run : box5674_7_gram63_right.bind (run row5674Orientation.signs 36 0xa39732969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_7_gram67_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0xa39732969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_7_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 20 0xa397329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_7_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 12 0xa3973296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_7_gram67_run16_eq (run_from_eq row5674Orientation.signs 8 4 0xa39732969162932121303210329691629321213032103296 box5674_7_gram67_run24_eq (box5674_7_gram67_run32_eq))))

private def box5674_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram67_run32 0 0 3 9 (-98099704096957) false).map Grid.toRows)
private def box5674_7_gram67_left : Option (Grid 12) := box5674_7_gram67_leftRows.map Grid.ofRows
private theorem box5674_7_gram67_left_eq : splitChild? row5674Orientation.signs box5674_7_gram67_run32 0 0 3 9 (-98099704096957) false = box5674_7_gram67_left := by decide +kernel

private def box5674_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_7_gram67_run32 0 0 3 9 (-98099704096957) true).map Grid.toRows)
private def box5674_7_gram67_right : Option (Grid 12) := box5674_7_gram67_rightRows.map Grid.ofRows
private theorem box5674_7_gram67_right_eq : splitChild? row5674Orientation.signs box5674_7_gram67_run32 0 0 3 9 (-98099704096957) true = box5674_7_gram67_right := by decide +kernel

private def box5674_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_left.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321213032103296b2939132932121303210))).map Grid.toRows)
private def box5674_7_gram68_run0 : Option (Grid 12) := box5674_7_gram68_run0Rows.map Grid.ofRows
private theorem box5674_7_gram68_run0_eq : (box5674_7_gram67_left.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321213032103296b2939132932121303210)) = box5674_7_gram68_run0 := by decide +kernel

private def box5674_7_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram68_run0.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321))).map Grid.toRows)
private def box5674_7_gram68_run8 : Option (Grid 12) := box5674_7_gram68_run8Rows.map Grid.ofRows
private theorem box5674_7_gram68_run8_eq : (box5674_7_gram68_run0.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321)) = box5674_7_gram68_run8 := by decide +kernel

private def box5674_7_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram68_run8.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b4304230213042103210))).map Grid.toRows)
private def box5674_7_gram68_run16 : Option (Grid 12) := box5674_7_gram68_run16Rows.map Grid.ofRows
private theorem box5674_7_gram68_run16_eq : (box5674_7_gram68_run8.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b4304230213042103210)) = box5674_7_gram68_run16 := by decide +kernel

private def box5674_7_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram68_run16.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132))).map Grid.toRows)
private def box5674_7_gram68_run24 : Option (Grid 12) := box5674_7_gram68_run24Rows.map Grid.ofRows
private theorem box5674_7_gram68_run24_eq : (box5674_7_gram68_run16.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132)) = box5674_7_gram68_run24 := by decide +kernel

private def box5674_7_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram68_run24.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b92193212130))).map Grid.toRows)
private def box5674_7_gram68_run32 : Option (Grid 12) := box5674_7_gram68_run32Rows.map Grid.ofRows
private theorem box5674_7_gram68_run32_eq : (box5674_7_gram68_run24.bind (run row5674Orientation.signs 8 0x321021b63296b194b941b92193212130)) = box5674_7_gram68_run32 := by decide +kernel

private theorem box5674_7_gram68_run : box5674_7_gram67_left.bind (run row5674Orientation.signs 40 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321213032103296b2939132932121303210) = box5674_7_gram68_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321213032103296b2939132932121303210 box5674_7_gram68_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321 box5674_7_gram68_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b4304230213042103210 box5674_7_gram68_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132 box5674_7_gram68_run24_eq (box5674_7_gram68_run32_eq))))

def box5674_7_gram68 : Tree 12 := .close 40 0x321021b63296b194b941b921932121303210b4963296b1946492b162b9329132429192619321b43042302130421032103296b293b06291324391409190319321213032103296b2939132932121303210
private theorem box5674_7_gram68_checked : box5674_7_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box5674_7_gram68_run (by decide +kernel)

private def box5674_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram67_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2939263b3a29362ba32a3973296a2b3ba93b2939362b932))).map Grid.toRows)
private def box5674_7_gram69_run0 : Option (Grid 12) := box5674_7_gram69_run0Rows.map Grid.ofRows
private theorem box5674_7_gram69_run0_eq : (box5674_7_gram67_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2939263b3a29362ba32a3973296a2b3ba93b2939362b932)) = box5674_7_gram69_run0 := by decide +kernel

private def box5674_7_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_7_gram69_run0.bind (run row5674Orientation.signs 6 0x92a5a2b3b2939263b3a29362))).map Grid.toRows)
private def box5674_7_gram69_run8 : Option (Grid 12) := box5674_7_gram69_run8Rows.map Grid.ofRows
private theorem box5674_7_gram69_run8_eq : (box5674_7_gram69_run0.bind (run row5674Orientation.signs 6 0x92a5a2b3b2939263b3a29362)) = box5674_7_gram69_run8 := by decide +kernel

private theorem box5674_7_gram69_run : box5674_7_gram67_right.bind (run row5674Orientation.signs 14 0x92a5a2b3b2939263b3a29362ba32a3973296a2b3ba93b2939362b932) = box5674_7_gram69_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x92a5a2b3b2939263b3a29362ba32a3973296a2b3ba93b2939362b932 box5674_7_gram69_run0_eq (box5674_7_gram69_run8_eq)

def box5674_7_gram69 : Tree 12 := .close 14 0x92a5a2b3b2939263b3a29362ba32a3973296a2b3ba93b2939362b932
private theorem box5674_7_gram69_checked : box5674_7_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram67_right = true :=
  Tree.checkToFrom_close_eq box5674_7_gram69_run (by decide +kernel)

def box5674_7_gram67 : Tree 12 := .split 36 0xa39732969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-98099704096957) box5674_7_gram68 box5674_7_gram69
private theorem box5674_7_gram67_checked : box5674_7_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram63_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram67_run box5674_7_gram67_left_eq box5674_7_gram67_right_eq box5674_7_gram68_checked box5674_7_gram69_checked

def box5674_7_gram63 : Tree 12 := .split 52 0x3296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329693212130321032969321213032103296916293212130329681949321 7 9 (-160344178163677) box5674_7_gram64 box5674_7_gram67
theorem box5674_7_gram63_checked : box5674_7_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_7_gram63_run box5674_7_gram63_left_eq box5674_7_gram63_right_eq box5674_7_gram64_checked box5674_7_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
