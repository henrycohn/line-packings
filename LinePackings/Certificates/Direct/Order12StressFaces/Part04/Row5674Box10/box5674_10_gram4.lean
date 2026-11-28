module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram4_run : box5674_10_gram3_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram3_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram3_left

private def box5674_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram3_left 0 0 1 9 (66115196030450) false).map Grid.toRows)
private def box5674_10_gram4_left : Option (Grid 12) := box5674_10_gram4_leftRows.map Grid.ofRows
private theorem box5674_10_gram4_left_eq : splitChild? row5674Orientation.signs box5674_10_gram3_left 0 0 1 9 (66115196030450) false = box5674_10_gram4_left := by decide +kernel

private def box5674_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram3_left 0 0 1 9 (66115196030450) true).map Grid.toRows)
private def box5674_10_gram4_right : Option (Grid 12) := box5674_10_gram4_rightRows.map Grid.ofRows
private theorem box5674_10_gram4_right_eq : splitChild? row5674Orientation.signs box5674_10_gram3_left 0 0 1 9 (66115196030450) true = box5674_10_gram4_right := by decide +kernel

private def box5674_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram4_left.bind (run row5674Orientation.signs 8 0x98747498987474989874749898747498829798747231749871949874))).map Grid.toRows)
private def box5674_10_gram5_run0 : Option (Grid 12) := box5674_10_gram5_run0Rows.map Grid.ofRows
private theorem box5674_10_gram5_run0_eq : (box5674_10_gram4_left.bind (run row5674Orientation.signs 8 0x98747498987474989874749898747498829798747231749871949874)) = box5674_10_gram5_run0 := by decide +kernel

private def box5674_10_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram5_run0.bind (run row5674Orientation.signs 6 0x987474989874749898747498))).map Grid.toRows)
private def box5674_10_gram5_run8 : Option (Grid 12) := box5674_10_gram5_run8Rows.map Grid.ofRows
private theorem box5674_10_gram5_run8_eq : (box5674_10_gram5_run0.bind (run row5674Orientation.signs 6 0x987474989874749898747498)) = box5674_10_gram5_run8 := by decide +kernel

private theorem box5674_10_gram5_run : box5674_10_gram4_left.bind (run row5674Orientation.signs 14 0x98747498987474989874749898747498829798747231749871949874) = box5674_10_gram5_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x98747498987474989874749898747498829798747231749871949874 box5674_10_gram5_run0_eq (box5674_10_gram5_run8_eq)

private def box5674_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram5_run8 0 0 3 9 (-168393114622709) false).map Grid.toRows)
private def box5674_10_gram5_left : Option (Grid 12) := box5674_10_gram5_leftRows.map Grid.ofRows
private theorem box5674_10_gram5_left_eq : splitChild? row5674Orientation.signs box5674_10_gram5_run8 0 0 3 9 (-168393114622709) false = box5674_10_gram5_left := by decide +kernel

private def box5674_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram5_run8 0 0 3 9 (-168393114622709) true).map Grid.toRows)
private def box5674_10_gram5_right : Option (Grid 12) := box5674_10_gram5_rightRows.map Grid.ofRows
private theorem box5674_10_gram5_right_eq : splitChild? row5674Orientation.signs box5674_10_gram5_run8 0 0 3 9 (-168393114622709) true = box5674_10_gram5_right := by decide +kernel

private def box5674_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_10_gram6_run0 : Option (Grid 12) := box5674_10_gram6_run0Rows.map Grid.ofRows
private theorem box5674_10_gram6_run0_eq : (box5674_10_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_10_gram6_run0 := by decide +kernel

private theorem box5674_10_gram6_run : box5674_10_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_10_gram6_run0 :=
  box5674_10_gram6_run0_eq

def box5674_10_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_10_gram6_checked : box5674_10_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram6_run (by decide +kernel)

private def box5674_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram5_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_10_gram7_run0 : Option (Grid 12) := box5674_10_gram7_run0Rows.map Grid.ofRows
private theorem box5674_10_gram7_run0_eq : (box5674_10_gram5_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_10_gram7_run0 := by decide +kernel

private theorem box5674_10_gram7_run : box5674_10_gram5_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_10_gram7_run0 :=
  box5674_10_gram7_run0_eq

private def box5674_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram7_run0 0 0 7 9 (-184920933208459) false).map Grid.toRows)
private def box5674_10_gram7_left : Option (Grid 12) := box5674_10_gram7_leftRows.map Grid.ofRows
private theorem box5674_10_gram7_left_eq : splitChild? row5674Orientation.signs box5674_10_gram7_run0 0 0 7 9 (-184920933208459) false = box5674_10_gram7_left := by decide +kernel

private def box5674_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram7_run0 0 0 7 9 (-184920933208459) true).map Grid.toRows)
private def box5674_10_gram7_right : Option (Grid 12) := box5674_10_gram7_rightRows.map Grid.ofRows
private theorem box5674_10_gram7_right_eq : splitChild? row5674Orientation.signs box5674_10_gram7_run0 0 0 7 9 (-184920933208459) true = box5674_10_gram7_right := by decide +kernel

private def box5674_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_10_gram8_run0 : Option (Grid 12) := box5674_10_gram8_run0Rows.map Grid.ofRows
private theorem box5674_10_gram8_run0_eq : (box5674_10_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_10_gram8_run0 := by decide +kernel

private theorem box5674_10_gram8_run : box5674_10_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_10_gram8_run0 :=
  box5674_10_gram8_run0_eq

def box5674_10_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_10_gram8_checked : box5674_10_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram8_run (by decide +kernel)

private def box5674_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram7_right.bind (run row5674Orientation.signs 8 0xb18480918031b4988194b932839683a7a897a397))).map Grid.toRows)
private def box5674_10_gram9_run0 : Option (Grid 12) := box5674_10_gram9_run0Rows.map Grid.ofRows
private theorem box5674_10_gram9_run0_eq : (box5674_10_gram7_right.bind (run row5674Orientation.signs 8 0xb18480918031b4988194b932839683a7a897a397)) = box5674_10_gram9_run0 := by decide +kernel

private def box5674_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram9_run0.bind (run row5674Orientation.signs 2 0xb1848091))).map Grid.toRows)
private def box5674_10_gram9_run8 : Option (Grid 12) := box5674_10_gram9_run8Rows.map Grid.ofRows
private theorem box5674_10_gram9_run8_eq : (box5674_10_gram9_run0.bind (run row5674Orientation.signs 2 0xb1848091)) = box5674_10_gram9_run8 := by decide +kernel

private theorem box5674_10_gram9_run : box5674_10_gram7_right.bind (run row5674Orientation.signs 10 0xb18480918031b4988194b932839683a7a897a397) = box5674_10_gram9_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xb18480918031b4988194b932839683a7a897a397 box5674_10_gram9_run0_eq (box5674_10_gram9_run8_eq)

private def box5674_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram9_run8 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram9_left : Option (Grid 12) := box5674_10_gram9_leftRows.map Grid.ofRows
private theorem box5674_10_gram9_left_eq : splitChild? row5674Orientation.signs box5674_10_gram9_run8 0 0 1 9 (45260457447350) false = box5674_10_gram9_left := by decide +kernel

private def box5674_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram9_run8 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram9_right : Option (Grid 12) := box5674_10_gram9_rightRows.map Grid.ofRows
private theorem box5674_10_gram9_right_eq : splitChild? row5674Orientation.signs box5674_10_gram9_run8 0 0 1 9 (45260457447350) true = box5674_10_gram9_right := by decide +kernel

private def box5674_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram9_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b93286914391b29182918091409192619870))).map Grid.toRows)
private def box5674_10_gram10_run0 : Option (Grid 12) := box5674_10_gram10_run0Rows.map Grid.ofRows
private theorem box5674_10_gram10_run0_eq : (box5674_10_gram9_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b93286914391b29182918091409192619870)) = box5674_10_gram10_run0 := by decide +kernel

private def box5674_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram10_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b932))).map Grid.toRows)
private def box5674_10_gram10_run8 : Option (Grid 12) := box5674_10_gram10_run8Rows.map Grid.ofRows
private theorem box5674_10_gram10_run8_eq : (box5674_10_gram10_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b932)) = box5674_10_gram10_run8 := by decide +kernel

private def box5674_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram10_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194))).map Grid.toRows)
private def box5674_10_gram10_run16 : Option (Grid 12) := box5674_10_gram10_run16Rows.map Grid.ofRows
private theorem box5674_10_gram10_run16_eq : (box5674_10_gram10_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194)) = box5674_10_gram10_run16 := by decide +kernel

private def box5674_10_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram10_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194))).map Grid.toRows)
private def box5674_10_gram10_run24 : Option (Grid 12) := box5674_10_gram10_run24Rows.map Grid.ofRows
private theorem box5674_10_gram10_run24_eq : (box5674_10_gram10_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194)) = box5674_10_gram10_run24 := by decide +kernel

private def box5674_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram10_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198))).map Grid.toRows)
private def box5674_10_gram10_run32 : Option (Grid 12) := box5674_10_gram10_run32Rows.map Grid.ofRows
private theorem box5674_10_gram10_run32_eq : (box5674_10_gram10_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184b961b980b43095b8b198)) = box5674_10_gram10_run32 := by decide +kernel

private def box5674_10_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram10_run32.bind (run row5674Orientation.signs 3 0x321032a992b6))).map Grid.toRows)
private def box5674_10_gram10_run40 : Option (Grid 12) := box5674_10_gram10_run40Rows.map Grid.ofRows
private theorem box5674_10_gram10_run40_eq : (box5674_10_gram10_run32.bind (run row5674Orientation.signs 3 0x321032a992b6)) = box5674_10_gram10_run40 := by decide +kernel

private theorem box5674_10_gram10_run : box5674_10_gram9_left.bind (run row5674Orientation.signs 43 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b93286914391b29182918091409192619870) = box5674_10_gram10_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b93286914391b29182918091409192619870 box5674_10_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b932 box5674_10_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194 box5674_10_gram10_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194 box5674_10_gram10_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x321032a992b621b6a295b184b961b980b43095b8b198 box5674_10_gram10_run32_eq (box5674_10_gram10_run40_eq)))))

def box5674_10_gram10 : Tree 12 := .close 43 0x321032a992b621b6a295b184b961b980b43095b8b198b062b291b0918091b9614031b9868194b184b162b0628691b2919870b4988194b184809280919870b49882b68092b93286914391b29182918091409192619870
private theorem box5674_10_gram10_checked : box5674_10_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram10_run (by decide +kernel)

private def box5674_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram9_right.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870b498a4978194b932b291829180919870))).map Grid.toRows)
private def box5674_10_gram11_run0 : Option (Grid 12) := box5674_10_gram11_run0Rows.map Grid.ofRows
private theorem box5674_10_gram11_run0_eq : (box5674_10_gram9_right.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870b498a4978194b932b291829180919870)) = box5674_10_gram11_run0 := by decide +kernel

private def box5674_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram11_run0.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870))).map Grid.toRows)
private def box5674_10_gram11_run8 : Option (Grid 12) := box5674_10_gram11_run8Rows.map Grid.ofRows
private theorem box5674_10_gram11_run8_eq : (box5674_10_gram11_run0.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870)) = box5674_10_gram11_run8 := by decide +kernel

private def box5674_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram11_run8.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b291))).map Grid.toRows)
private def box5674_10_gram11_run16 : Option (Grid 12) := box5674_10_gram11_run16Rows.map Grid.ofRows
private theorem box5674_10_gram11_run16_eq : (box5674_10_gram11_run8.bind (run row5674Orientation.signs 8 0xb184b498b932b291b184b498a4974031987043a974988092b932b291)) = box5674_10_gram11_run16 := by decide +kernel

private def box5674_10_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram11_run16.bind (run row5674Orientation.signs 6 0xb184b498b932b291b184b498))).map Grid.toRows)
private def box5674_10_gram11_run24 : Option (Grid 12) := box5674_10_gram11_run24Rows.map Grid.ofRows
private theorem box5674_10_gram11_run24_eq : (box5674_10_gram11_run16.bind (run row5674Orientation.signs 6 0xb184b498b932b291b184b498)) = box5674_10_gram11_run24 := by decide +kernel

private theorem box5674_10_gram11_run : box5674_10_gram9_right.bind (run row5674Orientation.signs 30 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870b498a4978194b932b291829180919870) = box5674_10_gram11_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870b498a4978194b932b291829180919870 box5674_10_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 14 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870 box5674_10_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 6 0xb184b498b932b291b184b498a4974031987043a974988092b932b291 box5674_10_gram11_run16_eq (box5674_10_gram11_run24_eq)))

private def box5674_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram11_run24 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram11_left : Option (Grid 12) := box5674_10_gram11_leftRows.map Grid.ofRows
private theorem box5674_10_gram11_left_eq : splitChild? row5674Orientation.signs box5674_10_gram11_run24 0 0 3 9 (-148663832876677) false = box5674_10_gram11_left := by decide +kernel

private def box5674_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram11_run24 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram11_right : Option (Grid 12) := box5674_10_gram11_rightRows.map Grid.ofRows
private theorem box5674_10_gram11_right_eq : splitChild? row5674Orientation.signs box5674_10_gram11_run24 0 0 3 9 (-148663832876677) true = box5674_10_gram11_right := by decide +kernel

private def box5674_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram11_left.bind (run row5674Orientation.signs 8 0x326121306120321021b6b18432612190b430b3969063b062b9324391b29140919031))).map Grid.toRows)
private def box5674_10_gram12_run0 : Option (Grid 12) := box5674_10_gram12_run0Rows.map Grid.ofRows
private theorem box5674_10_gram12_run0_eq : (box5674_10_gram11_left.bind (run row5674Orientation.signs 8 0x326121306120321021b6b18432612190b430b3969063b062b9324391b29140919031)) = box5674_10_gram12_run0 := by decide +kernel

private def box5674_10_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram12_run0.bind (run row5674Orientation.signs 8 0x326121306120321021b6b18432612190b430))).map Grid.toRows)
private def box5674_10_gram12_run8 : Option (Grid 12) := box5674_10_gram12_run8Rows.map Grid.ofRows
private theorem box5674_10_gram12_run8_eq : (box5674_10_gram12_run0.bind (run row5674Orientation.signs 8 0x326121306120321021b6b18432612190b430)) = box5674_10_gram12_run8 := by decide +kernel

private def box5674_10_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram12_run8.bind (run row5674Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5674_10_gram12_run16 : Option (Grid 12) := box5674_10_gram12_run16Rows.map Grid.ofRows
private theorem box5674_10_gram12_run16_eq : (box5674_10_gram12_run8.bind (run row5674Orientation.signs 1 0x3261)) = box5674_10_gram12_run16 := by decide +kernel

private theorem box5674_10_gram12_run : box5674_10_gram11_left.bind (run row5674Orientation.signs 17 0x326121306120321021b6b18432612190b430b3969063b062b9324391b29140919031) = box5674_10_gram12_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x326121306120321021b6b18432612190b430b3969063b062b9324391b29140919031 box5674_10_gram12_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x326121306120321021b6b18432612190b430 box5674_10_gram12_run8_eq (box5674_10_gram12_run16_eq))

def box5674_10_gram12 : Tree 12 := .close 17 0x326121306120321021b6b18432612190b430b3969063b062b9324391b29140919031
private theorem box5674_10_gram12_checked : box5674_10_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram12_run (by decide +kernel)

private def box5674_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296a295b074a2b3ba93b793b162b062b932))).map Grid.toRows)
private def box5674_10_gram13_run0 : Option (Grid 12) := box5674_10_gram13_run0Rows.map Grid.ofRows
private theorem box5674_10_gram13_run0_eq : (box5674_10_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296a295b074a2b3ba93b793b162b062b932)) = box5674_10_gram13_run0 := by decide +kernel

private def box5674_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296))).map Grid.toRows)
private def box5674_10_gram13_run8 : Option (Grid 12) := box5674_10_gram13_run8Rows.map Grid.ofRows
private theorem box5674_10_gram13_run8_eq : (box5674_10_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296)) = box5674_10_gram13_run8 := by decide +kernel

private def box5674_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram13_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932))).map Grid.toRows)
private def box5674_10_gram13_run16 : Option (Grid 12) := box5674_10_gram13_run16Rows.map Grid.ofRows
private theorem box5674_10_gram13_run16_eq : (box5674_10_gram13_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932)) = box5674_10_gram13_run16 := by decide +kernel

private def box5674_10_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram13_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b3963296))).map Grid.toRows)
private def box5674_10_gram13_run24 : Option (Grid 12) := box5674_10_gram13_run24Rows.map Grid.ofRows
private theorem box5674_10_gram13_run24_eq : (box5674_10_gram13_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b3963296)) = box5674_10_gram13_run24 := by decide +kernel

private theorem box5674_10_gram13_run : box5674_10_gram11_right.bind (run row5674Orientation.signs 32 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296a295b074a2b3ba93b793b162b062b932) = box5674_10_gram13_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296a295b074a2b3ba93b793b162b062b932 box5674_10_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296 box5674_10_gram13_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932 box5674_10_gram13_run16_eq (box5674_10_gram13_run24_eq)))

def box5674_10_gram13 : Tree 12 := .close 32 0x62b1b261b1302130321021b6b396329692a5b184a2b3b9a3b2a3ba93b062b932b291b031b430213043a9a397b3963296a295b074a2b3ba93b793b162b062b932
private theorem box5674_10_gram13_checked : box5674_10_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram13_run (by decide +kernel)

def box5674_10_gram11 : Tree 12 := .split 30 0xb184b498b932b291b184b498a4974031987043a974988092b932b2918291809198708194b184809280919870b498a4978194b932b291829180919870 3 9 (-148663832876677) box5674_10_gram12 box5674_10_gram13
private theorem box5674_10_gram11_checked : box5674_10_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram11_run box5674_10_gram11_left_eq box5674_10_gram11_right_eq box5674_10_gram12_checked box5674_10_gram13_checked

def box5674_10_gram9 : Tree 12 := .split 10 0xb18480918031b4988194b932839683a7a897a397 1 9 (45260457447350) box5674_10_gram10 box5674_10_gram11
private theorem box5674_10_gram9_checked : box5674_10_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram9_run box5674_10_gram9_left_eq box5674_10_gram9_right_eq box5674_10_gram10_checked box5674_10_gram11_checked

def box5674_10_gram7 : Tree 12 := .split 1 0x9063 7 9 (-184920933208459) box5674_10_gram8 box5674_10_gram9
private theorem box5674_10_gram7_checked : box5674_10_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram7_run box5674_10_gram7_left_eq box5674_10_gram7_right_eq box5674_10_gram8_checked box5674_10_gram9_checked

def box5674_10_gram5 : Tree 12 := .split 14 0x98747498987474989874749898747498829798747231749871949874 3 9 (-168393114622709) box5674_10_gram6 box5674_10_gram7
private theorem box5674_10_gram5_checked : box5674_10_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram5_run box5674_10_gram5_left_eq box5674_10_gram5_right_eq box5674_10_gram6_checked box5674_10_gram7_checked

private def box5674_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram4_right.bind (run row5674Orientation.signs 2 0x98747498))).map Grid.toRows)
private def box5674_10_gram14_run0 : Option (Grid 12) := box5674_10_gram14_run0Rows.map Grid.ofRows
private theorem box5674_10_gram14_run0_eq : (box5674_10_gram4_right.bind (run row5674Orientation.signs 2 0x98747498)) = box5674_10_gram14_run0 := by decide +kernel

private theorem box5674_10_gram14_run : box5674_10_gram4_right.bind (run row5674Orientation.signs 2 0x98747498) = box5674_10_gram14_run0 :=
  box5674_10_gram14_run0_eq

private def box5674_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram14_run0 0 0 3 9 (-157968853261097) false).map Grid.toRows)
private def box5674_10_gram14_left : Option (Grid 12) := box5674_10_gram14_leftRows.map Grid.ofRows
private theorem box5674_10_gram14_left_eq : splitChild? row5674Orientation.signs box5674_10_gram14_run0 0 0 3 9 (-157968853261097) false = box5674_10_gram14_left := by decide +kernel

private def box5674_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram14_run0 0 0 3 9 (-157968853261097) true).map Grid.toRows)
private def box5674_10_gram14_right : Option (Grid 12) := box5674_10_gram14_rightRows.map Grid.ofRows
private theorem box5674_10_gram14_right_eq : splitChild? row5674Orientation.signs box5674_10_gram14_run0 0 0 3 9 (-157968853261097) true = box5674_10_gram14_right := by decide +kernel

private def box5674_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram15_run0 : Option (Grid 12) := box5674_10_gram15_run0Rows.map Grid.ofRows
private theorem box5674_10_gram15_run0_eq : (box5674_10_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram15_run0 := by decide +kernel

private theorem box5674_10_gram15_run : box5674_10_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram15_run0 :=
  box5674_10_gram15_run0_eq

def box5674_10_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram15_checked : box5674_10_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram15_run (by decide +kernel)

private def box5674_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram14_right.bind (run row5674Orientation.signs 8 0xb2a3ba933210b396a295b9322130a3973296b293))).map Grid.toRows)
private def box5674_10_gram16_run0 : Option (Grid 12) := box5674_10_gram16_run0Rows.map Grid.ofRows
private theorem box5674_10_gram16_run0_eq : (box5674_10_gram14_right.bind (run row5674Orientation.signs 8 0xb2a3ba933210b396a295b9322130a3973296b293)) = box5674_10_gram16_run0 := by decide +kernel

private def box5674_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram16_run0.bind (run row5674Orientation.signs 2 0xb2a3ba93))).map Grid.toRows)
private def box5674_10_gram16_run8 : Option (Grid 12) := box5674_10_gram16_run8Rows.map Grid.ofRows
private theorem box5674_10_gram16_run8_eq : (box5674_10_gram16_run0.bind (run row5674Orientation.signs 2 0xb2a3ba93)) = box5674_10_gram16_run8 := by decide +kernel

private theorem box5674_10_gram16_run : box5674_10_gram14_right.bind (run row5674Orientation.signs 10 0xb2a3ba933210b396a295b9322130a3973296b293) = box5674_10_gram16_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xb2a3ba933210b396a295b9322130a3973296b293 box5674_10_gram16_run0_eq (box5674_10_gram16_run8_eq)

private def box5674_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram16_run8 0 0 7 9 (-184920933208459) false).map Grid.toRows)
private def box5674_10_gram16_left : Option (Grid 12) := box5674_10_gram16_leftRows.map Grid.ofRows
private theorem box5674_10_gram16_left_eq : splitChild? row5674Orientation.signs box5674_10_gram16_run8 0 0 7 9 (-184920933208459) false = box5674_10_gram16_left := by decide +kernel

private def box5674_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram16_run8 0 0 7 9 (-184920933208459) true).map Grid.toRows)
private def box5674_10_gram16_right : Option (Grid 12) := box5674_10_gram16_rightRows.map Grid.ofRows
private theorem box5674_10_gram16_right_eq : splitChild? row5674Orientation.signs box5674_10_gram16_run8 0 0 7 9 (-184920933208459) true = box5674_10_gram16_right := by decide +kernel

private def box5674_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram16_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_10_gram17_run0 : Option (Grid 12) := box5674_10_gram17_run0Rows.map Grid.ofRows
private theorem box5674_10_gram17_run0_eq : (box5674_10_gram16_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_10_gram17_run0 := by decide +kernel

private theorem box5674_10_gram17_run : box5674_10_gram16_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_10_gram17_run0 :=
  box5674_10_gram17_run0_eq

def box5674_10_gram17 : Tree 12 := .close 1 0x9074
private theorem box5674_10_gram17_checked : box5674_10_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram17_run (by decide +kernel)

private def box5674_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram16_right.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a397b396b932))).map Grid.toRows)
private def box5674_10_gram18_run0 : Option (Grid 12) := box5674_10_gram18_run0Rows.map Grid.ofRows
private theorem box5674_10_gram18_run0_eq : (box5674_10_gram16_right.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a397b396b932)) = box5674_10_gram18_run0 := by decide +kernel

private def box5674_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram18_run0.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295))).map Grid.toRows)
private def box5674_10_gram18_run8 : Option (Grid 12) := box5674_10_gram18_run8Rows.map Grid.ofRows
private theorem box5674_10_gram18_run8_eq : (box5674_10_gram18_run0.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295)) = box5674_10_gram18_run8 := by decide +kernel

private def box5674_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram18_run8.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932))).map Grid.toRows)
private def box5674_10_gram18_run16 : Option (Grid 12) := box5674_10_gram18_run16Rows.map Grid.ofRows
private theorem box5674_10_gram18_run16_eq : (box5674_10_gram18_run8.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932)) = box5674_10_gram18_run16 := by decide +kernel

private def box5674_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram18_run16.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_10_gram18_run24 : Option (Grid 12) := box5674_10_gram18_run24Rows.map Grid.ofRows
private theorem box5674_10_gram18_run24_eq : (box5674_10_gram18_run16.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2)) = box5674_10_gram18_run24 := by decide +kernel

private def box5674_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram18_run24.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3))).map Grid.toRows)
private def box5674_10_gram18_run32 : Option (Grid 12) := box5674_10_gram18_run32Rows.map Grid.ofRows
private theorem box5674_10_gram18_run32_eq : (box5674_10_gram18_run24.bind (run row5674Orientation.signs 8 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3)) = box5674_10_gram18_run32 := by decide +kernel

private def box5674_10_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram18_run32.bind (run row5674Orientation.signs 2 0x72a992a5))).map Grid.toRows)
private def box5674_10_gram18_run40 : Option (Grid 12) := box5674_10_gram18_run40Rows.map Grid.ofRows
private theorem box5674_10_gram18_run40_eq : (box5674_10_gram18_run32.bind (run row5674Orientation.signs 2 0x72a992a5)) = box5674_10_gram18_run40 := by decide +kernel

private theorem box5674_10_gram18_run : box5674_10_gram16_right.bind (run row5674Orientation.signs 42 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a397b396b932) = box5674_10_gram18_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a397b396b932 box5674_10_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295 box5674_10_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932 box5674_10_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2 box5674_10_gram18_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3 box5674_10_gram18_run32_eq (box5674_10_gram18_run40_eq)))))

def box5674_10_gram18 : Tree 12 := .close 42 0x72a992a5a2b3b2a37293b3a2ba3232baa295a2b3b2a395a2b3a2ba52a295a2b3b2a395a2ba52b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a397b396b932
private theorem box5674_10_gram18_checked : box5674_10_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram18_run (by decide +kernel)

def box5674_10_gram16 : Tree 12 := .split 10 0xb2a3ba933210b396a295b9322130a3973296b293 7 9 (-184920933208459) box5674_10_gram17 box5674_10_gram18
private theorem box5674_10_gram16_checked : box5674_10_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram16_run box5674_10_gram16_left_eq box5674_10_gram16_right_eq box5674_10_gram17_checked box5674_10_gram18_checked

def box5674_10_gram14 : Tree 12 := .split 2 0x98747498 3 9 (-157968853261097) box5674_10_gram15 box5674_10_gram16
private theorem box5674_10_gram14_checked : box5674_10_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram14_run box5674_10_gram14_left_eq box5674_10_gram14_right_eq box5674_10_gram15_checked box5674_10_gram16_checked

def box5674_10_gram4 : Tree 12 := .split 0 0x0 1 9 (66115196030450) box5674_10_gram5 box5674_10_gram14
theorem box5674_10_gram4_checked : box5674_10_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram4_run box5674_10_gram4_left_eq box5674_10_gram4_right_eq box5674_10_gram5_checked box5674_10_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
