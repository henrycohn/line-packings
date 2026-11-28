module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_11_gram4_run : box5674_11_gram3_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram3_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram3_left

private def box5674_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram3_left 0 0 1 9 (66840863519282) false).map Grid.toRows)
private def box5674_11_gram4_left : Option (Grid 12) := box5674_11_gram4_leftRows.map Grid.ofRows
private theorem box5674_11_gram4_left_eq : splitChild? row5674Orientation.signs box5674_11_gram3_left 0 0 1 9 (66840863519282) false = box5674_11_gram4_left := by decide +kernel

private def box5674_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram3_left 0 0 1 9 (66840863519282) true).map Grid.toRows)
private def box5674_11_gram4_right : Option (Grid 12) := box5674_11_gram4_rightRows.map Grid.ofRows
private theorem box5674_11_gram4_right_eq : splitChild? row5674Orientation.signs box5674_11_gram3_left 0 0 1 9 (66840863519282) true = box5674_11_gram4_right := by decide +kernel

private def box5674_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram4_left.bind (run row5674Orientation.signs 8 0x987474989874749898747498829798748041723140317498719498744391))).map Grid.toRows)
private def box5674_11_gram5_run0 : Option (Grid 12) := box5674_11_gram5_run0Rows.map Grid.ofRows
private theorem box5674_11_gram5_run0_eq : (box5674_11_gram4_left.bind (run row5674Orientation.signs 8 0x987474989874749898747498829798748041723140317498719498744391)) = box5674_11_gram5_run0 := by decide +kernel

private def box5674_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram5_run0.bind (run row5674Orientation.signs 7 0x9874749898747498987474988297))).map Grid.toRows)
private def box5674_11_gram5_run8 : Option (Grid 12) := box5674_11_gram5_run8Rows.map Grid.ofRows
private theorem box5674_11_gram5_run8_eq : (box5674_11_gram5_run0.bind (run row5674Orientation.signs 7 0x9874749898747498987474988297)) = box5674_11_gram5_run8 := by decide +kernel

private theorem box5674_11_gram5_run : box5674_11_gram4_left.bind (run row5674Orientation.signs 15 0x987474989874749898747498829798748041723140317498719498744391) = box5674_11_gram5_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x987474989874749898747498829798748041723140317498719498744391 box5674_11_gram5_run0_eq (box5674_11_gram5_run8_eq)

private def box5674_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram5_run8 0 0 3 9 (-168729372241423) false).map Grid.toRows)
private def box5674_11_gram5_left : Option (Grid 12) := box5674_11_gram5_leftRows.map Grid.ofRows
private theorem box5674_11_gram5_left_eq : splitChild? row5674Orientation.signs box5674_11_gram5_run8 0 0 3 9 (-168729372241423) false = box5674_11_gram5_left := by decide +kernel

private def box5674_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram5_run8 0 0 3 9 (-168729372241423) true).map Grid.toRows)
private def box5674_11_gram5_right : Option (Grid 12) := box5674_11_gram5_rightRows.map Grid.ofRows
private theorem box5674_11_gram5_right_eq : splitChild? row5674Orientation.signs box5674_11_gram5_run8 0 0 3 9 (-168729372241423) true = box5674_11_gram5_right := by decide +kernel

private def box5674_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram5_left.bind (run row5674Orientation.signs 1 0x7394))).map Grid.toRows)
private def box5674_11_gram6_run0 : Option (Grid 12) := box5674_11_gram6_run0Rows.map Grid.ofRows
private theorem box5674_11_gram6_run0_eq : (box5674_11_gram5_left.bind (run row5674Orientation.signs 1 0x7394)) = box5674_11_gram6_run0 := by decide +kernel

private theorem box5674_11_gram6_run : box5674_11_gram5_left.bind (run row5674Orientation.signs 1 0x7394) = box5674_11_gram6_run0 :=
  box5674_11_gram6_run0_eq

def box5674_11_gram6 : Tree 12 := .close 1 0x7394
private theorem box5674_11_gram6_checked : box5674_11_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram6_run (by decide +kernel)

private def box5674_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram5_right.bind (run row5674Orientation.signs 8 0x9870b49881948092b93280919870b3968092b9328291809181949063))).map Grid.toRows)
private def box5674_11_gram7_run0 : Option (Grid 12) := box5674_11_gram7_run0Rows.map Grid.ofRows
private theorem box5674_11_gram7_run0_eq : (box5674_11_gram5_right.bind (run row5674Orientation.signs 8 0x9870b49881948092b93280919870b3968092b9328291809181949063)) = box5674_11_gram7_run0 := by decide +kernel

private def box5674_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram7_run0.bind (run row5674Orientation.signs 6 0x9870b49881948092b9328091))).map Grid.toRows)
private def box5674_11_gram7_run8 : Option (Grid 12) := box5674_11_gram7_run8Rows.map Grid.ofRows
private theorem box5674_11_gram7_run8_eq : (box5674_11_gram7_run0.bind (run row5674Orientation.signs 6 0x9870b49881948092b9328091)) = box5674_11_gram7_run8 := by decide +kernel

private theorem box5674_11_gram7_run : box5674_11_gram5_right.bind (run row5674Orientation.signs 14 0x9870b49881948092b93280919870b3968092b9328291809181949063) = box5674_11_gram7_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x9870b49881948092b93280919870b3968092b9328291809181949063 box5674_11_gram7_run0_eq (box5674_11_gram7_run8_eq)

private def box5674_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram7_run8 0 0 7 9 (-185380471069631) false).map Grid.toRows)
private def box5674_11_gram7_left : Option (Grid 12) := box5674_11_gram7_leftRows.map Grid.ofRows
private theorem box5674_11_gram7_left_eq : splitChild? row5674Orientation.signs box5674_11_gram7_run8 0 0 7 9 (-185380471069631) false = box5674_11_gram7_left := by decide +kernel

private def box5674_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram7_run8 0 0 7 9 (-185380471069631) true).map Grid.toRows)
private def box5674_11_gram7_right : Option (Grid 12) := box5674_11_gram7_rightRows.map Grid.ofRows
private theorem box5674_11_gram7_right_eq : splitChild? row5674Orientation.signs box5674_11_gram7_run8 0 0 7 9 (-185380471069631) true = box5674_11_gram7_right := by decide +kernel

private def box5674_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram7_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_11_gram8_run0 : Option (Grid 12) := box5674_11_gram8_run0Rows.map Grid.ofRows
private theorem box5674_11_gram8_run0_eq : (box5674_11_gram7_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_11_gram8_run0 := by decide +kernel

private theorem box5674_11_gram8_run : box5674_11_gram7_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_11_gram8_run0 :=
  box5674_11_gram8_run0_eq

def box5674_11_gram8 : Tree 12 := .close 1 0x9074
private theorem box5674_11_gram8_checked : box5674_11_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram8_run (by decide +kernel)

private def box5674_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram7_right.bind (run row5674Orientation.signs 4 0xa193a497a397b184))).map Grid.toRows)
private def box5674_11_gram9_run0 : Option (Grid 12) := box5674_11_gram9_run0Rows.map Grid.ofRows
private theorem box5674_11_gram9_run0_eq : (box5674_11_gram7_right.bind (run row5674Orientation.signs 4 0xa193a497a397b184)) = box5674_11_gram9_run0 := by decide +kernel

private theorem box5674_11_gram9_run : box5674_11_gram7_right.bind (run row5674Orientation.signs 4 0xa193a497a397b184) = box5674_11_gram9_run0 :=
  box5674_11_gram9_run0_eq

private def box5674_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram9_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram9_left : Option (Grid 12) := box5674_11_gram9_leftRows.map Grid.ofRows
private theorem box5674_11_gram9_left_eq : splitChild? row5674Orientation.signs box5674_11_gram9_run0 0 0 1 9 (46168416962190) false = box5674_11_gram9_left := by decide +kernel

private def box5674_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram9_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram9_right : Option (Grid 12) := box5674_11_gram9_rightRows.map Grid.ofRows
private theorem box5674_11_gram9_right_eq : splitChild? row5674Orientation.signs box5674_11_gram9_run0 0 0 1 9 (46168416962190) true = box5674_11_gram9_right := by decide +kernel

private def box5674_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram9_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194819471948092b932b291829180919261))).map Grid.toRows)
private def box5674_11_gram10_run0 : Option (Grid 12) := box5674_11_gram10_run0Rows.map Grid.ofRows
private theorem box5674_11_gram10_run0_eq : (box5674_11_gram9_left.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194819471948092b932b291829180919261)) = box5674_11_gram10_run0 := by decide +kernel

private def box5674_11_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194))).map Grid.toRows)
private def box5674_11_gram10_run8 : Option (Grid 12) := box5674_11_gram10_run8Rows.map Grid.ofRows
private theorem box5674_11_gram10_run8_eq : (box5674_11_gram10_run0.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194)) = box5674_11_gram10_run8 := by decide +kernel

private def box5674_11_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173))).map Grid.toRows)
private def box5674_11_gram10_run16 : Option (Grid 12) := box5674_11_gram10_run16Rows.map Grid.ofRows
private theorem box5674_11_gram10_run16_eq : (box5674_11_gram10_run8.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173)) = box5674_11_gram10_run16 := by decide +kernel

private def box5674_11_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b291))).map Grid.toRows)
private def box5674_11_gram10_run24 : Option (Grid 12) := box5674_11_gram10_run24Rows.map Grid.ofRows
private theorem box5674_11_gram10_run24_eq : (box5674_11_gram10_run16.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b291)) = box5674_11_gram10_run24 := by decide +kernel

private def box5674_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396))).map Grid.toRows)
private def box5674_11_gram10_run32 : Option (Grid 12) := box5674_11_gram10_run32Rows.map Grid.ofRows
private theorem box5674_11_gram10_run32_eq : (box5674_11_gram10_run24.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396)) = box5674_11_gram10_run32 := by decide +kernel

private def box5674_11_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run32.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031))).map Grid.toRows)
private def box5674_11_gram10_run40 : Option (Grid 12) := box5674_11_gram10_run40Rows.map Grid.ofRows
private theorem box5674_11_gram10_run40_eq : (box5674_11_gram10_run32.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031)) = box5674_11_gram10_run40 := by decide +kernel

private def box5674_11_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run40.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092))).map Grid.toRows)
private def box5674_11_gram10_run48 : Option (Grid 12) := box5674_11_gram10_run48Rows.map Grid.ofRows
private theorem box5674_11_gram10_run48_eq : (box5674_11_gram10_run40.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092)) = box5674_11_gram10_run48 := by decide +kernel

private def box5674_11_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run48.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498))).map Grid.toRows)
private def box5674_11_gram10_run56 : Option (Grid 12) := box5674_11_gram10_run56Rows.map Grid.ofRows
private theorem box5674_11_gram10_run56_eq : (box5674_11_gram10_run48.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498)) = box5674_11_gram10_run56 := by decide +kernel

private def box5674_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run56.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961))).map Grid.toRows)
private def box5674_11_gram10_run64 : Option (Grid 12) := box5674_11_gram10_run64Rows.map Grid.ofRows
private theorem box5674_11_gram10_run64_eq : (box5674_11_gram10_run56.bind (run row5674Orientation.signs 8 0x321032a992b621b6a295b184a3b2ba52b961)) = box5674_11_gram10_run64 := by decide +kernel

private def box5674_11_gram10_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram10_run64.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_11_gram10_run72 : Option (Grid 12) := box5674_11_gram10_run72Rows.map Grid.ofRows
private theorem box5674_11_gram10_run72_eq : (box5674_11_gram10_run64.bind (run row5674Orientation.signs 1 0x3210)) = box5674_11_gram10_run72 := by decide +kernel

private theorem box5674_11_gram10_run : box5674_11_gram9_left.bind (run row5674Orientation.signs 73 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194819471948092b932b291829180919261) = box5674_11_gram10_run72 :=
  run_from_eq row5674Orientation.signs 8 65 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194819471948092b932b291829180919261 box5674_11_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 57 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194 box5674_11_gram10_run8_eq (run_from_eq row5674Orientation.signs 8 49 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173 box5674_11_gram10_run16_eq (run_from_eq row5674Orientation.signs 8 41 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b291 box5674_11_gram10_run24_eq (run_from_eq row5674Orientation.signs 8 33 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396 box5674_11_gram10_run32_eq (run_from_eq row5674Orientation.signs 8 25 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031 box5674_11_gram10_run40_eq (run_from_eq row5674Orientation.signs 8 17 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092 box5674_11_gram10_run48_eq (run_from_eq row5674Orientation.signs 8 9 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498 box5674_11_gram10_run56_eq (run_from_eq row5674Orientation.signs 8 1 0x321032a992b621b6a295b184a3b2ba52b961 box5674_11_gram10_run64_eq (box5674_11_gram10_run72_eq)))))))))

def box5674_11_gram10 : Tree 12 := .close 73 0x321032a992b621b6a295b184a3b2ba52b961b261b980b430b13043a995b840b8b498b198b098a497b396a2958194a2b38092b062b932ba91b291b0918091b9614031b980987043a995b87498a49782b6b396b9868194b184b162b062b9328691b29180919870b4987498b9868194b184a173b9328691b291a29180919870b498a194819471948092b932b291829180919261
private theorem box5674_11_gram10_checked : box5674_11_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram10_run (by decide +kernel)

private def box5674_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram9_right.bind (run row5674Orientation.signs 8 0xb062b291b184b498b396b162b932b291403143a97498a497b1849870b49874988092b932b29182918091))).map Grid.toRows)
private def box5674_11_gram11_run0 : Option (Grid 12) := box5674_11_gram11_run0Rows.map Grid.ofRows
private theorem box5674_11_gram11_run0_eq : (box5674_11_gram9_right.bind (run row5674Orientation.signs 8 0xb062b291b184b498b396b162b932b291403143a97498a497b1849870b49874988092b932b29182918091)) = box5674_11_gram11_run0 := by decide +kernel

private def box5674_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram11_run0.bind (run row5674Orientation.signs 8 0xb062b291b184b498b396b162b932b291403143a97498a497b184))).map Grid.toRows)
private def box5674_11_gram11_run8 : Option (Grid 12) := box5674_11_gram11_run8Rows.map Grid.ofRows
private theorem box5674_11_gram11_run8_eq : (box5674_11_gram11_run0.bind (run row5674Orientation.signs 8 0xb062b291b184b498b396b162b932b291403143a97498a497b184)) = box5674_11_gram11_run8 := by decide +kernel

private def box5674_11_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram11_run8.bind (run row5674Orientation.signs 5 0xb062b291b184b498b396))).map Grid.toRows)
private def box5674_11_gram11_run16 : Option (Grid 12) := box5674_11_gram11_run16Rows.map Grid.ofRows
private theorem box5674_11_gram11_run16_eq : (box5674_11_gram11_run8.bind (run row5674Orientation.signs 5 0xb062b291b184b498b396)) = box5674_11_gram11_run16 := by decide +kernel

private theorem box5674_11_gram11_run : box5674_11_gram9_right.bind (run row5674Orientation.signs 21 0xb062b291b184b498b396b162b932b291403143a97498a497b1849870b49874988092b932b29182918091) = box5674_11_gram11_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xb062b291b184b498b396b162b932b291403143a97498a497b1849870b49874988092b932b29182918091 box5674_11_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xb062b291b184b498b396b162b932b291403143a97498a497b184 box5674_11_gram11_run8_eq (box5674_11_gram11_run16_eq))

private def box5674_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram11_run16 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram11_left : Option (Grid 12) := box5674_11_gram11_leftRows.map Grid.ofRows
private theorem box5674_11_gram11_left_eq : splitChild? row5674Orientation.signs box5674_11_gram11_run16 0 0 3 9 (-148983501351281) false = box5674_11_gram11_left := by decide +kernel

private def box5674_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram11_run16 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram11_right : Option (Grid 12) := box5674_11_gram11_rightRows.map Grid.ofRows
private theorem box5674_11_gram11_right_eq : splitChild? row5674Orientation.signs box5674_11_gram11_run16 0 0 3 9 (-148983501351281) true = box5674_11_gram11_right := by decide +kernel

private def box5674_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram11_left.bind (run row5674Orientation.signs 8 0x321021b6b1846173b430b396b074b79376937193b743439140919031))).map Grid.toRows)
private def box5674_11_gram12_run0 : Option (Grid 12) := box5674_11_gram12_run0Rows.map Grid.ofRows
private theorem box5674_11_gram12_run0_eq : (box5674_11_gram11_left.bind (run row5674Orientation.signs 8 0x321021b6b1846173b430b396b074b79376937193b743439140919031)) = box5674_11_gram12_run0 := by decide +kernel

private def box5674_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram12_run0.bind (run row5674Orientation.signs 6 0x321021b6b1846173b430b396))).map Grid.toRows)
private def box5674_11_gram12_run8 : Option (Grid 12) := box5674_11_gram12_run8Rows.map Grid.ofRows
private theorem box5674_11_gram12_run8_eq : (box5674_11_gram12_run0.bind (run row5674Orientation.signs 6 0x321021b6b1846173b430b396)) = box5674_11_gram12_run8 := by decide +kernel

private theorem box5674_11_gram12_run : box5674_11_gram11_left.bind (run row5674Orientation.signs 14 0x321021b6b1846173b430b396b074b79376937193b743439140919031) = box5674_11_gram12_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x321021b6b1846173b430b396b074b79376937193b743439140919031 box5674_11_gram12_run0_eq (box5674_11_gram12_run8_eq)

def box5674_11_gram12 : Tree 12 := .close 14 0x321021b6b1846173b430b396b074b79376937193b743439140919031
private theorem box5674_11_gram12_checked : box5674_11_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram12_run (by decide +kernel)

private def box5674_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430213043a9a397b3963296b074b793b932))).map Grid.toRows)
private def box5674_11_gram13_run0 : Option (Grid 12) := box5674_11_gram13_run0Rows.map Grid.ofRows
private theorem box5674_11_gram13_run0_eq : (box5674_11_gram11_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430213043a9a397b3963296b074b793b932)) = box5674_11_gram13_run0 := by decide +kernel

private def box5674_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430))).map Grid.toRows)
private def box5674_11_gram13_run8 : Option (Grid 12) := box5674_11_gram13_run8Rows.map Grid.ofRows
private theorem box5674_11_gram13_run8_eq : (box5674_11_gram13_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430)) = box5674_11_gram13_run8 := by decide +kernel

private def box5674_11_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram13_run8.bind (run row5674Orientation.signs 6 0x62b1b261b1302130321021b6))).map Grid.toRows)
private def box5674_11_gram13_run16 : Option (Grid 12) := box5674_11_gram13_run16Rows.map Grid.ofRows
private theorem box5674_11_gram13_run16_eq : (box5674_11_gram13_run8.bind (run row5674Orientation.signs 6 0x62b1b261b1302130321021b6)) = box5674_11_gram13_run16 := by decide +kernel

private theorem box5674_11_gram13_run : box5674_11_gram11_right.bind (run row5674Orientation.signs 22 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430213043a9a397b3963296b074b793b932) = box5674_11_gram13_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430213043a9a397b3963296b074b793b932 box5674_11_gram13_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430 box5674_11_gram13_run8_eq (box5674_11_gram13_run16_eq))

def box5674_11_gram13 : Tree 12 := .close 22 0x62b1b261b1302130321021b6b396b184b9a3b062b932b291b031b430213043a9a397b3963296b074b793b932
private theorem box5674_11_gram13_checked : box5674_11_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram13_run (by decide +kernel)

def box5674_11_gram11 : Tree 12 := .split 21 0xb062b291b184b498b396b162b932b291403143a97498a497b1849870b49874988092b932b29182918091 3 9 (-148983501351281) box5674_11_gram12 box5674_11_gram13
private theorem box5674_11_gram11_checked : box5674_11_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram11_run box5674_11_gram11_left_eq box5674_11_gram11_right_eq box5674_11_gram12_checked box5674_11_gram13_checked

def box5674_11_gram9 : Tree 12 := .split 4 0xa193a497a397b184 1 9 (46168416962190) box5674_11_gram10 box5674_11_gram11
private theorem box5674_11_gram9_checked : box5674_11_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram9_run box5674_11_gram9_left_eq box5674_11_gram9_right_eq box5674_11_gram10_checked box5674_11_gram11_checked

def box5674_11_gram7 : Tree 12 := .split 14 0x9870b49881948092b93280919870b3968092b9328291809181949063 7 9 (-185380471069631) box5674_11_gram8 box5674_11_gram9
private theorem box5674_11_gram7_checked : box5674_11_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram7_run box5674_11_gram7_left_eq box5674_11_gram7_right_eq box5674_11_gram8_checked box5674_11_gram9_checked

def box5674_11_gram5 : Tree 12 := .split 15 0x987474989874749898747498829798748041723140317498719498744391 3 9 (-168729372241423) box5674_11_gram6 box5674_11_gram7
private theorem box5674_11_gram5_checked : box5674_11_gram5.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram5_run box5674_11_gram5_left_eq box5674_11_gram5_right_eq box5674_11_gram6_checked box5674_11_gram7_checked

private def box5674_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram4_right.bind (run row5674Orientation.signs 8 0x81949874749898747498987474989874403174989874))).map Grid.toRows)
private def box5674_11_gram14_run0 : Option (Grid 12) := box5674_11_gram14_run0Rows.map Grid.ofRows
private theorem box5674_11_gram14_run0_eq : (box5674_11_gram4_right.bind (run row5674Orientation.signs 8 0x81949874749898747498987474989874403174989874)) = box5674_11_gram14_run0 := by decide +kernel

private def box5674_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram14_run0.bind (run row5674Orientation.signs 3 0x819498747498))).map Grid.toRows)
private def box5674_11_gram14_run8 : Option (Grid 12) := box5674_11_gram14_run8Rows.map Grid.ofRows
private theorem box5674_11_gram14_run8_eq : (box5674_11_gram14_run0.bind (run row5674Orientation.signs 3 0x819498747498)) = box5674_11_gram14_run8 := by decide +kernel

private theorem box5674_11_gram14_run : box5674_11_gram4_right.bind (run row5674Orientation.signs 11 0x81949874749898747498987474989874403174989874) = box5674_11_gram14_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x81949874749898747498987474989874403174989874 box5674_11_gram14_run0_eq (box5674_11_gram14_run8_eq)

private def box5674_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram14_run8 0 0 3 9 (-158046032461182) false).map Grid.toRows)
private def box5674_11_gram14_left : Option (Grid 12) := box5674_11_gram14_leftRows.map Grid.ofRows
private theorem box5674_11_gram14_left_eq : splitChild? row5674Orientation.signs box5674_11_gram14_run8 0 0 3 9 (-158046032461182) false = box5674_11_gram14_left := by decide +kernel

private def box5674_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram14_run8 0 0 3 9 (-158046032461182) true).map Grid.toRows)
private def box5674_11_gram14_right : Option (Grid 12) := box5674_11_gram14_rightRows.map Grid.ofRows
private theorem box5674_11_gram14_right_eq : splitChild? row5674Orientation.signs box5674_11_gram14_run8 0 0 3 9 (-158046032461182) true = box5674_11_gram14_right := by decide +kernel

private def box5674_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram15_run0 : Option (Grid 12) := box5674_11_gram15_run0Rows.map Grid.ofRows
private theorem box5674_11_gram15_run0_eq : (box5674_11_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram15_run0 := by decide +kernel

private theorem box5674_11_gram15_run : box5674_11_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram15_run0 :=
  box5674_11_gram15_run0_eq

def box5674_11_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram15_checked : box5674_11_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram15_run (by decide +kernel)

private def box5674_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram14_right.bind (run row5674Orientation.signs 8 0xb1843210b498b396a295b9322130321095b8b93221303296b2937193))).map Grid.toRows)
private def box5674_11_gram16_run0 : Option (Grid 12) := box5674_11_gram16_run0Rows.map Grid.ofRows
private theorem box5674_11_gram16_run0_eq : (box5674_11_gram14_right.bind (run row5674Orientation.signs 8 0xb1843210b498b396a295b9322130321095b8b93221303296b2937193)) = box5674_11_gram16_run0 := by decide +kernel

private def box5674_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram16_run0.bind (run row5674Orientation.signs 6 0xb1843210b498b396a295b932))).map Grid.toRows)
private def box5674_11_gram16_run8 : Option (Grid 12) := box5674_11_gram16_run8Rows.map Grid.ofRows
private theorem box5674_11_gram16_run8_eq : (box5674_11_gram16_run0.bind (run row5674Orientation.signs 6 0xb1843210b498b396a295b932)) = box5674_11_gram16_run8 := by decide +kernel

private theorem box5674_11_gram16_run : box5674_11_gram14_right.bind (run row5674Orientation.signs 14 0xb1843210b498b396a295b9322130321095b8b93221303296b2937193) = box5674_11_gram16_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xb1843210b498b396a295b9322130321095b8b93221303296b2937193 box5674_11_gram16_run0_eq (box5674_11_gram16_run8_eq)

private def box5674_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram16_run8 0 0 7 9 (-185380471069631) false).map Grid.toRows)
private def box5674_11_gram16_left : Option (Grid 12) := box5674_11_gram16_leftRows.map Grid.ofRows
private theorem box5674_11_gram16_left_eq : splitChild? row5674Orientation.signs box5674_11_gram16_run8 0 0 7 9 (-185380471069631) false = box5674_11_gram16_left := by decide +kernel

private def box5674_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram16_run8 0 0 7 9 (-185380471069631) true).map Grid.toRows)
private def box5674_11_gram16_right : Option (Grid 12) := box5674_11_gram16_rightRows.map Grid.ofRows
private theorem box5674_11_gram16_right_eq : splitChild? row5674Orientation.signs box5674_11_gram16_run8 0 0 7 9 (-185380471069631) true = box5674_11_gram16_right := by decide +kernel

private def box5674_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram16_left.bind (run row5674Orientation.signs 1 0x9074))).map Grid.toRows)
private def box5674_11_gram17_run0 : Option (Grid 12) := box5674_11_gram17_run0Rows.map Grid.ofRows
private theorem box5674_11_gram17_run0_eq : (box5674_11_gram16_left.bind (run row5674Orientation.signs 1 0x9074)) = box5674_11_gram17_run0 := by decide +kernel

private theorem box5674_11_gram17_run : box5674_11_gram16_left.bind (run row5674Orientation.signs 1 0x9074) = box5674_11_gram17_run0 :=
  box5674_11_gram17_run0_eq

def box5674_11_gram17 : Tree 12 := .close 1 0x9074
private theorem box5674_11_gram17_checked : box5674_11_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram17_run (by decide +kernel)

private def box5674_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram16_right.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3b2a3ba93a293716343a9a497a3977693))).map Grid.toRows)
private def box5674_11_gram18_run0 : Option (Grid 12) := box5674_11_gram18_run0Rows.map Grid.ofRows
private theorem box5674_11_gram18_run0_eq : (box5674_11_gram16_right.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3b2a3ba93a293716343a9a497a3977693)) = box5674_11_gram18_run0 := by decide +kernel

private def box5674_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run0.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3))).map Grid.toRows)
private def box5674_11_gram18_run8 : Option (Grid 12) := box5674_11_gram18_run8Rows.map Grid.ofRows
private theorem box5674_11_gram18_run8_eq : (box5674_11_gram18_run0.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3)) = box5674_11_gram18_run8 := by decide +kernel

private def box5674_11_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run8.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3))).map Grid.toRows)
private def box5674_11_gram18_run16 : Option (Grid 12) := box5674_11_gram18_run16Rows.map Grid.ofRows
private theorem box5674_11_gram18_run16_eq : (box5674_11_gram18_run8.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3)) = box5674_11_gram18_run16 := by decide +kernel

private def box5674_11_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run16.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52))).map Grid.toRows)
private def box5674_11_gram18_run24 : Option (Grid 12) := box5674_11_gram18_run24Rows.map Grid.ofRows
private theorem box5674_11_gram18_run24_eq : (box5674_11_gram18_run16.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52)) = box5674_11_gram18_run24 := by decide +kernel

private def box5674_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run24.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430))).map Grid.toRows)
private def box5674_11_gram18_run32 : Option (Grid 12) := box5674_11_gram18_run32Rows.map Grid.ofRows
private theorem box5674_11_gram18_run32_eq : (box5674_11_gram18_run24.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430)) = box5674_11_gram18_run32 := by decide +kernel

private def box5674_11_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run32.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295))).map Grid.toRows)
private def box5674_11_gram18_run40 : Option (Grid 12) := box5674_11_gram18_run40Rows.map Grid.ofRows
private theorem box5674_11_gram18_run40_eq : (box5674_11_gram18_run32.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295)) = box5674_11_gram18_run40 := by decide +kernel

private def box5674_11_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram18_run40.bind (run row5674Orientation.signs 5 0x321032ba21b6b2a5b184))).map Grid.toRows)
private def box5674_11_gram18_run48 : Option (Grid 12) := box5674_11_gram18_run48Rows.map Grid.ofRows
private theorem box5674_11_gram18_run48_eq : (box5674_11_gram18_run40.bind (run row5674Orientation.signs 5 0x321032ba21b6b2a5b184)) = box5674_11_gram18_run48 := by decide +kernel

private theorem box5674_11_gram18_run : box5674_11_gram16_right.bind (run row5674Orientation.signs 53 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3b2a3ba93a293716343a9a497a3977693) = box5674_11_gram18_run48 :=
  run_from_eq row5674Orientation.signs 8 45 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3b2a3ba93a293716343a9a497a3977693 box5674_11_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 37 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3 box5674_11_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 29 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3 box5674_11_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 21 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52 box5674_11_gram18_run24_eq (run_from_eq row5674Orientation.signs 8 13 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430 box5674_11_gram18_run32_eq (run_from_eq row5674Orientation.signs 8 5 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295 box5674_11_gram18_run40_eq (box5674_11_gram18_run48_eq))))))

def box5674_11_gram18 : Tree 12 := .close 53 0x321032ba21b6b2a5b184a2b3a3b2b3a2ba52b261b430b130a295b184a2b340b3b2a395a2ba52b031b430b396a295b184a2b3b2a395a2b062ba52b932b071b430b396a295b074a2b3b2a3ba93b79395a2b162b062b9324071a2b3b2a3ba93a293716343a9a497a3977693
private theorem box5674_11_gram18_checked : box5674_11_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram18_run (by decide +kernel)

def box5674_11_gram16 : Tree 12 := .split 14 0xb1843210b498b396a295b9322130321095b8b93221303296b2937193 7 9 (-185380471069631) box5674_11_gram17 box5674_11_gram18
private theorem box5674_11_gram16_checked : box5674_11_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram16_run box5674_11_gram16_left_eq box5674_11_gram16_right_eq box5674_11_gram17_checked box5674_11_gram18_checked

def box5674_11_gram14 : Tree 12 := .split 11 0x81949874749898747498987474989874403174989874 3 9 (-158046032461182) box5674_11_gram15 box5674_11_gram16
private theorem box5674_11_gram14_checked : box5674_11_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram14_run box5674_11_gram14_left_eq box5674_11_gram14_right_eq box5674_11_gram15_checked box5674_11_gram16_checked

def box5674_11_gram4 : Tree 12 := .split 0 0x0 1 9 (66840863519282) box5674_11_gram5 box5674_11_gram14
theorem box5674_11_gram4_checked : box5674_11_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram4_run box5674_11_gram4_left_eq box5674_11_gram4_right_eq box5674_11_gram5_checked box5674_11_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
