module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box11.Bounds

/-! # Gram checks for row 28422 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28422_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram6_left.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_11_gram7_run0 : Option (Grid 12) := box28422_11_gram7_run0Rows.map Grid.ofRows
private theorem box28422_11_gram7_run0_eq : (box28422_11_gram6_left.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_11_gram7_run0 := by decide +kernel

private theorem box28422_11_gram7_run : box28422_11_gram6_left.bind (run row28422Orientation.signs 1 0x97a4) = box28422_11_gram7_run0 :=
  box28422_11_gram7_run0_eq

private def box28422_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram7_run0 0 0 0 7 (162539828117554) false).map Grid.toRows)
private def box28422_11_gram7_left : Option (Grid 12) := box28422_11_gram7_leftRows.map Grid.ofRows
private theorem box28422_11_gram7_left_eq : splitChild? row28422Orientation.signs box28422_11_gram7_run0 0 0 0 7 (162539828117554) false = box28422_11_gram7_left := by decide +kernel

private def box28422_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram7_run0 0 0 0 7 (162539828117554) true).map Grid.toRows)
private def box28422_11_gram7_right : Option (Grid 12) := box28422_11_gram7_rightRows.map Grid.ofRows
private theorem box28422_11_gram7_right_eq : splitChild? row28422Orientation.signs box28422_11_gram7_run0 0 0 0 7 (162539828117554) true = box28422_11_gram7_right := by decide +kernel

private def box28422_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram7_left.bind (run row28422Orientation.signs 2 0x97817190))).map Grid.toRows)
private def box28422_11_gram8_run0 : Option (Grid 12) := box28422_11_gram8_run0Rows.map Grid.ofRows
private theorem box28422_11_gram8_run0_eq : (box28422_11_gram7_left.bind (run row28422Orientation.signs 2 0x97817190)) = box28422_11_gram8_run0 := by decide +kernel

private theorem box28422_11_gram8_run : box28422_11_gram7_left.bind (run row28422Orientation.signs 2 0x97817190) = box28422_11_gram8_run0 :=
  box28422_11_gram8_run0_eq

private def box28422_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram8_run0 0 0 4 7 (-162539828117555) false).map Grid.toRows)
private def box28422_11_gram8_left : Option (Grid 12) := box28422_11_gram8_leftRows.map Grid.ofRows
private theorem box28422_11_gram8_left_eq : splitChild? row28422Orientation.signs box28422_11_gram8_run0 0 0 4 7 (-162539828117555) false = box28422_11_gram8_left := by decide +kernel

private def box28422_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram8_run0 0 0 4 7 (-162539828117555) true).map Grid.toRows)
private def box28422_11_gram8_right : Option (Grid 12) := box28422_11_gram8_rightRows.map Grid.ofRows
private theorem box28422_11_gram8_right_eq : splitChild? row28422Orientation.signs box28422_11_gram8_run0 0 0 4 7 (-162539828117555) true = box28422_11_gram8_right := by decide +kernel

private def box28422_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4))).map Grid.toRows)
private def box28422_11_gram9_run0 : Option (Grid 12) := box28422_11_gram9_run0Rows.map Grid.ofRows
private theorem box28422_11_gram9_run0_eq : (box28422_11_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4)) = box28422_11_gram9_run0 := by decide +kernel

private theorem box28422_11_gram9_run : box28422_11_gram8_left.bind (run row28422Orientation.signs 2 0x948797a4) = box28422_11_gram9_run0 :=
  box28422_11_gram9_run0_eq

def box28422_11_gram9 : Tree 12 := .close 2 0x948797a4
private theorem box28422_11_gram9_checked : box28422_11_gram9.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram9_run (by decide +kernel)

private def box28422_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram8_right.bind (run row28422Orientation.signs 32 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091b781b4819871b451b05197a0a19071903270a9409740a340734070a9a097a287b1a575a471a450a354a1a0918271a841a1907190a940a09797a471a4a9749740))).map Grid.toRows)
private def box28422_11_gram10_run0 : Option (Grid 12) := box28422_11_gram10_run0Rows.map Grid.ofRows
private theorem box28422_11_gram10_run0_eq : (box28422_11_gram8_right.bind (run row28422Orientation.signs 32 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091b781b4819871b451b05197a0a19071903270a9409740a340734070a9a097a287b1a575a471a450a354a1a0918271a841a1907190a940a09797a471a4a9749740)) = box28422_11_gram10_run0 := by decide +kernel

private def box28422_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram10_run0.bind (run row28422Orientation.signs 32 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091))).map Grid.toRows)
private def box28422_11_gram10_run32 : Option (Grid 12) := box28422_11_gram10_run32Rows.map Grid.ofRows
private theorem box28422_11_gram10_run32_eq : (box28422_11_gram10_run0.bind (run row28422Orientation.signs 32 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091)) = box28422_11_gram10_run32 := by decide +kernel

private def box28422_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram10_run32.bind (run row28422Orientation.signs 23 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a38493))).map Grid.toRows)
private def box28422_11_gram10_run64 : Option (Grid 12) := box28422_11_gram10_run64Rows.map Grid.ofRows
private theorem box28422_11_gram10_run64_eq : (box28422_11_gram10_run32.bind (run row28422Orientation.signs 23 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a38493)) = box28422_11_gram10_run64 := by decide +kernel

private theorem box28422_11_gram10_run : box28422_11_gram8_right.bind (run row28422Orientation.signs 87 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091b781b4819871b451b05197a0a19071903270a9409740a340734070a9a097a287b1a575a471a450a354a1a0918271a841a1907190a940a09797a471a4a9749740) = box28422_11_gram10_run64 :=
  run_from_eq row28422Orientation.signs 32 55 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091b781b4819871b451b05197a0a19071903270a9409740a340734070a9a097a287b1a575a471a450a354a1a0918271a841a1907190a940a09797a471a4a9749740 box28422_11_gram10_run0_eq (run_from_eq row28422Orientation.signs 32 23 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091 box28422_11_gram10_run32_eq (box28422_11_gram10_run64_eq))

def box28422_11_gram10 : Tree 12 := .close 87 0xa29792a6a296a6b5a2737391ba5197a092a032a0ba90a1907190a94071a9a6976597a097b1a5b08495a375a384938093a273769273918091b4819571b451b05197a0ba90719092703270a9409740a34071a970a998a7a097b1a5ba75b08475a392a350a3a893849354a173918091b781b4819871b451b05197a0a19071903270a9409740a340734070a9a097a287b1a575a471a450a354a1a0918271a841a1907190a940a09797a471a4a9749740
private theorem box28422_11_gram10_checked : box28422_11_gram10.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram10_run (by decide +kernel)

def box28422_11_gram8 : Tree 12 := .split 2 0x97817190 4 7 (-162539828117555) box28422_11_gram9 box28422_11_gram10
private theorem box28422_11_gram8_checked : box28422_11_gram8.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram8_run box28422_11_gram8_left_eq box28422_11_gram8_right_eq box28422_11_gram9_checked box28422_11_gram10_checked

private def box28422_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram7_right.bind (run row28422Orientation.signs 1 0x7320))).map Grid.toRows)
private def box28422_11_gram11_run0 : Option (Grid 12) := box28422_11_gram11_run0Rows.map Grid.ofRows
private theorem box28422_11_gram11_run0_eq : (box28422_11_gram7_right.bind (run row28422Orientation.signs 1 0x7320)) = box28422_11_gram11_run0 := by decide +kernel

private theorem box28422_11_gram11_run : box28422_11_gram7_right.bind (run row28422Orientation.signs 1 0x7320) = box28422_11_gram11_run0 :=
  box28422_11_gram11_run0_eq

private def box28422_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram11_run0 0 0 4 7 (-156622296843162) false).map Grid.toRows)
private def box28422_11_gram11_left : Option (Grid 12) := box28422_11_gram11_leftRows.map Grid.ofRows
private theorem box28422_11_gram11_left_eq : splitChild? row28422Orientation.signs box28422_11_gram11_run0 0 0 4 7 (-156622296843162) false = box28422_11_gram11_left := by decide +kernel

private def box28422_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram11_run0 0 0 4 7 (-156622296843162) true).map Grid.toRows)
private def box28422_11_gram11_right : Option (Grid 12) := box28422_11_gram11_rightRows.map Grid.ofRows
private theorem box28422_11_gram11_right_eq : splitChild? row28422Orientation.signs box28422_11_gram11_run0 0 0 4 7 (-156622296843162) true = box28422_11_gram11_right := by decide +kernel

private def box28422_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram11_left.bind (run row28422Orientation.signs 1 0x8074))).map Grid.toRows)
private def box28422_11_gram12_run0 : Option (Grid 12) := box28422_11_gram12_run0Rows.map Grid.ofRows
private theorem box28422_11_gram12_run0_eq : (box28422_11_gram11_left.bind (run row28422Orientation.signs 1 0x8074)) = box28422_11_gram12_run0 := by decide +kernel

private theorem box28422_11_gram12_run : box28422_11_gram11_left.bind (run row28422Orientation.signs 1 0x8074) = box28422_11_gram12_run0 :=
  box28422_11_gram12_run0_eq

def box28422_11_gram12 : Tree 12 := .close 1 0x8074
private theorem box28422_11_gram12_checked : box28422_11_gram12.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram12_run (by decide +kernel)

private def box28422_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram11_right.bind (run row28422Orientation.signs 1 0x97a4))).map Grid.toRows)
private def box28422_11_gram13_run0 : Option (Grid 12) := box28422_11_gram13_run0Rows.map Grid.ofRows
private theorem box28422_11_gram13_run0_eq : (box28422_11_gram11_right.bind (run row28422Orientation.signs 1 0x97a4)) = box28422_11_gram13_run0 := by decide +kernel

private theorem box28422_11_gram13_run : box28422_11_gram11_right.bind (run row28422Orientation.signs 1 0x97a4) = box28422_11_gram13_run0 :=
  box28422_11_gram13_run0_eq

private def box28422_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram13_run0 0 0 0 7 (185380471069630) false).map Grid.toRows)
private def box28422_11_gram13_left : Option (Grid 12) := box28422_11_gram13_leftRows.map Grid.ofRows
private theorem box28422_11_gram13_left_eq : splitChild? row28422Orientation.signs box28422_11_gram13_run0 0 0 0 7 (185380471069630) false = box28422_11_gram13_left := by decide +kernel

private def box28422_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram13_run0 0 0 0 7 (185380471069630) true).map Grid.toRows)
private def box28422_11_gram13_right : Option (Grid 12) := box28422_11_gram13_rightRows.map Grid.ofRows
private theorem box28422_11_gram13_right_eq : splitChild? row28422Orientation.signs box28422_11_gram13_run0 0 0 0 7 (185380471069630) true = box28422_11_gram13_right := by decide +kernel

private def box28422_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram13_left.bind (run row28422Orientation.signs 18 0x75a4549195a3a940a097a940a097a940a09797817190a940a097a087a893a97497817130))).map Grid.toRows)
private def box28422_11_gram14_run0 : Option (Grid 12) := box28422_11_gram14_run0Rows.map Grid.ofRows
private theorem box28422_11_gram14_run0_eq : (box28422_11_gram13_left.bind (run row28422Orientation.signs 18 0x75a4549195a3a940a097a940a097a940a09797817190a940a097a087a893a97497817130)) = box28422_11_gram14_run0 := by decide +kernel

private theorem box28422_11_gram14_run : box28422_11_gram13_left.bind (run row28422Orientation.signs 18 0x75a4549195a3a940a097a940a097a940a09797817190a940a097a087a893a97497817130) = box28422_11_gram14_run0 :=
  box28422_11_gram14_run0_eq

private def box28422_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram14_run0 0 0 4 7 (-136740419528283) false).map Grid.toRows)
private def box28422_11_gram14_left : Option (Grid 12) := box28422_11_gram14_leftRows.map Grid.ofRows
private theorem box28422_11_gram14_left_eq : splitChild? row28422Orientation.signs box28422_11_gram14_run0 0 0 4 7 (-136740419528283) false = box28422_11_gram14_left := by decide +kernel

private def box28422_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram14_run0 0 0 4 7 (-136740419528283) true).map Grid.toRows)
private def box28422_11_gram14_right : Option (Grid 12) := box28422_11_gram14_rightRows.map Grid.ofRows
private theorem box28422_11_gram14_right_eq : splitChild? row28422Orientation.signs box28422_11_gram14_run0 0 0 4 7 (-136740419528283) true = box28422_11_gram14_right := by decide +kernel

private def box28422_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram14_left.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097a8935491a09197819571b051a190a940a09771848493b0835091978198719571a940a09797a471a47184807475a38493978198715290a1907190974073407140))).map Grid.toRows)
private def box28422_11_gram15_run0 : Option (Grid 12) := box28422_11_gram15_run0Rows.map Grid.ofRows
private theorem box28422_11_gram15_run0_eq : (box28422_11_gram14_left.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097a8935491a09197819571b051a190a940a09771848493b0835091978198719571a940a09797a471a47184807475a38493978198715290a1907190974073407140)) = box28422_11_gram15_run0 := by decide +kernel

private def box28422_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram15_run0.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097))).map Grid.toRows)
private def box28422_11_gram15_run32 : Option (Grid 12) := box28422_11_gram15_run32Rows.map Grid.ofRows
private theorem box28422_11_gram15_run32_eq : (box28422_11_gram15_run0.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097)) = box28422_11_gram15_run32 := by decide +kernel

private def box28422_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram15_run32.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184))).map Grid.toRows)
private def box28422_11_gram15_run64 : Option (Grid 12) := box28422_11_gram15_run64Rows.map Grid.ofRows
private theorem box28422_11_gram15_run64_eq : (box28422_11_gram15_run32.bind (run row28422Orientation.signs 32 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184)) = box28422_11_gram15_run64 := by decide +kernel

private def box28422_11_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram15_run64.bind (run row28422Orientation.signs 14 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451))).map Grid.toRows)
private def box28422_11_gram15_run96 : Option (Grid 12) := box28422_11_gram15_run96Rows.map Grid.ofRows
private theorem box28422_11_gram15_run96_eq : (box28422_11_gram15_run64.bind (run row28422Orientation.signs 14 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451)) = box28422_11_gram15_run96 := by decide +kernel

private theorem box28422_11_gram15_run : box28422_11_gram14_left.bind (run row28422Orientation.signs 110 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097a8935491a09197819571b051a190a940a09771848493b0835091978198719571a940a09797a471a47184807475a38493978198715290a1907190974073407140) = box28422_11_gram15_run96 :=
  run_from_eq row28422Orientation.signs 32 78 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097a8935491a09197819571b051a190a940a09771848493b0835091978198719571a940a09797a471a47184807475a38493978198715290a1907190974073407140 box28422_11_gram15_run0_eq (run_from_eq row28422Orientation.signs 32 46 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097 box28422_11_gram15_run32_eq (run_from_eq row28422Orientation.signs 32 14 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184 box28422_11_gram15_run64_eq (box28422_11_gram15_run96_eq)))

private def box28422_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram15_run96 0 0 0 7 (173960149593592) false).map Grid.toRows)
private def box28422_11_gram15_left : Option (Grid 12) := box28422_11_gram15_leftRows.map Grid.ofRows
private theorem box28422_11_gram15_left_eq : splitChild? row28422Orientation.signs box28422_11_gram15_run96 0 0 0 7 (173960149593592) false = box28422_11_gram15_left := by decide +kernel

private def box28422_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram15_run96 0 0 0 7 (173960149593592) true).map Grid.toRows)
private def box28422_11_gram15_right : Option (Grid 12) := box28422_11_gram15_rightRows.map Grid.ofRows
private theorem box28422_11_gram15_right_eq : splitChild? row28422Orientation.signs box28422_11_gram15_run96 0 0 0 7 (173960149593592) true = box28422_11_gram15_right := by decide +kernel

private def box28422_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram15_left.bind (run row28422Orientation.signs 32 0xb251b296529652a3a273b98195715371b9a092a0a34098a76597a097b1a575a3a893a2737692a091b05192a0ba90a940a3402130a097a2735091b97195717190327097407340))).map Grid.toRows)
private def box28422_11_gram16_run0 : Option (Grid 12) := box28422_11_gram16_run0Rows.map Grid.ofRows
private theorem box28422_11_gram16_run0_eq : (box28422_11_gram15_left.bind (run row28422Orientation.signs 32 0xb251b296529652a3a273b98195715371b9a092a0a34098a76597a097b1a575a3a893a2737692a091b05192a0ba90a940a3402130a097a2735091b97195717190327097407340)) = box28422_11_gram16_run0 := by decide +kernel

private def box28422_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram16_run0.bind (run row28422Orientation.signs 3 0xb251b2965296))).map Grid.toRows)
private def box28422_11_gram16_run32 : Option (Grid 12) := box28422_11_gram16_run32Rows.map Grid.ofRows
private theorem box28422_11_gram16_run32_eq : (box28422_11_gram16_run0.bind (run row28422Orientation.signs 3 0xb251b2965296)) = box28422_11_gram16_run32 := by decide +kernel

private theorem box28422_11_gram16_run : box28422_11_gram15_left.bind (run row28422Orientation.signs 35 0xb251b296529652a3a273b98195715371b9a092a0a34098a76597a097b1a575a3a893a2737692a091b05192a0ba90a940a3402130a097a2735091b97195717190327097407340) = box28422_11_gram16_run32 :=
  run_from_eq row28422Orientation.signs 32 3 0xb251b296529652a3a273b98195715371b9a092a0a34098a76597a097b1a575a3a893a2737692a091b05192a0ba90a940a3402130a097a2735091b97195717190327097407340 box28422_11_gram16_run0_eq (box28422_11_gram16_run32_eq)

def box28422_11_gram16 : Tree 12 := .close 35 0xb251b296529652a3a273b98195715371b9a092a0a34098a76597a097b1a575a3a893a2737692a091b05192a0ba90a940a3402130a097a2735091b97195717190327097407340
private theorem box28422_11_gram16_checked : box28422_11_gram16.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram16_run (by decide +kernel)

private def box28422_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram15_right.bind (run row28422Orientation.signs 32 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a09195715371b9a092a0ba90a19071908270a9407130213098a7a097b084807475a3a893849397839873a2738273a091b4715371b451a19071903270a940974073407320))).map Grid.toRows)
private def box28422_11_gram17_run0 : Option (Grid 12) := box28422_11_gram17_run0Rows.map Grid.ofRows
private theorem box28422_11_gram17_run0_eq : (box28422_11_gram15_right.bind (run row28422Orientation.signs 32 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a09195715371b9a092a0ba90a19071908270a9407130213098a7a097b084807475a3a893849397839873a2738273a091b4715371b451a19071903270a940974073407320)) = box28422_11_gram17_run0 := by decide +kernel

private def box28422_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram17_run0.bind (run row28422Orientation.signs 32 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a0919571))).map Grid.toRows)
private def box28422_11_gram17_run32 : Option (Grid 12) := box28422_11_gram17_run32Rows.map Grid.ofRows
private theorem box28422_11_gram17_run32_eq : (box28422_11_gram17_run0.bind (run row28422Orientation.signs 32 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a0919571)) = box28422_11_gram17_run32 := by decide +kernel

private def box28422_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram17_run32.bind (run row28422Orientation.signs 22 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b175))).map Grid.toRows)
private def box28422_11_gram17_run64 : Option (Grid 12) := box28422_11_gram17_run64Rows.map Grid.ofRows
private theorem box28422_11_gram17_run64_eq : (box28422_11_gram17_run32.bind (run row28422Orientation.signs 22 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b175)) = box28422_11_gram17_run64 := by decide +kernel

private theorem box28422_11_gram17_run : box28422_11_gram15_right.bind (run row28422Orientation.signs 86 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a09195715371b9a092a0ba90a19071908270a9407130213098a7a097b084807475a3a893849397839873a2738273a091b4715371b451a19071903270a940974073407320) = box28422_11_gram17_run64 :=
  run_from_eq row28422Orientation.signs 32 54 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a09195715371b9a092a0ba90a19071908270a9407130213098a7a097b084807475a3a893849397839873a2738273a091b4715371b451a19071903270a940974073407320 box28422_11_gram17_run0_eq (run_from_eq row28422Orientation.signs 32 22 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a0919571 box28422_11_gram17_run32_eq (box28422_11_gram17_run64_eq))

def box28422_11_gram17 : Tree 12 := .close 86 0x30b880b4b08480b38493b382b372b072b73298b182b1b981b781b481b321b490719021b8b39898a7b296b1757184b08475a3a893b49384938193b091b981b7819781b4815371b451b92192a0a940b39898a7a087b296b3a5b1a575a3a89384938193928321735491a09195715371b9a092a0ba90a19071908270a9407130213098a7a097b084807475a3a893849397839873a2738273a091b4715371b451a19071903270a940974073407320
private theorem box28422_11_gram17_checked : box28422_11_gram17.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram17_run (by decide +kernel)

def box28422_11_gram15 : Tree 12 := .split 110 0xa097b1a5549197819571ba90a940a0977184b08484939781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451b051a94098a7a097b1a57184a89384935491a091509197819571ba90a190a94098a7a0977184b084a8938493a0919781b471b451a190a94098a7a097b1a57184a8938493ba90a94098a7a097a8935491a09197819571b051a190a940a09771848493b0835091978198719571a940a09797a471a47184807475a38493978198715290a1907190974073407140 0 7 (173960149593592) box28422_11_gram16 box28422_11_gram17
private theorem box28422_11_gram15_checked : box28422_11_gram15.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram15_run box28422_11_gram15_left_eq box28422_11_gram15_right_eq box28422_11_gram16_checked box28422_11_gram17_checked

private def box28422_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram14_right.bind (run row28422Orientation.signs 32 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5ba90b084b471b451b051b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b471a190a940b1a571a4a174a074a190719092709740))).map Grid.toRows)
private def box28422_11_gram18_run0 : Option (Grid 12) := box28422_11_gram18_run0Rows.map Grid.ofRows
private theorem box28422_11_gram18_run0_eq : (box28422_11_gram14_right.bind (run row28422Orientation.signs 32 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5ba90b084b471b451b051b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b471a190a940b1a571a4a174a074a190719092709740)) = box28422_11_gram18_run0 := by decide +kernel

private def box28422_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram18_run0.bind (run row28422Orientation.signs 21 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5))).map Grid.toRows)
private def box28422_11_gram18_run32 : Option (Grid 12) := box28422_11_gram18_run32Rows.map Grid.ofRows
private theorem box28422_11_gram18_run32_eq : (box28422_11_gram18_run0.bind (run row28422Orientation.signs 21 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5)) = box28422_11_gram18_run32 := by decide +kernel

private theorem box28422_11_gram18_run : box28422_11_gram14_right.bind (run row28422Orientation.signs 53 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5ba90b084b471b451b051b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b471a190a940b1a571a4a174a074a190719092709740) = box28422_11_gram18_run32 :=
  run_from_eq row28422Orientation.signs 32 21 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5ba90b084b471b451b051b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b471a190a940b1a571a4a174a074a190719092709740 box28422_11_gram18_run0_eq (box28422_11_gram18_run32_eq)

def box28422_11_gram18 : Tree 12 := .close 53 0xb9717190972092b6b296b1a597b1ba91b781b971ba51b1a5ba91b781ba51b1a5ba91ba51b1a5ba91b1a5ba90b084b471b451b051b1a550a354a1ba90a190a940a340a097b084b451b051a940a09750a354a1a091b471a190a940b1a571a4a174a074a190719092709740
private theorem box28422_11_gram18_checked : box28422_11_gram18.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram18_run (by decide +kernel)

def box28422_11_gram14 : Tree 12 := .split 18 0x75a4549195a3a940a097a940a097a940a09797817190a940a097a087a893a97497817130 4 7 (-136740419528283) box28422_11_gram15 box28422_11_gram18
private theorem box28422_11_gram14_checked : box28422_11_gram14.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram14_run box28422_11_gram14_left_eq box28422_11_gram14_right_eq box28422_11_gram15_checked box28422_11_gram18_checked

private def box28422_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram13_right.bind (run row28422Orientation.signs 7 0x4273423182703270974073407320))).map Grid.toRows)
private def box28422_11_gram19_run0 : Option (Grid 12) := box28422_11_gram19_run0Rows.map Grid.ofRows
private theorem box28422_11_gram19_run0_eq : (box28422_11_gram13_right.bind (run row28422Orientation.signs 7 0x4273423182703270974073407320)) = box28422_11_gram19_run0 := by decide +kernel

private theorem box28422_11_gram19_run : box28422_11_gram13_right.bind (run row28422Orientation.signs 7 0x4273423182703270974073407320) = box28422_11_gram19_run0 :=
  box28422_11_gram19_run0_eq

private def box28422_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram19_run0 0 0 4 7 (-136740419528283) false).map Grid.toRows)
private def box28422_11_gram19_left : Option (Grid 12) := box28422_11_gram19_leftRows.map Grid.ofRows
private theorem box28422_11_gram19_left_eq : splitChild? row28422Orientation.signs box28422_11_gram19_run0 0 0 4 7 (-136740419528283) false = box28422_11_gram19_left := by decide +kernel

private def box28422_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram19_run0 0 0 4 7 (-136740419528283) true).map Grid.toRows)
private def box28422_11_gram19_right : Option (Grid 12) := box28422_11_gram19_rightRows.map Grid.ofRows
private theorem box28422_11_gram19_right_eq : splitChild? row28422Orientation.signs box28422_11_gram19_run0 0 0 4 7 (-136740419528283) true = box28422_11_gram19_right := by decide +kernel

private def box28422_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram19_left.bind (run row28422Orientation.signs 1 0x7043))).map Grid.toRows)
private def box28422_11_gram20_run0 : Option (Grid 12) := box28422_11_gram20_run0Rows.map Grid.ofRows
private theorem box28422_11_gram20_run0_eq : (box28422_11_gram19_left.bind (run row28422Orientation.signs 1 0x7043)) = box28422_11_gram20_run0 := by decide +kernel

private theorem box28422_11_gram20_run : box28422_11_gram19_left.bind (run row28422Orientation.signs 1 0x7043) = box28422_11_gram20_run0 :=
  box28422_11_gram20_run0_eq

def box28422_11_gram20 : Tree 12 := .close 1 0x7043
private theorem box28422_11_gram20_checked : box28422_11_gram20.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram20_run (by decide +kernel)

private def box28422_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram19_right.bind (run row28422Orientation.signs 14 0x95a39283529150916190a97495a39781a1947184a974a27497817140))).map Grid.toRows)
private def box28422_11_gram21_run0 : Option (Grid 12) := box28422_11_gram21_run0Rows.map Grid.ofRows
private theorem box28422_11_gram21_run0_eq : (box28422_11_gram19_right.bind (run row28422Orientation.signs 14 0x95a39283529150916190a97495a39781a1947184a974a27497817140)) = box28422_11_gram21_run0 := by decide +kernel

private theorem box28422_11_gram21_run : box28422_11_gram19_right.bind (run row28422Orientation.signs 14 0x95a39283529150916190a97495a39781a1947184a974a27497817140) = box28422_11_gram21_run0 :=
  box28422_11_gram21_run0_eq

private def box28422_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram21_run0 0 0 0 7 (196800792545668) false).map Grid.toRows)
private def box28422_11_gram21_left : Option (Grid 12) := box28422_11_gram21_leftRows.map Grid.ofRows
private theorem box28422_11_gram21_left_eq : splitChild? row28422Orientation.signs box28422_11_gram21_run0 0 0 0 7 (196800792545668) false = box28422_11_gram21_left := by decide +kernel

private def box28422_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram21_run0 0 0 0 7 (196800792545668) true).map Grid.toRows)
private def box28422_11_gram21_right : Option (Grid 12) := box28422_11_gram21_rightRows.map Grid.ofRows
private theorem box28422_11_gram21_right_eq : splitChild? row28422Orientation.signs box28422_11_gram21_run0 0 0 0 7 (196800792545668) true = box28422_11_gram21_right := by decide +kernel

private def box28422_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram21_left.bind (run row28422Orientation.signs 28 0x639064a9a690a69776926072b051a940a074928376925091957182712130a097b1a5a17475a3928382738073759071909270327097407340))).map Grid.toRows)
private def box28422_11_gram22_run0 : Option (Grid 12) := box28422_11_gram22_run0Rows.map Grid.ofRows
private theorem box28422_11_gram22_run0_eq : (box28422_11_gram21_left.bind (run row28422Orientation.signs 28 0x639064a9a690a69776926072b051a940a074928376925091957182712130a097b1a5a17475a3928382738073759071909270327097407340)) = box28422_11_gram22_run0 := by decide +kernel

private theorem box28422_11_gram22_run : box28422_11_gram21_left.bind (run row28422Orientation.signs 28 0x639064a9a690a69776926072b051a940a074928376925091957182712130a097b1a5a17475a3928382738073759071909270327097407340) = box28422_11_gram22_run0 :=
  box28422_11_gram22_run0_eq

private def box28422_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram22_run0 0 0 4 7 (-126799480870843) false).map Grid.toRows)
private def box28422_11_gram22_left : Option (Grid 12) := box28422_11_gram22_leftRows.map Grid.ofRows
private theorem box28422_11_gram22_left_eq : splitChild? row28422Orientation.signs box28422_11_gram22_run0 0 0 4 7 (-126799480870843) false = box28422_11_gram22_left := by decide +kernel

private def box28422_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_11_gram22_run0 0 0 4 7 (-126799480870843) true).map Grid.toRows)
private def box28422_11_gram22_right : Option (Grid 12) := box28422_11_gram22_rightRows.map Grid.ofRows
private theorem box28422_11_gram22_right_eq : splitChild? row28422Orientation.signs box28422_11_gram22_run0 0 0 4 7 (-126799480870843) true = box28422_11_gram22_right := by decide +kernel

private def box28422_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram22_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5b981b9a0ba9098a7b1a5b084a8938493b451ba90921098a7b1a5a893b9a0ba90a190a940b084a0748074849381932173b432549198719571b471827142313270974073407140))).map Grid.toRows)
private def box28422_11_gram23_run0 : Option (Grid 12) := box28422_11_gram23_run0Rows.map Grid.ofRows
private theorem box28422_11_gram23_run0_eq : (box28422_11_gram22_left.bind (run row28422Orientation.signs 32 0x21b8b296b1a5b981b9a0ba9098a7b1a5b084a8938493b451ba90921098a7b1a5a893b9a0ba90a190a940b084a0748074849381932173b432549198719571b471827142313270974073407140)) = box28422_11_gram23_run0 := by decide +kernel

private def box28422_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram23_run0.bind (run row28422Orientation.signs 6 0x21b8b296b1a5b981b9a0ba90))).map Grid.toRows)
private def box28422_11_gram23_run32 : Option (Grid 12) := box28422_11_gram23_run32Rows.map Grid.ofRows
private theorem box28422_11_gram23_run32_eq : (box28422_11_gram23_run0.bind (run row28422Orientation.signs 6 0x21b8b296b1a5b981b9a0ba90)) = box28422_11_gram23_run32 := by decide +kernel

private theorem box28422_11_gram23_run : box28422_11_gram22_left.bind (run row28422Orientation.signs 38 0x21b8b296b1a5b981b9a0ba9098a7b1a5b084a8938493b451ba90921098a7b1a5a893b9a0ba90a190a940b084a0748074849381932173b432549198719571b471827142313270974073407140) = box28422_11_gram23_run32 :=
  run_from_eq row28422Orientation.signs 32 6 0x21b8b296b1a5b981b9a0ba9098a7b1a5b084a8938493b451ba90921098a7b1a5a893b9a0ba90a190a940b084a0748074849381932173b432549198719571b471827142313270974073407140 box28422_11_gram23_run0_eq (box28422_11_gram23_run32_eq)

def box28422_11_gram23 : Tree 12 := .close 38 0x21b8b296b1a5b981b9a0ba9098a7b1a5b084a8938493b451ba90921098a7b1a5a893b9a0ba90a190a940b084a0748074849381932173b432549198719571b471827142313270974073407140
private theorem box28422_11_gram23_checked : box28422_11_gram23.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box28422_11_gram23_run (by decide +kernel)

private def box28422_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram22_right.bind (run row28422Orientation.signs 32 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296b1a5b08475a3a273607276326571b451b0515041b9a0ba90a190a940a34063976197b084a07484937642b432549198719571b471537164909270427097407140))).map Grid.toRows)
private def box28422_11_gram24_run0 : Option (Grid 12) := box28422_11_gram24_run0Rows.map Grid.ofRows
private theorem box28422_11_gram24_run0_eq : (box28422_11_gram22_right.bind (run row28422Orientation.signs 32 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296b1a5b08475a3a273607276326571b451b0515041b9a0ba90a190a940a34063976197b084a07484937642b432549198719571b471537164909270427097407140)) = box28422_11_gram24_run0 := by decide +kernel

private def box28422_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram24_run0.bind (run row28422Orientation.signs 32 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296))).map Grid.toRows)
private def box28422_11_gram24_run32 : Option (Grid 12) := box28422_11_gram24_run32Rows.map Grid.ofRows
private theorem box28422_11_gram24_run32_eq : (box28422_11_gram24_run0.bind (run row28422Orientation.signs 32 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296)) = box28422_11_gram24_run32 := by decide +kernel

private def box28422_11_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram24_run32.bind (run row28422Orientation.signs 10 0x42a7429792b697a6b296a296b976a6b5ba7565a3))).map Grid.toRows)
private def box28422_11_gram24_run64 : Option (Grid 12) := box28422_11_gram24_run64Rows.map Grid.ofRows
private theorem box28422_11_gram24_run64_eq : (box28422_11_gram24_run32.bind (run row28422Orientation.signs 10 0x42a7429792b697a6b296a296b976a6b5ba7565a3)) = box28422_11_gram24_run64 := by decide +kernel

private theorem box28422_11_gram24_run : box28422_11_gram22_right.bind (run row28422Orientation.signs 74 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296b1a5b08475a3a273607276326571b451b0515041b9a0ba90a190a940a34063976197b084a07484937642b432549198719571b471537164909270427097407140) = box28422_11_gram24_run64 :=
  run_from_eq row28422Orientation.signs 32 42 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296b1a5b08475a3a273607276326571b451b0515041b9a0ba90a190a940a34063976197b084a07484937642b432549198719571b471537164909270427097407140 box28422_11_gram24_run0_eq (run_from_eq row28422Orientation.signs 32 10 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296 box28422_11_gram24_run32_eq (box28422_11_gram24_run64_eq))

def box28422_11_gram24 : Tree 12 := .close 74 0x42a7429792b697a6b296a296b976a6b5ba7565a3a65376327532b981b7815321ba90b94075a963a995b621b652969276b1a5b08452a3b462ba91b091957165715261b061a651b451b9a0a690649061976097b296b1a5b08475a3a273607276326571b451b0515041b9a0ba90a190a940a34063976197b084a07484937642b432549198719571b471537164909270427097407140
private theorem box28422_11_gram24_checked : box28422_11_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram24_run (by decide +kernel)

def box28422_11_gram22 : Tree 12 := .split 28 0x639064a9a690a69776926072b051a940a074928376925091957182712130a097b1a5a17475a3928382738073759071909270327097407340 4 7 (-126799480870843) box28422_11_gram23 box28422_11_gram24
private theorem box28422_11_gram22_checked : box28422_11_gram22.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram22_run box28422_11_gram22_left_eq box28422_11_gram22_right_eq box28422_11_gram23_checked box28422_11_gram24_checked

private def box28422_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram21_right.bind (run row28422Orientation.signs 32 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873a273217371437632703263715371a19071903270a94097407340973021306197a097a97475a37193974371437692703297317590927032709740734071307320))).map Grid.toRows)
private def box28422_11_gram25_run0 : Option (Grid 12) := box28422_11_gram25_run0Rows.map Grid.ofRows
private theorem box28422_11_gram25_run0_eq : (box28422_11_gram21_right.bind (run row28422Orientation.signs 32 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873a273217371437632703263715371a19071903270a94097407340973021306197a097a97475a37193974371437692703297317590927032709740734071307320)) = box28422_11_gram25_run0 := by decide +kernel

private def box28422_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_11_gram25_run0.bind (run row28422Orientation.signs 30 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873))).map Grid.toRows)
private def box28422_11_gram25_run32 : Option (Grid 12) := box28422_11_gram25_run32Rows.map Grid.ofRows
private theorem box28422_11_gram25_run32_eq : (box28422_11_gram25_run0.bind (run row28422Orientation.signs 30 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873)) = box28422_11_gram25_run32 := by decide +kernel

private theorem box28422_11_gram25_run : box28422_11_gram21_right.bind (run row28422Orientation.signs 62 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873a273217371437632703263715371a19071903270a94097407340973021306197a097a97475a37193974371437692703297317590927032709740734071307320) = box28422_11_gram25_run32 :=
  run_from_eq row28422Orientation.signs 32 30 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873a273217371437632703263715371a19071903270a94097407340973021306197a097a97475a37193974371437692703297317590927032709740734071307320 box28422_11_gram25_run0_eq (box28422_11_gram25_run32_eq)

def box28422_11_gram25 : Tree 12 := .close 62 0x21b6b1756175719475a3b783b2838273b162b3527632753265715371b7617561b261526176217340973021303210b39863976197b1a575a352a39873a273217371437632703263715371a19071903270a94097407340973021306197a097a97475a37193974371437692703297317590927032709740734071307320
private theorem box28422_11_gram25_checked : box28422_11_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box28422_11_gram25_run (by decide +kernel)

def box28422_11_gram21 : Tree 12 := .split 14 0x95a39283529150916190a97495a39781a1947184a974a27497817140 0 7 (196800792545668) box28422_11_gram22 box28422_11_gram25
private theorem box28422_11_gram21_checked : box28422_11_gram21.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram21_run box28422_11_gram21_left_eq box28422_11_gram21_right_eq box28422_11_gram22_checked box28422_11_gram25_checked

def box28422_11_gram19 : Tree 12 := .split 7 0x4273423182703270974073407320 4 7 (-136740419528283) box28422_11_gram20 box28422_11_gram21
private theorem box28422_11_gram19_checked : box28422_11_gram19.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram19_run box28422_11_gram19_left_eq box28422_11_gram19_right_eq box28422_11_gram20_checked box28422_11_gram21_checked

def box28422_11_gram13 : Tree 12 := .split 1 0x97a4 0 7 (185380471069630) box28422_11_gram14 box28422_11_gram19
private theorem box28422_11_gram13_checked : box28422_11_gram13.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram13_run box28422_11_gram13_left_eq box28422_11_gram13_right_eq box28422_11_gram14_checked box28422_11_gram19_checked

def box28422_11_gram11 : Tree 12 := .split 1 0x7320 4 7 (-156622296843162) box28422_11_gram12 box28422_11_gram13
private theorem box28422_11_gram11_checked : box28422_11_gram11.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box28422_11_gram11_run box28422_11_gram11_left_eq box28422_11_gram11_right_eq box28422_11_gram12_checked box28422_11_gram13_checked

def box28422_11_gram7 : Tree 12 := .split 1 0x97a4 0 7 (162539828117554) box28422_11_gram8 box28422_11_gram11
theorem box28422_11_gram7_checked : box28422_11_gram7.checkToFrom row28422Orientation.signs (fun _ => false) box28422_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box28422_11_gram7_run box28422_11_gram7_left_eq box28422_11_gram7_right_eq box28422_11_gram8_checked box28422_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
