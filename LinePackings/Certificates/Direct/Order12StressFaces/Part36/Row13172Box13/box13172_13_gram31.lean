module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box13.Bounds

/-! # Gram checks for row 13172 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_13_gram31_run : box13172_13_gram30_left.bind (run row13172Orientation.signs 0 0x0) = box13172_13_gram30_left :=
  run_from_zero row13172Orientation.signs 0 box13172_13_gram30_left

private def box13172_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram30_left 0 0 3 4 (88847386123971) false).map Grid.toRows)
private def box13172_13_gram31_left : Option (Grid 12) := box13172_13_gram31_leftRows.map Grid.ofRows
private theorem box13172_13_gram31_left_eq : splitChild? row13172Orientation.signs box13172_13_gram30_left 0 0 3 4 (88847386123971) false = box13172_13_gram31_left := by decide +kernel

private def box13172_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram30_left 0 0 3 4 (88847386123971) true).map Grid.toRows)
private def box13172_13_gram31_right : Option (Grid 12) := box13172_13_gram31_rightRows.map Grid.ofRows
private theorem box13172_13_gram31_right_eq : splitChild? row13172Orientation.signs box13172_13_gram30_left 0 0 3 4 (88847386123971) true = box13172_13_gram31_right := by decide +kernel

private def box13172_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram31_left.bind (run row13172Orientation.signs 24 0xb043b3a8a8b3b3a7b740b0438740b3a8a8b3a87384738740b3a8b3a7a87384703270b7408740a0737043b04190414031))).map Grid.toRows)
private def box13172_13_gram32_run0 : Option (Grid 12) := box13172_13_gram32_run0Rows.map Grid.ofRows
private theorem box13172_13_gram32_run0_eq : (box13172_13_gram31_left.bind (run row13172Orientation.signs 24 0xb043b3a8a8b3b3a7b740b0438740b3a8a8b3a87384738740b3a8b3a7a87384703270b7408740a0737043b04190414031)) = box13172_13_gram32_run0 := by decide +kernel

private theorem box13172_13_gram32_run : box13172_13_gram31_left.bind (run row13172Orientation.signs 24 0xb043b3a8a8b3b3a7b740b0438740b3a8a8b3a87384738740b3a8b3a7a87384703270b7408740a0737043b04190414031) = box13172_13_gram32_run0 :=
  box13172_13_gram32_run0_eq

private def box13172_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram32_run0 0 0 3 10 (-116366181508917) false).map Grid.toRows)
private def box13172_13_gram32_left : Option (Grid 12) := box13172_13_gram32_leftRows.map Grid.ofRows
private theorem box13172_13_gram32_left_eq : splitChild? row13172Orientation.signs box13172_13_gram32_run0 0 0 3 10 (-116366181508917) false = box13172_13_gram32_left := by decide +kernel

private def box13172_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram32_run0 0 0 3 10 (-116366181508917) true).map Grid.toRows)
private def box13172_13_gram32_right : Option (Grid 12) := box13172_13_gram32_rightRows.map Grid.ofRows
private theorem box13172_13_gram32_right_eq : splitChild? row13172Orientation.signs box13172_13_gram32_run0 0 0 3 10 (-116366181508917) true = box13172_13_gram32_right := by decide +kernel

private def box13172_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram32_left.bind (run row13172Orientation.signs 32 0x53a853a742a6a276a574a8b376a3a9b863b863a8b3a7a8b3b7a3b3a7b78393b863b8b3a8a8b387a3a87386b990b8b3a7a8b386b387a3b0435480b740b0a8b3a7a8b3b783b0435043b3a8b3a763a7a8b3a873b740))).map Grid.toRows)
private def box13172_13_gram33_run0 : Option (Grid 12) := box13172_13_gram33_run0Rows.map Grid.ofRows
private theorem box13172_13_gram33_run0_eq : (box13172_13_gram32_left.bind (run row13172Orientation.signs 32 0x53a853a742a6a276a574a8b376a3a9b863b863a8b3a7a8b3b7a3b3a7b78393b863b8b3a8a8b387a3a87386b990b8b3a7a8b386b387a3b0435480b740b0a8b3a7a8b3b783b0435043b3a8b3a763a7a8b3a873b740)) = box13172_13_gram33_run0 := by decide +kernel

private def box13172_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram33_run0.bind (run row13172Orientation.signs 10 0x53a853a742a6a276a574a8b376a3a9b863b863a8))).map Grid.toRows)
private def box13172_13_gram33_run32 : Option (Grid 12) := box13172_13_gram33_run32Rows.map Grid.ofRows
private theorem box13172_13_gram33_run32_eq : (box13172_13_gram33_run0.bind (run row13172Orientation.signs 10 0x53a853a742a6a276a574a8b376a3a9b863b863a8)) = box13172_13_gram33_run32 := by decide +kernel

private theorem box13172_13_gram33_run : box13172_13_gram32_left.bind (run row13172Orientation.signs 42 0x53a853a742a6a276a574a8b376a3a9b863b863a8b3a7a8b3b7a3b3a7b78393b863b8b3a8a8b387a3a87386b990b8b3a7a8b386b387a3b0435480b740b0a8b3a7a8b3b783b0435043b3a8b3a763a7a8b3a873b740) = box13172_13_gram33_run32 :=
  run_from_eq row13172Orientation.signs 32 10 0x53a853a742a6a276a574a8b376a3a9b863b863a8b3a7a8b3b7a3b3a7b78393b863b8b3a8a8b387a3a87386b990b8b3a7a8b386b387a3b0435480b740b0a8b3a7a8b3b783b0435043b3a8b3a763a7a8b3a873b740 box13172_13_gram33_run0_eq (box13172_13_gram33_run32_eq)

private def box13172_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram33_run32 0 0 3 4 (78653203787030) false).map Grid.toRows)
private def box13172_13_gram33_left : Option (Grid 12) := box13172_13_gram33_leftRows.map Grid.ofRows
private theorem box13172_13_gram33_left_eq : splitChild? row13172Orientation.signs box13172_13_gram33_run32 0 0 3 4 (78653203787030) false = box13172_13_gram33_left := by decide +kernel

private def box13172_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram33_run32 0 0 3 4 (78653203787030) true).map Grid.toRows)
private def box13172_13_gram33_right : Option (Grid 12) := box13172_13_gram33_rightRows.map Grid.ofRows
private theorem box13172_13_gram33_right_eq : splitChild? row13172Orientation.signs box13172_13_gram33_run32 0 0 3 4 (78653203787030) true = box13172_13_gram33_right := by decide +kernel

private def box13172_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram33_left.bind (run row13172Orientation.signs 32 0x432042a732a7a29672b5b7a47483b2538490a980a940a086804390628490924380439062324042b584539243324053a860a8b29642b5a574537454b392433240b29642b553749243324042a6b296a2969286825454b3548042708473a073a043904370434031))).map Grid.toRows)
private def box13172_13_gram34_run0 : Option (Grid 12) := box13172_13_gram34_run0Rows.map Grid.ofRows
private theorem box13172_13_gram34_run0_eq : (box13172_13_gram33_left.bind (run row13172Orientation.signs 32 0x432042a732a7a29672b5b7a47483b2538490a980a940a086804390628490924380439062324042b584539243324053a860a8b29642b5a574537454b392433240b29642b553749243324042a6b296a2969286825454b3548042708473a073a043904370434031)) = box13172_13_gram34_run0 := by decide +kernel

private def box13172_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram34_run0.bind (run row13172Orientation.signs 19 0x432042a732a7a29672b5b7a47483b2538490a980a940a0868043906284909243804390623240))).map Grid.toRows)
private def box13172_13_gram34_run32 : Option (Grid 12) := box13172_13_gram34_run32Rows.map Grid.ofRows
private theorem box13172_13_gram34_run32_eq : (box13172_13_gram34_run0.bind (run row13172Orientation.signs 19 0x432042a732a7a29672b5b7a47483b2538490a980a940a0868043906284909243804390623240)) = box13172_13_gram34_run32 := by decide +kernel

private theorem box13172_13_gram34_run : box13172_13_gram33_left.bind (run row13172Orientation.signs 51 0x432042a732a7a29672b5b7a47483b2538490a980a940a086804390628490924380439062324042b584539243324053a860a8b29642b5a574537454b392433240b29642b553749243324042a6b296a2969286825454b3548042708473a073a043904370434031) = box13172_13_gram34_run32 :=
  run_from_eq row13172Orientation.signs 32 19 0x432042a732a7a29672b5b7a47483b2538490a980a940a086804390628490924380439062324042b584539243324053a860a8b29642b5a574537454b392433240b29642b553749243324042a6b296a2969286825454b3548042708473a073a043904370434031 box13172_13_gram34_run0_eq (box13172_13_gram34_run32_eq)

def box13172_13_gram34 : Tree 12 := .close 51 0x432042a732a7a29672b5b7a47483b2538490a980a940a086804390628490924380439062324042b584539243324053a860a8b29642b5a574537454b392433240b29642b553749243324042a6b296a2969286825454b3548042708473a073a043904370434031
private theorem box13172_13_gram34_checked : box13172_13_gram34.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram34_run (by decide +kernel)

private def box13172_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram33_right.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243324053a860a8b29642b5537454b392433240b29642b5a574537454b3924332a042a6b296a296924332a042709286a0b4537454838473b043a043904370434031))).map Grid.toRows)
private def box13172_13_gram35_run0 : Option (Grid 12) := box13172_13_gram35_run0Rows.map Grid.ofRows
private theorem box13172_13_gram35_run0_eq : (box13172_13_gram33_right.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243324053a860a8b29642b5537454b392433240b29642b5a574537454b3924332a042a6b296a296924332a042709286a0b4537454838473b043a043904370434031)) = box13172_13_gram35_run0 := by decide +kernel

private def box13172_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram35_run0.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243))).map Grid.toRows)
private def box13172_13_gram35_run32 : Option (Grid 12) := box13172_13_gram35_run32Rows.map Grid.ofRows
private theorem box13172_13_gram35_run32_eq : (box13172_13_gram35_run0.bind (run row13172Orientation.signs 32 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243)) = box13172_13_gram35_run32 := by decide +kernel

private def box13172_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram35_run32.bind (run row13172Orientation.signs 6 0xa062a0323240a230423060a8))).map Grid.toRows)
private def box13172_13_gram35_run64 : Option (Grid 12) := box13172_13_gram35_run64Rows.map Grid.ofRows
private theorem box13172_13_gram35_run64_eq : (box13172_13_gram35_run32.bind (run row13172Orientation.signs 6 0xa062a0323240a230423060a8)) = box13172_13_gram35_run64 := by decide +kernel

private theorem box13172_13_gram35_run : box13172_13_gram33_right.bind (run row13172Orientation.signs 70 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243324053a860a8b29642b5537454b392433240b29642b5a574537454b3924332a042a6b296a296924332a042709286a0b4537454838473b043a043904370434031) = box13172_13_gram35_run64 :=
  run_from_eq row13172Orientation.signs 32 38 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243324053a860a8b29642b5537454b392433240b29642b5a574537454b3924332a042a6b296a296924332a042709286a0b4537454838473b043a043904370434031 box13172_13_gram35_run0_eq (run_from_eq row13172Orientation.signs 32 6 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243 box13172_13_gram35_run32_eq (box13172_13_gram35_run64_eq))

def box13172_13_gram35 : Tree 12 := .close 70 0xa062a0323240a230423060a832a7a296a08672b5b7a47483a873b253874380438490a980a940a0868043906284909243804390628490324042b59243804390623240b29642b5847554b39243324053a860a8b29642b5537454b392433240b29642b5a574537454b3924332a042a6b296a296924332a042709286a0b4537454838473b043a043904370434031
private theorem box13172_13_gram35_checked : box13172_13_gram35.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram35_run (by decide +kernel)

def box13172_13_gram33 : Tree 12 := .split 42 0x53a853a742a6a276a574a8b376a3a9b863b863a8b3a7a8b3b7a3b3a7b78393b863b8b3a8a8b387a3a87386b990b8b3a7a8b386b387a3b0435480b740b0a8b3a7a8b3b783b0435043b3a8b3a763a7a8b3a873b740 3 4 (78653203787030) box13172_13_gram34 box13172_13_gram35
private theorem box13172_13_gram33_checked : box13172_13_gram33.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram33_run box13172_13_gram33_left_eq box13172_13_gram33_right_eq box13172_13_gram34_checked box13172_13_gram35_checked

private def box13172_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram32_right.bind (run row13172Orientation.signs 31 0xb78387a3b3a8a8b3b3a7b78387a386b9a8b386b363b993b890b8b3a8b3a753a7b783a873b04387a3b3a8b0a8a8b3b3a7b740b0a4a57470a3a873a0315480))).map Grid.toRows)
private def box13172_13_gram36_run0 : Option (Grid 12) := box13172_13_gram36_run0Rows.map Grid.ofRows
private theorem box13172_13_gram36_run0_eq : (box13172_13_gram32_right.bind (run row13172Orientation.signs 31 0xb78387a3b3a8a8b3b3a7b78387a386b9a8b386b363b993b890b8b3a8b3a753a7b783a873b04387a3b3a8b0a8a8b3b3a7b740b0a4a57470a3a873a0315480)) = box13172_13_gram36_run0 := by decide +kernel

private theorem box13172_13_gram36_run : box13172_13_gram32_right.bind (run row13172Orientation.signs 31 0xb78387a3b3a8a8b3b3a7b78387a386b9a8b386b363b993b890b8b3a8b3a753a7b783a873b04387a3b3a8b0a8a8b3b3a7b740b0a4a57470a3a873a0315480) = box13172_13_gram36_run0 :=
  box13172_13_gram36_run0_eq

private def box13172_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram36_run0 0 0 3 4 (78653203787030) false).map Grid.toRows)
private def box13172_13_gram36_left : Option (Grid 12) := box13172_13_gram36_leftRows.map Grid.ofRows
private theorem box13172_13_gram36_left_eq : splitChild? row13172Orientation.signs box13172_13_gram36_run0 0 0 3 4 (78653203787030) false = box13172_13_gram36_left := by decide +kernel

private def box13172_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram36_run0 0 0 3 4 (78653203787030) true).map Grid.toRows)
private def box13172_13_gram36_right : Option (Grid 12) := box13172_13_gram36_rightRows.map Grid.ofRows
private theorem box13172_13_gram36_right_eq : splitChild? row13172Orientation.signs box13172_13_gram36_run0 0 0 3 4 (78653203787030) true = box13172_13_gram36_right := by decide +kernel

private def box13172_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram36_left.bind (run row13172Orientation.signs 27 0x73a4a394a9849384a9b384a37483a8538453a54393b853a85374a8b3a5b354b3b8a3b341b14053a8b3a4a574537474a354838473b043))).map Grid.toRows)
private def box13172_13_gram37_run0 : Option (Grid 12) := box13172_13_gram37_run0Rows.map Grid.ofRows
private theorem box13172_13_gram37_run0_eq : (box13172_13_gram36_left.bind (run row13172Orientation.signs 27 0x73a4a394a9849384a9b384a37483a8538453a54393b853a85374a8b3a5b354b3b8a3b341b14053a8b3a4a574537474a354838473b043)) = box13172_13_gram37_run0 := by decide +kernel

private theorem box13172_13_gram37_run : box13172_13_gram36_left.bind (run row13172Orientation.signs 27 0x73a4a394a9849384a9b384a37483a8538453a54393b853a85374a8b3a5b354b3b8a3b341b14053a8b3a4a574537474a354838473b043) = box13172_13_gram37_run0 :=
  box13172_13_gram37_run0_eq

def box13172_13_gram37 : Tree 12 := .close 27 0x73a4a394a9849384a9b384a37483a8538453a54393b853a85374a8b3a5b354b3b8a3b341b14053a8b3a4a574537474a354838473b043
private theorem box13172_13_gram37_checked : box13172_13_gram37.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram37_run (by decide +kernel)

private def box13172_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram36_right.bind (run row13172Orientation.signs 32 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243324042b5b29653749243324042b5548093b8b3a7b296928650748254a8b3b7435043b34154804270b14053a8b3a7507454838473a073b0439043704350434031))).map Grid.toRows)
private def box13172_13_gram38_run0 : Option (Grid 12) := box13172_13_gram38_run0Rows.map Grid.ofRows
private theorem box13172_13_gram38_run0_eq : (box13172_13_gram36_right.bind (run row13172Orientation.signs 32 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243324042b5b29653749243324042b5548093b8b3a7b296928650748254a8b3b7435043b34154804270b14053a8b3a7507454838473a073b0439043704350434031)) = box13172_13_gram38_run0 := by decide +kernel

private def box13172_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram38_run0.bind (run row13172Orientation.signs 30 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243))).map Grid.toRows)
private def box13172_13_gram38_run32 : Option (Grid 12) := box13172_13_gram38_run32Rows.map Grid.ofRows
private theorem box13172_13_gram38_run32_eq : (box13172_13_gram38_run0.bind (run row13172Orientation.signs 30 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243)) = box13172_13_gram38_run32 := by decide +kernel

private theorem box13172_13_gram38_run : box13172_13_gram36_right.bind (run row13172Orientation.signs 62 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243324042b5b29653749243324042b5548093b8b3a7b296928650748254a8b3b7435043b34154804270b14053a8b3a7507454838473a073b0439043704350434031) = box13172_13_gram38_run32 :=
  run_from_eq row13172Orientation.signs 32 30 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243324042b5b29653749243324042b5548093b8b3a7b296928650748254a8b3b7435043b34154804270b14053a8b3a7507454838473a073b0439043704350434031 box13172_13_gram38_run0_eq (box13172_13_gram38_run32_eq)

private def box13172_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram38_run32 0 0 3 10 (-111222081268547) false).map Grid.toRows)
private def box13172_13_gram38_left : Option (Grid 12) := box13172_13_gram38_leftRows.map Grid.ofRows
private theorem box13172_13_gram38_left_eq : splitChild? row13172Orientation.signs box13172_13_gram38_run32 0 0 3 10 (-111222081268547) false = box13172_13_gram38_left := by decide +kernel

private def box13172_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram38_run32 0 0 3 10 (-111222081268547) true).map Grid.toRows)
private def box13172_13_gram38_right : Option (Grid 12) := box13172_13_gram38_rightRows.map Grid.ofRows
private theorem box13172_13_gram38_right_eq : splitChild? row13172Orientation.signs box13172_13_gram38_run32 0 0 3 10 (-111222081268547) true = box13172_13_gram38_right := by decide +kernel

private def box13172_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram38_left.bind (run row13172Orientation.signs 32 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270a940934086b993b860a8b296a296a086a0b4b9a470a3a87387439243b0439043804370438490a940612074baa9b893b8b3a8a086a8b3b7a3a873804390628490))).map Grid.toRows)
private def box13172_13_gram39_run0 : Option (Grid 12) := box13172_13_gram39_run0Rows.map Grid.ofRows
private theorem box13172_13_gram39_run0_eq : (box13172_13_gram38_left.bind (run row13172Orientation.signs 32 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270a940934086b993b860a8b296a296a086a0b4b9a470a3a87387439243b0439043804370438490a940612074baa9b893b8b3a8a086a8b3b7a3a873804390628490)) = box13172_13_gram39_run0 := by decide +kernel

private def box13172_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram39_run0.bind (run row13172Orientation.signs 24 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270))).map Grid.toRows)
private def box13172_13_gram39_run32 : Option (Grid 12) := box13172_13_gram39_run32Rows.map Grid.ofRows
private theorem box13172_13_gram39_run32_eq : (box13172_13_gram39_run0.bind (run row13172Orientation.signs 24 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270)) = box13172_13_gram39_run32 := by decide +kernel

private theorem box13172_13_gram39_run : box13172_13_gram38_left.bind (run row13172Orientation.signs 56 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270a940934086b993b860a8b296a296a086a0b4b9a470a3a87387439243b0439043804370438490a940612074baa9b893b8b3a8a086a8b3b7a3a873804390628490) = box13172_13_gram39_run32 :=
  run_from_eq row13172Orientation.signs 32 24 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270a940934086b993b860a8b296a296a086a0b4b9a470a3a87387439243b0439043804370438490a940612074baa9b893b8b3a8a086a8b3b7a3a873804390628490 box13172_13_gram39_run0_eq (box13172_13_gram39_run32_eq)

def box13172_13_gram39 : Tree 12 := .close 56 0xa362a2716321618032404230213061a832a7a29642b57285639482a37183a87387439243824381438490a98061804270a940934086b993b860a8b296a296a086a0b4b9a470a3a87387439243b0439043804370438490a940612074baa9b893b8b3a8a086a8b3b7a3a873804390628490
private theorem box13172_13_gram39_checked : box13172_13_gram39.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram39_run (by decide +kernel)

private def box13172_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram38_right.bind (run row13172Orientation.signs 32 0x321032a721a7a29672858275a98482a372a371838743924381438490a9804270a840a296a086938480438490a980a940a840a086a8738043849070a380439062a03184902130))).map Grid.toRows)
private def box13172_13_gram40_run0 : Option (Grid 12) := box13172_13_gram40_run0Rows.map Grid.ofRows
private theorem box13172_13_gram40_run0_eq : (box13172_13_gram38_right.bind (run row13172Orientation.signs 32 0x321032a721a7a29672858275a98482a372a371838743924381438490a9804270a840a296a086938480438490a980a940a840a086a8738043849070a380439062a03184902130)) = box13172_13_gram40_run0 := by decide +kernel

private def box13172_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram40_run0.bind (run row13172Orientation.signs 3 0x321032a721a7))).map Grid.toRows)
private def box13172_13_gram40_run32 : Option (Grid 12) := box13172_13_gram40_run32Rows.map Grid.ofRows
private theorem box13172_13_gram40_run32_eq : (box13172_13_gram40_run0.bind (run row13172Orientation.signs 3 0x321032a721a7)) = box13172_13_gram40_run32 := by decide +kernel

private theorem box13172_13_gram40_run : box13172_13_gram38_right.bind (run row13172Orientation.signs 35 0x321032a721a7a29672858275a98482a372a371838743924381438490a9804270a840a296a086938480438490a980a940a840a086a8738043849070a380439062a03184902130) = box13172_13_gram40_run32 :=
  run_from_eq row13172Orientation.signs 32 3 0x321032a721a7a29672858275a98482a372a371838743924381438490a9804270a840a296a086938480438490a980a940a840a086a8738043849070a380439062a03184902130 box13172_13_gram40_run0_eq (box13172_13_gram40_run32_eq)

def box13172_13_gram40 : Tree 12 := .close 35 0x321032a721a7a29672858275a98482a372a371838743924381438490a9804270a840a296a086938480438490a980a940a840a086a8738043849070a380439062a03184902130
private theorem box13172_13_gram40_checked : box13172_13_gram40.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram40_run (by decide +kernel)

def box13172_13_gram38 : Tree 12 := .split 62 0x92432143804384903240642042b58043906260a8b296847554b39243324053a842b5b296a574537454b39243324053a842b5a5745374b29654b39243324042b5b29653749243324042b5548093b8b3a7b296928650748254a8b3b7435043b34154804270b14053a8b3a7507454838473a073b0439043704350434031 3 10 (-111222081268547) box13172_13_gram39 box13172_13_gram40
private theorem box13172_13_gram38_checked : box13172_13_gram38.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram38_run box13172_13_gram38_left_eq box13172_13_gram38_right_eq box13172_13_gram39_checked box13172_13_gram40_checked

def box13172_13_gram36 : Tree 12 := .split 31 0xb78387a3b3a8a8b3b3a7b78387a386b9a8b386b363b993b890b8b3a8b3a753a7b783a873b04387a3b3a8b0a8a8b3b3a7b740b0a4a57470a3a873a0315480 3 4 (78653203787030) box13172_13_gram37 box13172_13_gram38
private theorem box13172_13_gram36_checked : box13172_13_gram36.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram36_run box13172_13_gram36_left_eq box13172_13_gram36_right_eq box13172_13_gram37_checked box13172_13_gram38_checked

def box13172_13_gram32 : Tree 12 := .split 24 0xb043b3a8a8b3b3a7b740b0438740b3a8a8b3a87384738740b3a8b3a7a87384703270b7408740a0737043b04190414031 3 10 (-116366181508917) box13172_13_gram33 box13172_13_gram36
private theorem box13172_13_gram32_checked : box13172_13_gram32.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram32_run box13172_13_gram32_left_eq box13172_13_gram32_right_eq box13172_13_gram33_checked box13172_13_gram36_checked

private def box13172_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram31_right.bind (run row13172Orientation.signs 5 0xb740b0a4a04370434031))).map Grid.toRows)
private def box13172_13_gram41_run0 : Option (Grid 12) := box13172_13_gram41_run0Rows.map Grid.ofRows
private theorem box13172_13_gram41_run0_eq : (box13172_13_gram31_right.bind (run row13172Orientation.signs 5 0xb740b0a4a04370434031)) = box13172_13_gram41_run0 := by decide +kernel

private theorem box13172_13_gram41_run : box13172_13_gram31_right.bind (run row13172Orientation.signs 5 0xb740b0a4a04370434031) = box13172_13_gram41_run0 :=
  box13172_13_gram41_run0_eq

private def box13172_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram41_run0 0 0 3 10 (-116366181508917) false).map Grid.toRows)
private def box13172_13_gram41_left : Option (Grid 12) := box13172_13_gram41_leftRows.map Grid.ofRows
private theorem box13172_13_gram41_left_eq : splitChild? row13172Orientation.signs box13172_13_gram41_run0 0 0 3 10 (-116366181508917) false = box13172_13_gram41_left := by decide +kernel

private def box13172_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram41_run0 0 0 3 10 (-116366181508917) true).map Grid.toRows)
private def box13172_13_gram41_right : Option (Grid 12) := box13172_13_gram41_rightRows.map Grid.ofRows
private theorem box13172_13_gram41_right_eq : splitChild? row13172Orientation.signs box13172_13_gram41_run0 0 0 3 10 (-116366181508917) true = box13172_13_gram41_right := by decide +kernel

private def box13172_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram41_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_13_gram42_run0 : Option (Grid 12) := box13172_13_gram42_run0Rows.map Grid.ofRows
private theorem box13172_13_gram42_run0_eq : (box13172_13_gram41_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_13_gram42_run0 := by decide +kernel

private theorem box13172_13_gram42_run : box13172_13_gram41_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_13_gram42_run0 :=
  box13172_13_gram42_run0_eq

def box13172_13_gram42 : Tree 12 := .close 1 0xa043
private theorem box13172_13_gram42_checked : box13172_13_gram42.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram42_run (by decide +kernel)

private def box13172_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram41_right.bind (run row13172Orientation.signs 5 0xa8b3b3a8a8738740b3a7))).map Grid.toRows)
private def box13172_13_gram43_run0 : Option (Grid 12) := box13172_13_gram43_run0Rows.map Grid.ofRows
private theorem box13172_13_gram43_run0_eq : (box13172_13_gram41_right.bind (run row13172Orientation.signs 5 0xa8b3b3a8a8738740b3a7)) = box13172_13_gram43_run0 := by decide +kernel

private theorem box13172_13_gram43_run : box13172_13_gram41_right.bind (run row13172Orientation.signs 5 0xa8b3b3a8a8738740b3a7) = box13172_13_gram43_run0 :=
  box13172_13_gram43_run0_eq

private def box13172_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram43_run0 0 0 3 4 (99041568460911) false).map Grid.toRows)
private def box13172_13_gram43_left : Option (Grid 12) := box13172_13_gram43_leftRows.map Grid.ofRows
private theorem box13172_13_gram43_left_eq : splitChild? row13172Orientation.signs box13172_13_gram43_run0 0 0 3 4 (99041568460911) false = box13172_13_gram43_left := by decide +kernel

private def box13172_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram43_run0 0 0 3 4 (99041568460911) true).map Grid.toRows)
private def box13172_13_gram43_right : Option (Grid 12) := box13172_13_gram43_rightRows.map Grid.ofRows
private theorem box13172_13_gram43_right_eq : splitChild? row13172Orientation.signs box13172_13_gram43_run0 0 0 3 4 (99041568460911) true = box13172_13_gram43_right := by decide +kernel

private def box13172_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram43_left.bind (run row13172Orientation.signs 32 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7b7a3b74093b863b8b3a79286b0439043b3419041b740b14086b986b3a8738473a9439143b04363b993b8b3a8b0a8b3a787a3a8738470b7408740a04370434031))).map Grid.toRows)
private def box13172_13_gram44_run0 : Option (Grid 12) := box13172_13_gram44_run0Rows.map Grid.ofRows
private theorem box13172_13_gram44_run0_eq : (box13172_13_gram43_left.bind (run row13172Orientation.signs 32 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7b7a3b74093b863b8b3a79286b0439043b3419041b740b14086b986b3a8738473a9439143b04363b993b8b3a8b0a8b3a787a3a8738470b7408740a04370434031)) = box13172_13_gram44_run0 := by decide +kernel

private def box13172_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram44_run0.bind (run row13172Orientation.signs 11 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7))).map Grid.toRows)
private def box13172_13_gram44_run32 : Option (Grid 12) := box13172_13_gram44_run32Rows.map Grid.ofRows
private theorem box13172_13_gram44_run32_eq : (box13172_13_gram44_run0.bind (run row13172Orientation.signs 11 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7)) = box13172_13_gram44_run32 := by decide +kernel

private theorem box13172_13_gram44_run : box13172_13_gram43_left.bind (run row13172Orientation.signs 43 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7b7a3b74093b863b8b3a79286b0439043b3419041b740b14086b986b3a8738473a9439143b04363b993b8b3a8b0a8b3a787a3a8738470b7408740a04370434031) = box13172_13_gram44_run32 :=
  run_from_eq row13172Orientation.signs 32 11 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7b7a3b74093b863b8b3a79286b0439043b3419041b740b14086b986b3a8738473a9439143b04363b993b8b3a8b0a8b3a787a3a8738470b7408740a04370434031 box13172_13_gram44_run0_eq (box13172_13_gram44_run32_eq)

private def box13172_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram44_run32 0 0 3 10 (-111222081268547) false).map Grid.toRows)
private def box13172_13_gram44_left : Option (Grid 12) := box13172_13_gram44_leftRows.map Grid.ofRows
private theorem box13172_13_gram44_left_eq : splitChild? row13172Orientation.signs box13172_13_gram44_run32 0 0 3 10 (-111222081268547) false = box13172_13_gram44_left := by decide +kernel

private def box13172_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_13_gram44_run32 0 0 3 10 (-111222081268547) true).map Grid.toRows)
private def box13172_13_gram44_right : Option (Grid 12) := box13172_13_gram44_rightRows.map Grid.ofRows
private theorem box13172_13_gram44_right_eq : splitChild? row13172Orientation.signs box13172_13_gram44_run32 0 0 3 10 (-111222081268547) true = box13172_13_gram44_right := by decide +kernel

private def box13172_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram44_left.bind (run row13172Orientation.signs 18 0x409890a6a984a8438043849090a6a94380438490a94093b890a6b3a484a3a873a943a043))).map Grid.toRows)
private def box13172_13_gram45_run0 : Option (Grid 12) := box13172_13_gram45_run0Rows.map Grid.ofRows
private theorem box13172_13_gram45_run0_eq : (box13172_13_gram44_left.bind (run row13172Orientation.signs 18 0x409890a6a984a8438043849090a6a94380438490a94093b890a6b3a484a3a873a943a043)) = box13172_13_gram45_run0 := by decide +kernel

private theorem box13172_13_gram45_run : box13172_13_gram44_left.bind (run row13172Orientation.signs 18 0x409890a6a984a8438043849090a6a94380438490a94093b890a6b3a484a3a873a943a043) = box13172_13_gram45_run0 :=
  box13172_13_gram45_run0_eq

def box13172_13_gram45 : Tree 12 := .close 18 0x409890a6a984a8438043849090a6a94380438490a94093b890a6b3a484a3a873a943a043
private theorem box13172_13_gram45_checked : box13172_13_gram45.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box13172_13_gram45_run (by decide +kernel)

private def box13172_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram44_right.bind (run row13172Orientation.signs 32 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132a02130b296a296a08642b592438043423132a02130a9b842a6b296a296a8b384b39243423132a02130a9b8b3a742a6a086a27676a3a87363a032a0))).map Grid.toRows)
private def box13172_13_gram46_run0 : Option (Grid 12) := box13172_13_gram46_run0Rows.map Grid.ofRows
private theorem box13172_13_gram46_run0_eq : (box13172_13_gram44_right.bind (run row13172Orientation.signs 32 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132a02130b296a296a08642b592438043423132a02130a9b842a6b296a296a8b384b39243423132a02130a9b8b3a742a6a086a27676a3a87363a032a0)) = box13172_13_gram46_run0 := by decide +kernel

private def box13172_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram46_run0.bind (run row13172Orientation.signs 32 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b5))).map Grid.toRows)
private def box13172_13_gram46_run32 : Option (Grid 12) := box13172_13_gram46_run32Rows.map Grid.ofRows
private theorem box13172_13_gram46_run32_eq : (box13172_13_gram46_run0.bind (run row13172Orientation.signs 32 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b5)) = box13172_13_gram46_run32 := by decide +kernel

private def box13172_13_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram46_run32.bind (run row13172Orientation.signs 15 0x432032a7a296728582a3a87387439243824342318490a980a940a8403240))).map Grid.toRows)
private def box13172_13_gram46_run64 : Option (Grid 12) := box13172_13_gram46_run64Rows.map Grid.ofRows
private theorem box13172_13_gram46_run64_eq : (box13172_13_gram46_run32.bind (run row13172Orientation.signs 15 0x432032a7a296728582a3a87387439243824342318490a980a940a8403240)) = box13172_13_gram46_run64 := by decide +kernel

private theorem box13172_13_gram46_run : box13172_13_gram44_right.bind (run row13172Orientation.signs 79 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132a02130b296a296a08642b592438043423132a02130a9b842a6b296a296a8b384b39243423132a02130a9b8b3a742a6a086a27676a3a87363a032a0) = box13172_13_gram46_run64 :=
  run_from_eq row13172Orientation.signs 32 47 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132a02130b296a296a08642b592438043423132a02130a9b842a6b296a296a8b384b39243423132a02130a9b8b3a742a6a086a27676a3a87363a032a0 box13172_13_gram46_run0_eq (run_from_eq row13172Orientation.signs 32 15 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b5 box13172_13_gram46_run32_eq (box13172_13_gram46_run64_eq))

def box13172_13_gram46 : Tree 12 := .close 79 0x432032a7a296728582a3a87387439243824342318490a980a940a84032402130a296a0868043906242318490a94032402130a086924380439062423184903240213042b592439062423132402130b29642b59243423132402130b29642b59243423132a02130b296a296a08642b592438043423132a02130a9b842a6b296a296a8b384b39243423132a02130a9b8b3a742a6a086a27676a3a87363a032a0
private theorem box13172_13_gram46_checked : box13172_13_gram46.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram46_run (by decide +kernel)

def box13172_13_gram44 : Tree 12 := .split 43 0xa086a27676a3804363a860a8a0b4a8b384b3b043b3a7b7a3b74093b863b8b3a79286b0439043b3419041b740b14086b986b3a8738473a9439143b04363b993b8b3a8b0a8b3a787a3a8738470b7408740a04370434031 3 10 (-111222081268547) box13172_13_gram45 box13172_13_gram46
private theorem box13172_13_gram44_checked : box13172_13_gram44.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram44_run box13172_13_gram44_left_eq box13172_13_gram44_right_eq box13172_13_gram45_checked box13172_13_gram46_checked

private def box13172_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_13_gram43_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_13_gram47_run0 : Option (Grid 12) := box13172_13_gram47_run0Rows.map Grid.ofRows
private theorem box13172_13_gram47_run0_eq : (box13172_13_gram43_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_13_gram47_run0 := by decide +kernel

private theorem box13172_13_gram47_run : box13172_13_gram43_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_13_gram47_run0 :=
  box13172_13_gram47_run0_eq

def box13172_13_gram47 : Tree 12 := .close 1 0xa043
private theorem box13172_13_gram47_checked : box13172_13_gram47.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box13172_13_gram47_run (by decide +kernel)

def box13172_13_gram43 : Tree 12 := .split 5 0xa8b3b3a8a8738740b3a7 3 4 (99041568460911) box13172_13_gram44 box13172_13_gram47
private theorem box13172_13_gram43_checked : box13172_13_gram43.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram43_run box13172_13_gram43_left_eq box13172_13_gram43_right_eq box13172_13_gram44_checked box13172_13_gram47_checked

def box13172_13_gram41 : Tree 12 := .split 5 0xb740b0a4a04370434031 3 10 (-116366181508917) box13172_13_gram42 box13172_13_gram43
private theorem box13172_13_gram41_checked : box13172_13_gram41.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box13172_13_gram41_run box13172_13_gram41_left_eq box13172_13_gram41_right_eq box13172_13_gram42_checked box13172_13_gram43_checked

def box13172_13_gram31 : Tree 12 := .split 0 0x0 3 4 (88847386123971) box13172_13_gram32 box13172_13_gram41
theorem box13172_13_gram31_checked : box13172_13_gram31.checkToFrom row13172Orientation.signs (fun _ => false) box13172_13_gram30_left = true :=
  Tree.checkToFrom_split_eq box13172_13_gram31_run box13172_13_gram31_left_eq box13172_13_gram31_right_eq box13172_13_gram32_checked box13172_13_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
