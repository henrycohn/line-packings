module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13172_12_gram29_run : box13172_12_gram28_left.bind (run row13172Orientation.signs 0 0x0) = box13172_12_gram28_left :=
  run_from_zero row13172Orientation.signs 0 box13172_12_gram28_left

private def box13172_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram28_left 0 0 3 4 (88910495337416) false).map Grid.toRows)
private def box13172_12_gram29_left : Option (Grid 12) := box13172_12_gram29_leftRows.map Grid.ofRows
private theorem box13172_12_gram29_left_eq : splitChild? row13172Orientation.signs box13172_12_gram28_left 0 0 3 4 (88910495337416) false = box13172_12_gram29_left := by decide +kernel

private def box13172_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram28_left 0 0 3 4 (88910495337416) true).map Grid.toRows)
private def box13172_12_gram29_right : Option (Grid 12) := box13172_12_gram29_rightRows.map Grid.ofRows
private theorem box13172_12_gram29_right_eq : splitChild? row13172Orientation.signs box13172_12_gram28_left 0 0 3 4 (88910495337416) true = box13172_12_gram29_right := by decide +kernel

private def box13172_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram29_left.bind (run row13172Orientation.signs 23 0xb043b3a8a8b3b3a7b740b043b3a8a8b3a87384738740b3a8b3a7a873847042703270b74087407043b04190414031))).map Grid.toRows)
private def box13172_12_gram30_run0 : Option (Grid 12) := box13172_12_gram30_run0Rows.map Grid.ofRows
private theorem box13172_12_gram30_run0_eq : (box13172_12_gram29_left.bind (run row13172Orientation.signs 23 0xb043b3a8a8b3b3a7b740b043b3a8a8b3a87384738740b3a8b3a7a873847042703270b74087407043b04190414031)) = box13172_12_gram30_run0 := by decide +kernel

private theorem box13172_12_gram30_run : box13172_12_gram29_left.bind (run row13172Orientation.signs 23 0xb043b3a8a8b3b3a7b740b043b3a8a8b3a87384738740b3a8b3a7a873847042703270b74087407043b04190414031) = box13172_12_gram30_run0 :=
  box13172_12_gram30_run0_eq

private def box13172_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram30_run0 0 0 3 10 (-114843107982685) false).map Grid.toRows)
private def box13172_12_gram30_left : Option (Grid 12) := box13172_12_gram30_leftRows.map Grid.ofRows
private theorem box13172_12_gram30_left_eq : splitChild? row13172Orientation.signs box13172_12_gram30_run0 0 0 3 10 (-114843107982685) false = box13172_12_gram30_left := by decide +kernel

private def box13172_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram30_run0 0 0 3 10 (-114843107982685) true).map Grid.toRows)
private def box13172_12_gram30_right : Option (Grid 12) := box13172_12_gram30_rightRows.map Grid.ofRows
private theorem box13172_12_gram30_right_eq : splitChild? row13172Orientation.signs box13172_12_gram30_run0 0 0 3 10 (-114843107982685) true = box13172_12_gram30_right := by decide +kernel

private def box13172_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram30_left.bind (run row13172Orientation.signs 32 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8b3a8b3a75074a8b3b7835043548053a8b3a753a787a3b783a87384738743b3a85074a8b387a3b3a7a574a8b3b78350435480b3a853a8b3a7a8b3a8735043b740))).map Grid.toRows)
private def box13172_12_gram31_run0 : Option (Grid 12) := box13172_12_gram31_run0Rows.map Grid.ofRows
private theorem box13172_12_gram31_run0_eq : (box13172_12_gram30_left.bind (run row13172Orientation.signs 32 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8b3a8b3a75074a8b3b7835043548053a8b3a753a787a3b783a87384738743b3a85074a8b387a3b3a7a574a8b3b78350435480b3a853a8b3a7a8b3a8735043b740)) = box13172_12_gram31_run0 := by decide +kernel

private def box13172_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram31_run0.bind (run row13172Orientation.signs 16 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8))).map Grid.toRows)
private def box13172_12_gram31_run32 : Option (Grid 12) := box13172_12_gram31_run32Rows.map Grid.ofRows
private theorem box13172_12_gram31_run32_eq : (box13172_12_gram31_run0.bind (run row13172Orientation.signs 16 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8)) = box13172_12_gram31_run32 := by decide +kernel

private theorem box13172_12_gram31_run : box13172_12_gram30_left.bind (run row13172Orientation.signs 48 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8b3a8b3a75074a8b3b7835043548053a8b3a753a787a3b783a87384738743b3a85074a8b387a3b3a7a574a8b3b78350435480b3a853a8b3a7a8b3a8735043b740) = box13172_12_gram31_run32 :=
  run_from_eq row13172Orientation.signs 32 16 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8b3a8b3a75074a8b3b7835043548053a8b3a753a787a3b783a87384738743b3a85074a8b387a3b3a7a574a8b3b78350435480b3a853a8b3a7a8b3a8735043b740 box13172_12_gram31_run0_eq (box13172_12_gram31_run32_eq)

private def box13172_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram31_run32 0 0 3 4 (78523439695256) false).map Grid.toRows)
private def box13172_12_gram31_left : Option (Grid 12) := box13172_12_gram31_leftRows.map Grid.ofRows
private theorem box13172_12_gram31_left_eq : splitChild? row13172Orientation.signs box13172_12_gram31_run32 0 0 3 4 (78523439695256) false = box13172_12_gram31_left := by decide +kernel

private def box13172_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram31_run32 0 0 3 4 (78523439695256) true).map Grid.toRows)
private def box13172_12_gram31_right : Option (Grid 12) := box13172_12_gram31_rightRows.map Grid.ofRows
private theorem box13172_12_gram31_right_eq : splitChild? row13172Orientation.signs box13172_12_gram31_run32 0 0 3 4 (78523439695256) true = box13172_12_gram31_right := by decide +kernel

private def box13172_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram31_left.bind (run row13172Orientation.signs 32 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a27392438043906232406420a9b860a8b29642b5a873875384539243324042a6b296a296537454b392434270324053a842a6a2969286a5745374825454b3847370434031))).map Grid.toRows)
private def box13172_12_gram32_run0 : Option (Grid 12) := box13172_12_gram32_run0Rows.map Grid.ofRows
private theorem box13172_12_gram32_run0_eq : (box13172_12_gram31_left.bind (run row13172Orientation.signs 32 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a27392438043906232406420a9b860a8b29642b5a873875384539243324042a6b296a296537454b392434270324053a842a6a2969286a5745374825454b3847370434031)) = box13172_12_gram32_run0 := by decide +kernel

private def box13172_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram32_run0.bind (run row13172Orientation.signs 19 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a2739243))).map Grid.toRows)
private def box13172_12_gram32_run32 : Option (Grid 12) := box13172_12_gram32_run32Rows.map Grid.ofRows
private theorem box13172_12_gram32_run32_eq : (box13172_12_gram32_run0.bind (run row13172Orientation.signs 19 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a2739243)) = box13172_12_gram32_run32 := by decide +kernel

private theorem box13172_12_gram32_run : box13172_12_gram31_left.bind (run row13172Orientation.signs 51 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a27392438043906232406420a9b860a8b29642b5a873875384539243324042a6b296a296537454b392434270324053a842a6a2969286a5745374825454b3847370434031) = box13172_12_gram32_run32 :=
  run_from_eq row13172Orientation.signs 32 19 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a27392438043906232406420a9b860a8b29642b5a873875384539243324042a6b296a296537454b392434270324053a842a6a2969286a5745374825454b3847370434031 box13172_12_gram32_run0_eq (box13172_12_gram32_run32_eq)

def box13172_12_gram32 : Tree 12 := .close 51 0x8074849393423240423032a792a642a6a2969384a273a9628490324092a6a29642b5a27392438043906232406420a9b860a8b29642b5a873875384539243324042a6b296a296537454b392434270324053a842a6a2969286a5745374825454b3847370434031
private theorem box13172_12_gram32_checked : box13172_12_gram32.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram32_run (by decide +kernel)

private def box13172_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram31_right.bind (run row13172Orientation.signs 32 0x432032a742a6a296a96292a6a27392433240642042b5b296a2969243324042a6a296924332a0427042a6a2969286a086a0b4825460a38473b043a043804370434031))).map Grid.toRows)
private def box13172_12_gram33_run0 : Option (Grid 12) := box13172_12_gram33_run0Rows.map Grid.ofRows
private theorem box13172_12_gram33_run0_eq : (box13172_12_gram31_right.bind (run row13172Orientation.signs 32 0x432032a742a6a296a96292a6a27392433240642042b5b296a2969243324042a6a296924332a0427042a6a2969286a086a0b4825460a38473b043a043804370434031)) = box13172_12_gram33_run0 := by decide +kernel

private def box13172_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram33_run0.bind (run row13172Orientation.signs 1 0x4320))).map Grid.toRows)
private def box13172_12_gram33_run32 : Option (Grid 12) := box13172_12_gram33_run32Rows.map Grid.ofRows
private theorem box13172_12_gram33_run32_eq : (box13172_12_gram33_run0.bind (run row13172Orientation.signs 1 0x4320)) = box13172_12_gram33_run32 := by decide +kernel

private theorem box13172_12_gram33_run : box13172_12_gram31_right.bind (run row13172Orientation.signs 33 0x432032a742a6a296a96292a6a27392433240642042b5b296a2969243324042a6a296924332a0427042a6a2969286a086a0b4825460a38473b043a043804370434031) = box13172_12_gram33_run32 :=
  run_from_eq row13172Orientation.signs 32 1 0x432032a742a6a296a96292a6a27392433240642042b5b296a2969243324042a6a296924332a0427042a6a2969286a086a0b4825460a38473b043a043804370434031 box13172_12_gram33_run0_eq (box13172_12_gram33_run32_eq)

def box13172_12_gram33 : Tree 12 := .close 33 0x432032a742a6a296a96292a6a27392433240642042b5b296a2969243324042a6a296924332a0427042a6a2969286a086a0b4825460a38473b043a043804370434031
private theorem box13172_12_gram33_checked : box13172_12_gram33.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram33_run (by decide +kernel)

def box13172_12_gram31 : Tree 12 := .split 48 0x847554b3a9b863a8a0b45374a8b354b3b043b3a75374b7a3b783548093b863b8b3a8b3a75074a8b3b7835043548053a8b3a753a787a3b783a87384738743b3a85074a8b387a3b3a7a574a8b3b78350435480b3a853a8b3a7a8b3a8735043b740 3 4 (78523439695256) box13172_12_gram32 box13172_12_gram33
private theorem box13172_12_gram31_checked : box13172_12_gram31.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram31_run box13172_12_gram31_left_eq box13172_12_gram31_right_eq box13172_12_gram32_checked box13172_12_gram33_checked

private def box13172_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram30_right.bind (run row13172Orientation.signs 32 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a8738473b74154808740b140b3a8b0a8a8b384b3a873b04350438740b3a853a8b3a7a8b3a87384734270b740874090b8b3a8b3a7b0a471a370a3a873a073a031b740))).map Grid.toRows)
private def box13172_12_gram34_run0 : Option (Grid 12) := box13172_12_gram34_run0Rows.map Grid.ofRows
private theorem box13172_12_gram34_run0_eq : (box13172_12_gram30_right.bind (run row13172Orientation.signs 32 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a8738473b74154808740b140b3a8b0a8a8b384b3a873b04350438740b3a853a8b3a7a8b3a87384734270b740874090b8b3a8b3a7b0a471a370a3a873a073a031b740)) = box13172_12_gram34_run0 := by decide +kernel

private def box13172_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram34_run0.bind (run row13172Orientation.signs 32 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a873))).map Grid.toRows)
private def box13172_12_gram34_run32 : Option (Grid 12) := box13172_12_gram34_run32Rows.map Grid.ofRows
private theorem box13172_12_gram34_run32_eq : (box13172_12_gram34_run0.bind (run row13172Orientation.signs 32 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a873)) = box13172_12_gram34_run32 := by decide +kernel

private def box13172_12_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram34_run32.bind (run row13172Orientation.signs 30 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7))).map Grid.toRows)
private def box13172_12_gram34_run64 : Option (Grid 12) := box13172_12_gram34_run64Rows.map Grid.ofRows
private theorem box13172_12_gram34_run64_eq : (box13172_12_gram34_run32.bind (run row13172Orientation.signs 30 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7)) = box13172_12_gram34_run64 := by decide +kernel

private theorem box13172_12_gram34_run : box13172_12_gram30_right.bind (run row13172Orientation.signs 94 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a8738473b74154808740b140b3a8b0a8a8b384b3a873b04350438740b3a853a8b3a7a8b3a87384734270b740874090b8b3a8b3a7b0a471a370a3a873a073a031b740) = box13172_12_gram34_run64 :=
  run_from_eq row13172Orientation.signs 32 62 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a8738473b74154808740b140b3a8b0a8a8b384b3a873b04350438740b3a853a8b3a7a8b3a87384734270b740874090b8b3a8b3a7b0a471a370a3a873a073a031b740 box13172_12_gram34_run0_eq (run_from_eq row13172Orientation.signs 32 30 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a873 box13172_12_gram34_run32_eq (box13172_12_gram34_run64_eq))

private def box13172_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram34_run64 0 0 3 4 (78523439695256) false).map Grid.toRows)
private def box13172_12_gram34_left : Option (Grid 12) := box13172_12_gram34_leftRows.map Grid.ofRows
private theorem box13172_12_gram34_left_eq : splitChild? row13172Orientation.signs box13172_12_gram34_run64 0 0 3 4 (78523439695256) false = box13172_12_gram34_left := by decide +kernel

private def box13172_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram34_run64 0 0 3 4 (78523439695256) true).map Grid.toRows)
private def box13172_12_gram34_right : Option (Grid 12) := box13172_12_gram34_rightRows.map Grid.ofRows
private theorem box13172_12_gram34_right_eq : splitChild? row13172Orientation.signs box13172_12_gram34_run64 0 0 3 4 (78523439695256) true = box13172_12_gram34_right := by decide +kernel

private def box13172_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram34_left.bind (run row13172Orientation.signs 22 0xb3a8b385a3b45374a8b354b3b8a374a3a873b341b13053a8a3b4b3a4a5745374a8b374a354838473b341b140))).map Grid.toRows)
private def box13172_12_gram35_run0 : Option (Grid 12) := box13172_12_gram35_run0Rows.map Grid.ofRows
private theorem box13172_12_gram35_run0_eq : (box13172_12_gram34_left.bind (run row13172Orientation.signs 22 0xb3a8b385a3b45374a8b354b3b8a374a3a873b341b13053a8a3b4b3a4a5745374a8b374a354838473b341b140)) = box13172_12_gram35_run0 := by decide +kernel

private theorem box13172_12_gram35_run : box13172_12_gram34_left.bind (run row13172Orientation.signs 22 0xb3a8b385a3b45374a8b354b3b8a374a3a873b341b13053a8a3b4b3a4a5745374a8b374a354838473b341b140) = box13172_12_gram35_run0 :=
  box13172_12_gram35_run0_eq

def box13172_12_gram35 : Tree 12 := .close 22 0xb3a8b385a3b45374a8b354b3b8a374a3a873b341b13053a8a3b4b3a4a5745374a8b374a354838473b341b140
private theorem box13172_12_gram35_checked : box13172_12_gram35.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram35_run (by decide +kernel)

private def box13172_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram34_right.bind (run row13172Orientation.signs 32 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031324074baa9b893b8b29642b5a1b45374a9b3a8b3b7a39243b143b341548042703240b14093b8b3a7b29692865074825454838473b74370435043b3414031b140))).map Grid.toRows)
private def box13172_12_gram36_run0 : Option (Grid 12) := box13172_12_gram36_run0Rows.map Grid.ofRows
private theorem box13172_12_gram36_run0_eq : (box13172_12_gram34_right.bind (run row13172Orientation.signs 32 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031324074baa9b893b8b29642b5a1b45374a9b3a8b3b7a39243b143b341548042703240b14093b8b3a7b29692865074825454838473b74370435043b3414031b140)) = box13172_12_gram36_run0 := by decide +kernel

private def box13172_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram36_run0.bind (run row13172Orientation.signs 32 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031))).map Grid.toRows)
private def box13172_12_gram36_run32 : Option (Grid 12) := box13172_12_gram36_run32Rows.map Grid.ofRows
private theorem box13172_12_gram36_run32_eq : (box13172_12_gram36_run0.bind (run row13172Orientation.signs 32 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031)) = box13172_12_gram36_run32 := by decide +kernel

private def box13172_12_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram36_run32.bind (run row13172Orientation.signs 27 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b39243))).map Grid.toRows)
private def box13172_12_gram36_run64 : Option (Grid 12) := box13172_12_gram36_run64Rows.map Grid.ofRows
private theorem box13172_12_gram36_run64_eq : (box13172_12_gram36_run32.bind (run row13172Orientation.signs 27 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b39243)) = box13172_12_gram36_run64 := by decide +kernel

private theorem box13172_12_gram36_run : box13172_12_gram34_right.bind (run row13172Orientation.signs 91 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031324074baa9b893b8b29642b5a1b45374a9b3a8b3b7a39243b143b341548042703240b14093b8b3a7b29692865074825454838473b74370435043b3414031b140) = box13172_12_gram36_run64 :=
  run_from_eq row13172Orientation.signs 32 59 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031324074baa9b893b8b29642b5a1b45374a9b3a8b3b7a39243b143b341548042703240b14093b8b3a7b29692865074825454838473b74370435043b3414031b140 box13172_12_gram36_run0_eq (run_from_eq row13172Orientation.signs 32 27 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031 box13172_12_gram36_run32_eq (box13172_12_gram36_run64_eq))

def box13172_12_gram36 : Tree 12 := .close 91 0x92b692a6b275b9a4b7a4a98472a37483a873b25387438490a980a296537454b37483804390628490a980a94053a8a086537454b3924380439062a5328490324053a8a29642b5924380439062324060a8b29642b58475a574537454b392434270324053a8b29642b5a574537454b3924390437043a031324074baa9b893b8b29642b5a1b45374a9b3a8b3b7a39243b143b341548042703240b14093b8b3a7b29692865074825454838473b74370435043b3414031b140
private theorem box13172_12_gram36_checked : box13172_12_gram36.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram36_run (by decide +kernel)

def box13172_12_gram34 : Tree 12 := .split 94 0x53a8b0a8b3a753a7a574a8b3b783b0435480b3a8b3a75074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b78350435480b3a853a8b3a7a5745074a8b387a3b7835480b3a8b3a75074a8b3b78350435480b3a853a8b3a787a3b783a8b387a3b3a742b5a5745074a8b3b783b3a7b2969286825487a3a8738473b74154808740b140b3a8b0a8a8b384b3a873b04350438740b3a853a8b3a7a8b3a87384734270b740874090b8b3a8b3a7b0a471a370a3a873a073a031b740 3 4 (78523439695256) box13172_12_gram35 box13172_12_gram36
private theorem box13172_12_gram34_checked : box13172_12_gram34.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram34_run box13172_12_gram34_left_eq box13172_12_gram34_right_eq box13172_12_gram35_checked box13172_12_gram36_checked

def box13172_12_gram30 : Tree 12 := .split 23 0xb043b3a8a8b3b3a7b740b043b3a8a8b3a87384738740b3a8b3a7a873847042703270b74087407043b04190414031 3 10 (-114843107982685) box13172_12_gram31 box13172_12_gram34
private theorem box13172_12_gram30_checked : box13172_12_gram30.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram30_run box13172_12_gram30_left_eq box13172_12_gram30_right_eq box13172_12_gram31_checked box13172_12_gram34_checked

private def box13172_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram29_right.bind (run row13172Orientation.signs 5 0xb14090b8b04190414031))).map Grid.toRows)
private def box13172_12_gram37_run0 : Option (Grid 12) := box13172_12_gram37_run0Rows.map Grid.ofRows
private theorem box13172_12_gram37_run0_eq : (box13172_12_gram29_right.bind (run row13172Orientation.signs 5 0xb14090b8b04190414031)) = box13172_12_gram37_run0 := by decide +kernel

private theorem box13172_12_gram37_run : box13172_12_gram29_right.bind (run row13172Orientation.signs 5 0xb14090b8b04190414031) = box13172_12_gram37_run0 :=
  box13172_12_gram37_run0_eq

private def box13172_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram37_run0 0 0 3 10 (-114843107982685) false).map Grid.toRows)
private def box13172_12_gram37_left : Option (Grid 12) := box13172_12_gram37_leftRows.map Grid.ofRows
private theorem box13172_12_gram37_left_eq : splitChild? row13172Orientation.signs box13172_12_gram37_run0 0 0 3 10 (-114843107982685) false = box13172_12_gram37_left := by decide +kernel

private def box13172_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram37_run0 0 0 3 10 (-114843107982685) true).map Grid.toRows)
private def box13172_12_gram37_right : Option (Grid 12) := box13172_12_gram37_rightRows.map Grid.ofRows
private theorem box13172_12_gram37_right_eq : splitChild? row13172Orientation.signs box13172_12_gram37_run0 0 0 3 10 (-114843107982685) true = box13172_12_gram37_right := by decide +kernel

private def box13172_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram37_left.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_12_gram38_run0 : Option (Grid 12) := box13172_12_gram38_run0Rows.map Grid.ofRows
private theorem box13172_12_gram38_run0_eq : (box13172_12_gram37_left.bind (run row13172Orientation.signs 1 0xa043)) = box13172_12_gram38_run0 := by decide +kernel

private theorem box13172_12_gram38_run : box13172_12_gram37_left.bind (run row13172Orientation.signs 1 0xa043) = box13172_12_gram38_run0 :=
  box13172_12_gram38_run0_eq

def box13172_12_gram38 : Tree 12 := .close 1 0xa043
private theorem box13172_12_gram38_checked : box13172_12_gram38.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram38_run (by decide +kernel)

private def box13172_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram37_right.bind (run row13172Orientation.signs 3 0xb3a7b74171a3))).map Grid.toRows)
private def box13172_12_gram39_run0 : Option (Grid 12) := box13172_12_gram39_run0Rows.map Grid.ofRows
private theorem box13172_12_gram39_run0_eq : (box13172_12_gram37_right.bind (run row13172Orientation.signs 3 0xb3a7b74171a3)) = box13172_12_gram39_run0 := by decide +kernel

private theorem box13172_12_gram39_run : box13172_12_gram37_right.bind (run row13172Orientation.signs 3 0xb3a7b74171a3) = box13172_12_gram39_run0 :=
  box13172_12_gram39_run0_eq

private def box13172_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram39_run0 0 0 3 4 (99242105152580) false).map Grid.toRows)
private def box13172_12_gram39_left : Option (Grid 12) := box13172_12_gram39_leftRows.map Grid.ofRows
private theorem box13172_12_gram39_left_eq : splitChild? row13172Orientation.signs box13172_12_gram39_run0 0 0 3 4 (99242105152580) false = box13172_12_gram39_left := by decide +kernel

private def box13172_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram39_run0 0 0 3 4 (99242105152580) true).map Grid.toRows)
private def box13172_12_gram39_right : Option (Grid 12) := box13172_12_gram39_rightRows.map Grid.ofRows
private theorem box13172_12_gram39_right_eq : splitChild? row13172Orientation.signs box13172_12_gram39_run0 0 0 3 4 (99242105152580) true = box13172_12_gram39_right := by decide +kernel

private def box13172_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram39_left.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074baa9b863b860a8b3a7a276a0b4a8b384b3b7a376a3a8738473a9439143b043904363b993b863b8b3a787a3a873b741b3418740b140a8b37143b0437043b3414031))).map Grid.toRows)
private def box13172_12_gram40_run0 : Option (Grid 12) := box13172_12_gram40_run0Rows.map Grid.ofRows
private theorem box13172_12_gram40_run0_eq : (box13172_12_gram39_left.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074baa9b863b860a8b3a7a276a0b4a8b384b3b7a376a3a8738473a9439143b043904363b993b863b8b3a787a3a873b741b3418740b140a8b37143b0437043b3414031)) = box13172_12_gram40_run0 := by decide +kernel

private def box13172_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram40_run0.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074ba))).map Grid.toRows)
private def box13172_12_gram40_run32 : Option (Grid 12) := box13172_12_gram40_run32Rows.map Grid.ofRows
private theorem box13172_12_gram40_run32_eq : (box13172_12_gram40_run0.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074ba)) = box13172_12_gram40_run32 := by decide +kernel

private def box13172_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram40_run32.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0))).map Grid.toRows)
private def box13172_12_gram40_run64 : Option (Grid 12) := box13172_12_gram40_run64Rows.map Grid.ofRows
private theorem box13172_12_gram40_run64_eq : (box13172_12_gram40_run32.bind (run row13172Orientation.signs 32 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0)) = box13172_12_gram40_run64 := by decide +kernel

private def box13172_12_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram40_run64.bind (run row13172Orientation.signs 21 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296))).map Grid.toRows)
private def box13172_12_gram40_run96 : Option (Grid 12) := box13172_12_gram40_run96Rows.map Grid.ofRows
private theorem box13172_12_gram40_run96_eq : (box13172_12_gram40_run64.bind (run row13172Orientation.signs 21 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296)) = box13172_12_gram40_run96 := by decide +kernel

private theorem box13172_12_gram40_run : box13172_12_gram39_left.bind (run row13172Orientation.signs 117 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074baa9b863b860a8b3a7a276a0b4a8b384b3b7a376a3a8738473a9439143b043904363b993b863b8b3a787a3a873b741b3418740b140a8b37143b0437043b3414031) = box13172_12_gram40_run96 :=
  run_from_eq row13172Orientation.signs 32 85 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074baa9b863b860a8b3a7a276a0b4a8b384b3b7a376a3a8738473a9439143b043904363b993b863b8b3a787a3a873b741b3418740b140a8b37143b0437043b3414031 box13172_12_gram40_run0_eq (run_from_eq row13172Orientation.signs 32 53 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074ba box13172_12_gram40_run32_eq (run_from_eq row13172Orientation.signs 32 21 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0 box13172_12_gram40_run64_eq (box13172_12_gram40_run96_eq)))

private def box13172_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram40_run96 0 0 3 10 (-109634916763465) false).map Grid.toRows)
private def box13172_12_gram40_left : Option (Grid 12) := box13172_12_gram40_leftRows.map Grid.ofRows
private theorem box13172_12_gram40_left_eq : splitChild? row13172Orientation.signs box13172_12_gram40_run96 0 0 3 10 (-109634916763465) false = box13172_12_gram40_left := by decide +kernel

private def box13172_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram40_run96 0 0 3 10 (-109634916763465) true).map Grid.toRows)
private def box13172_12_gram40_right : Option (Grid 12) := box13172_12_gram40_rightRows.map Grid.ofRows
private theorem box13172_12_gram40_right_eq : splitChild? row13172Orientation.signs box13172_12_gram40_run96 0 0 3 10 (-109634916763465) true = box13172_12_gram40_right := by decide +kernel

private def box13172_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram40_left.bind (run row13172Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13172_12_gram41_run0 : Option (Grid 12) := box13172_12_gram41_run0Rows.map Grid.ofRows
private theorem box13172_12_gram41_run0_eq : (box13172_12_gram40_left.bind (run row13172Orientation.signs 1 0x3120)) = box13172_12_gram41_run0 := by decide +kernel

private theorem box13172_12_gram41_run : box13172_12_gram40_left.bind (run row13172Orientation.signs 1 0x3120) = box13172_12_gram41_run0 :=
  box13172_12_gram41_run0_eq

def box13172_12_gram41 : Tree 12 := .close 1 0x3120
private theorem box13172_12_gram41_checked : box13172_12_gram41.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box13172_12_gram41_run (by decide +kernel)

private def box13172_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram40_right.bind (run row13172Orientation.signs 1 0x3120))).map Grid.toRows)
private def box13172_12_gram42_run0 : Option (Grid 12) := box13172_12_gram42_run0Rows.map Grid.ofRows
private theorem box13172_12_gram42_run0_eq : (box13172_12_gram40_right.bind (run row13172Orientation.signs 1 0x3120)) = box13172_12_gram42_run0 := by decide +kernel

private theorem box13172_12_gram42_run : box13172_12_gram40_right.bind (run row13172Orientation.signs 1 0x3120) = box13172_12_gram42_run0 :=
  box13172_12_gram42_run0_eq

def box13172_12_gram42 : Tree 12 := .close 1 0x3120
private theorem box13172_12_gram42_checked : box13172_12_gram42.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram42_run (by decide +kernel)

def box13172_12_gram40 : Tree 12 := .split 117 0x32a721a7a2967285827582a372a37183a873874392438243814342318490a980a940a84032402130a296a086804390628490a940a08642b59243804390624231849032402130b29642b592439062423132402130b29642b59243423132402130b29642b59243423132a0213042a6b296a2969243423132a0213042a6a296a0868043927132a097402130a9b890a6a086a2769785a0b4a8b384b387a376a39743b043804332a0958074baa9b863b860a8b3a7a276a0b4a8b384b3b7a376a3a8738473a9439143b043904363b993b863b8b3a787a3a873b741b3418740b140a8b37143b0437043b3414031 3 10 (-109634916763465) box13172_12_gram41 box13172_12_gram42
private theorem box13172_12_gram40_checked : box13172_12_gram40.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram40_run box13172_12_gram40_left_eq box13172_12_gram40_right_eq box13172_12_gram41_checked box13172_12_gram42_checked

private def box13172_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram39_right.bind (run row13172Orientation.signs 1 0xa043))).map Grid.toRows)
private def box13172_12_gram43_run0 : Option (Grid 12) := box13172_12_gram43_run0Rows.map Grid.ofRows
private theorem box13172_12_gram43_run0_eq : (box13172_12_gram39_right.bind (run row13172Orientation.signs 1 0xa043)) = box13172_12_gram43_run0 := by decide +kernel

private theorem box13172_12_gram43_run : box13172_12_gram39_right.bind (run row13172Orientation.signs 1 0xa043) = box13172_12_gram43_run0 :=
  box13172_12_gram43_run0_eq

def box13172_12_gram43 : Tree 12 := .close 1 0xa043
private theorem box13172_12_gram43_checked : box13172_12_gram43.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram43_run (by decide +kernel)

def box13172_12_gram39 : Tree 12 := .split 3 0xb3a7b74171a3 3 4 (99242105152580) box13172_12_gram40 box13172_12_gram43
private theorem box13172_12_gram39_checked : box13172_12_gram39.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram39_run box13172_12_gram39_left_eq box13172_12_gram39_right_eq box13172_12_gram40_checked box13172_12_gram43_checked

def box13172_12_gram37 : Tree 12 := .split 5 0xb14090b8b04190414031 3 10 (-114843107982685) box13172_12_gram38 box13172_12_gram39
private theorem box13172_12_gram37_checked : box13172_12_gram37.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box13172_12_gram37_run box13172_12_gram37_left_eq box13172_12_gram37_right_eq box13172_12_gram38_checked box13172_12_gram39_checked

def box13172_12_gram29 : Tree 12 := .split 0 0x0 3 4 (88910495337416) box13172_12_gram30 box13172_12_gram37
theorem box13172_12_gram29_checked : box13172_12_gram29.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box13172_12_gram29_run box13172_12_gram29_left_eq box13172_12_gram29_right_eq box13172_12_gram30_checked box13172_12_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
