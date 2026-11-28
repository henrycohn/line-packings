module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box13.Bounds

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box14881_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram31_left.bind (run row14881Orientation.signs 2 0xa59895b3))).map Grid.toRows)
private def box14881_13_gram32_run0 : Option (Grid 12) := box14881_13_gram32_run0Rows.map Grid.ofRows
private theorem box14881_13_gram32_run0_eq : (box14881_13_gram31_left.bind (run row14881Orientation.signs 2 0xa59895b3)) = box14881_13_gram32_run0 := by decide +kernel

private theorem box14881_13_gram32_run : box14881_13_gram31_left.bind (run row14881Orientation.signs 2 0xa59895b3) = box14881_13_gram32_run0 :=
  box14881_13_gram32_run0_eq

private def box14881_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram32_run0 0 0 1 11 (115517735626313) false).map Grid.toRows)
private def box14881_13_gram32_left : Option (Grid 12) := box14881_13_gram32_leftRows.map Grid.ofRows
private theorem box14881_13_gram32_left_eq : splitChild? row14881Orientation.signs box14881_13_gram32_run0 0 0 1 11 (115517735626313) false = box14881_13_gram32_left := by decide +kernel

private def box14881_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram32_run0 0 0 1 11 (115517735626313) true).map Grid.toRows)
private def box14881_13_gram32_right : Option (Grid 12) := box14881_13_gram32_rightRows.map Grid.ofRows
private theorem box14881_13_gram32_right_eq : splitChild? row14881Orientation.signs box14881_13_gram32_run0 0 0 1 11 (115517735626313) true = box14881_13_gram32_right := by decide +kernel

private theorem box14881_13_gram33_run : box14881_13_gram32_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram32_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram32_left

private def box14881_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram32_left 0 0 3 11 (-86280796153877) false).map Grid.toRows)
private def box14881_13_gram33_left : Option (Grid 12) := box14881_13_gram33_leftRows.map Grid.ofRows
private theorem box14881_13_gram33_left_eq : splitChild? row14881Orientation.signs box14881_13_gram32_left 0 0 3 11 (-86280796153877) false = box14881_13_gram33_left := by decide +kernel

private def box14881_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram32_left 0 0 3 11 (-86280796153877) true).map Grid.toRows)
private def box14881_13_gram33_right : Option (Grid 12) := box14881_13_gram33_rightRows.map Grid.ofRows
private theorem box14881_13_gram33_right_eq : splitChild? row14881Orientation.signs box14881_13_gram32_left 0 0 3 11 (-86280796153877) true = box14881_13_gram33_right := by decide +kernel

private def box14881_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram33_left.bind (run row14881Orientation.signs 12 0xa753a39897838073a8b975b853b8a59887b395b3b093b983))).map Grid.toRows)
private def box14881_13_gram34_run0 : Option (Grid 12) := box14881_13_gram34_run0Rows.map Grid.ofRows
private theorem box14881_13_gram34_run0_eq : (box14881_13_gram33_left.bind (run row14881Orientation.signs 12 0xa753a39897838073a8b975b853b8a59887b395b3b093b983)) = box14881_13_gram34_run0 := by decide +kernel

private theorem box14881_13_gram34_run : box14881_13_gram33_left.bind (run row14881Orientation.signs 12 0xa753a39897838073a8b975b853b8a59887b395b3b093b983) = box14881_13_gram34_run0 :=
  box14881_13_gram34_run0_eq

private def box14881_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram34_run0 0 0 1 11 (108242619008312) false).map Grid.toRows)
private def box14881_13_gram34_left : Option (Grid 12) := box14881_13_gram34_leftRows.map Grid.ofRows
private theorem box14881_13_gram34_left_eq : splitChild? row14881Orientation.signs box14881_13_gram34_run0 0 0 1 11 (108242619008312) false = box14881_13_gram34_left := by decide +kernel

private def box14881_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram34_run0 0 0 1 11 (108242619008312) true).map Grid.toRows)
private def box14881_13_gram34_right : Option (Grid 12) := box14881_13_gram34_rightRows.map Grid.ofRows
private theorem box14881_13_gram34_right_eq : splitChild? row14881Orientation.signs box14881_13_gram34_run0 0 0 1 11 (108242619008312) true = box14881_13_gram34_right := by decide +kernel

private def box14881_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram34_left.bind (run row14881Orientation.signs 2 0x43b1b081))).map Grid.toRows)
private def box14881_13_gram35_run0 : Option (Grid 12) := box14881_13_gram35_run0Rows.map Grid.ofRows
private theorem box14881_13_gram35_run0_eq : (box14881_13_gram34_left.bind (run row14881Orientation.signs 2 0x43b1b081)) = box14881_13_gram35_run0 := by decide +kernel

private theorem box14881_13_gram35_run : box14881_13_gram34_left.bind (run row14881Orientation.signs 2 0x43b1b081) = box14881_13_gram35_run0 :=
  box14881_13_gram35_run0_eq

private def box14881_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram35_run0 0 0 3 11 (-90615579953687) false).map Grid.toRows)
private def box14881_13_gram35_left : Option (Grid 12) := box14881_13_gram35_leftRows.map Grid.ofRows
private theorem box14881_13_gram35_left_eq : splitChild? row14881Orientation.signs box14881_13_gram35_run0 0 0 3 11 (-90615579953687) false = box14881_13_gram35_left := by decide +kernel

private def box14881_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram35_run0 0 0 3 11 (-90615579953687) true).map Grid.toRows)
private def box14881_13_gram35_right : Option (Grid 12) := box14881_13_gram35_rightRows.map Grid.ofRows
private theorem box14881_13_gram35_right_eq : splitChild? row14881Orientation.signs box14881_13_gram35_run0 0 0 3 11 (-90615579953687) true = box14881_13_gram35_right := by decide +kernel

private def box14881_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram35_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675637551939173b2536592b05240b194b092b032b0b295b67595b375b39783b0838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_13_gram36_run0 : Option (Grid 12) := box14881_13_gram36_run0Rows.map Grid.ofRows
private theorem box14881_13_gram36_run0_eq : (box14881_13_gram35_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675637551939173b2536592b05240b194b092b032b0b295b67595b375b39783b0838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1)) = box14881_13_gram36_run0 := by decide +kernel

private def box14881_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram36_run0.bind (run row14881Orientation.signs 14 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675))).map Grid.toRows)
private def box14881_13_gram36_run32 : Option (Grid 12) := box14881_13_gram36_run32Rows.map Grid.ofRows
private theorem box14881_13_gram36_run32_eq : (box14881_13_gram36_run0.bind (run row14881Orientation.signs 14 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675)) = box14881_13_gram36_run32 := by decide +kernel

private theorem box14881_13_gram36_run : box14881_13_gram35_left.bind (run row14881Orientation.signs 46 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675637551939173b2536592b05240b194b092b032b0b295b67595b375b39783b0838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1) = box14881_13_gram36_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675637551939173b2536592b05240b194b092b032b0b295b67595b375b39783b0838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1 box14881_13_gram36_run0_eq (box14881_13_gram36_run32_eq)

def box14881_13_gram36 : Tree 12 := .close 46 0x64a996b794a6b6759675b6536453653254b194b032b064a996b79675637551939173b2536592b05240b194b092b032b0b295b67595b375b39783b0838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1
private theorem box14881_13_gram36_checked : box14881_13_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram36_run (by decide +kernel)

private def box14881_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram35_right.bind (run row14881Orientation.signs 32 0x326442634362643242b142b0218064a996b782b5b6756375b653b253653294b032b09480637581939173b253659240b1b08192b032b096b76397b295b67595b375b397836573807392b053b8b295928587b395b392b390b3b983b073))).map Grid.toRows)
private def box14881_13_gram37_run0 : Option (Grid 12) := box14881_13_gram37_run0Rows.map Grid.ofRows
private theorem box14881_13_gram37_run0_eq : (box14881_13_gram35_right.bind (run row14881Orientation.signs 32 0x326442634362643242b142b0218064a996b782b5b6756375b653b253653294b032b09480637581939173b253659240b1b08192b032b096b76397b295b67595b375b397836573807392b053b8b295928587b395b392b390b3b983b073)) = box14881_13_gram37_run0 := by decide +kernel

private def box14881_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram37_run0.bind (run row14881Orientation.signs 14 0x326442634362643242b142b0218064a996b782b5b6756375b653b253))).map Grid.toRows)
private def box14881_13_gram37_run32 : Option (Grid 12) := box14881_13_gram37_run32Rows.map Grid.ofRows
private theorem box14881_13_gram37_run32_eq : (box14881_13_gram37_run0.bind (run row14881Orientation.signs 14 0x326442634362643242b142b0218064a996b782b5b6756375b653b253)) = box14881_13_gram37_run32 := by decide +kernel

private theorem box14881_13_gram37_run : box14881_13_gram35_right.bind (run row14881Orientation.signs 46 0x326442634362643242b142b0218064a996b782b5b6756375b653b253653294b032b09480637581939173b253659240b1b08192b032b096b76397b295b67595b375b397836573807392b053b8b295928587b395b392b390b3b983b073) = box14881_13_gram37_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x326442634362643242b142b0218064a996b782b5b6756375b653b253653294b032b09480637581939173b253659240b1b08192b032b096b76397b295b67595b375b397836573807392b053b8b295928587b395b392b390b3b983b073 box14881_13_gram37_run0_eq (box14881_13_gram37_run32_eq)

def box14881_13_gram37 : Tree 12 := .close 46 0x326442634362643242b142b0218064a996b782b5b6756375b653b253653294b032b09480637581939173b253659240b1b08192b032b096b76397b295b67595b375b397836573807392b053b8b295928587b395b392b390b3b983b073
private theorem box14881_13_gram37_checked : box14881_13_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram37_run (by decide +kernel)

def box14881_13_gram35 : Tree 12 := .split 2 0x43b1b081 3 11 (-90615579953687) box14881_13_gram36 box14881_13_gram37
private theorem box14881_13_gram35_checked : box14881_13_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram35_run box14881_13_gram35_left_eq box14881_13_gram35_right_eq box14881_13_gram36_checked box14881_13_gram37_checked

private def box14881_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram34_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_13_gram38_run0 : Option (Grid 12) := box14881_13_gram38_run0Rows.map Grid.ofRows
private theorem box14881_13_gram38_run0_eq : (box14881_13_gram34_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_13_gram38_run0 := by decide +kernel

private theorem box14881_13_gram38_run : box14881_13_gram34_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_13_gram38_run0 :=
  box14881_13_gram38_run0_eq

private def box14881_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram38_run0 0 0 3 11 (-90615579953687) false).map Grid.toRows)
private def box14881_13_gram38_left : Option (Grid 12) := box14881_13_gram38_leftRows.map Grid.ofRows
private theorem box14881_13_gram38_left_eq : splitChild? row14881Orientation.signs box14881_13_gram38_run0 0 0 3 11 (-90615579953687) false = box14881_13_gram38_left := by decide +kernel

private def box14881_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram38_run0 0 0 3 11 (-90615579953687) true).map Grid.toRows)
private def box14881_13_gram38_right : Option (Grid 12) := box14881_13_gram38_rightRows.map Grid.ofRows
private theorem box14881_13_gram38_right_eq : splitChild? row14881Orientation.signs box14881_13_gram38_run0 0 0 3 11 (-90615579953687) true = box14881_13_gram38_right := by decide +kernel

private def box14881_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram38_left.bind (run row14881Orientation.signs 32 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795b2957295a394a57495b375b354b3819397838073a753425192b0a5b975b853b894b7b2959285a57497b387b395b375b374b354b392b391b3b983745343b1b031))).map Grid.toRows)
private def box14881_13_gram39_run0 : Option (Grid 12) := box14881_13_gram39_run0Rows.map Grid.ofRows
private theorem box14881_13_gram39_run0_eq : (box14881_13_gram38_left.bind (run row14881Orientation.signs 32 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795b2957295a394a57495b375b354b3819397838073a753425192b0a5b975b853b894b7b2959285a57497b387b395b375b374b354b392b391b3b983745343b1b031)) = box14881_13_gram39_run0 := by decide +kernel

private def box14881_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram39_run0.bind (run row14881Orientation.signs 16 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795))).map Grid.toRows)
private def box14881_13_gram39_run32 : Option (Grid 12) := box14881_13_gram39_run32Rows.map Grid.ofRows
private theorem box14881_13_gram39_run32_eq : (box14881_13_gram39_run0.bind (run row14881Orientation.signs 16 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795)) = box14881_13_gram39_run32 := by decide +kernel

private theorem box14881_13_gram39_run : box14881_13_gram38_left.bind (run row14881Orientation.signs 48 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795b2957295a394a57495b375b354b3819397838073a753425192b0a5b975b853b894b7b2959285a57497b387b395b375b374b354b392b391b3b983745343b1b031) = box14881_13_gram39_run32 :=
  run_from_eq row14881Orientation.signs 32 16 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795b2957295a394a57495b375b354b3819397838073a753425192b0a5b975b853b894b7b2959285a57497b387b395b375b374b354b392b391b3b983745343b1b031 box14881_13_gram39_run0_eq (box14881_13_gram39_run32_eq)

def box14881_13_gram39 : Tree 12 := .close 48 0xb14242b1218042a9a27682b5a795a295b253a543a59292b032b094b7a276a795b2957295a394a57495b375b354b3819397838073a753425192b0a5b975b853b894b7b2959285a57497b387b395b375b374b354b392b391b3b983745343b1b031
private theorem box14881_13_gram39_checked : box14881_13_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram39_run (by decide +kernel)

private def box14881_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram38_right.bind (run row14881Orientation.signs 32 0x64a996b794a69675b6536453653264a996b76375b632653232b06375b253659294b092b032b0b29595b375b392b053b896b76397b295928597b395b354b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_13_gram40_run0 : Option (Grid 12) := box14881_13_gram40_run0Rows.map Grid.ofRows
private theorem box14881_13_gram40_run0_eq : (box14881_13_gram38_right.bind (run row14881Orientation.signs 32 0x64a996b794a69675b6536453653264a996b76375b632653232b06375b253659294b092b032b0b29595b375b392b053b896b76397b295928597b395b354b392b3b093b983b07343b1)) = box14881_13_gram40_run0 := by decide +kernel

private def box14881_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram40_run0.bind (run row14881Orientation.signs 4 0x64a996b794a69675))).map Grid.toRows)
private def box14881_13_gram40_run32 : Option (Grid 12) := box14881_13_gram40_run32Rows.map Grid.ofRows
private theorem box14881_13_gram40_run32_eq : (box14881_13_gram40_run0.bind (run row14881Orientation.signs 4 0x64a996b794a69675)) = box14881_13_gram40_run32 := by decide +kernel

private theorem box14881_13_gram40_run : box14881_13_gram38_right.bind (run row14881Orientation.signs 36 0x64a996b794a69675b6536453653264a996b76375b632653232b06375b253659294b092b032b0b29595b375b392b053b896b76397b295928597b395b354b392b3b093b983b07343b1) = box14881_13_gram40_run32 :=
  run_from_eq row14881Orientation.signs 32 4 0x64a996b794a69675b6536453653264a996b76375b632653232b06375b253659294b092b032b0b29595b375b392b053b896b76397b295928597b395b354b392b3b093b983b07343b1 box14881_13_gram40_run0_eq (box14881_13_gram40_run32_eq)

def box14881_13_gram40 : Tree 12 := .close 36 0x64a996b794a69675b6536453653264a996b76375b632653232b06375b253659294b092b032b0b29595b375b392b053b896b76397b295928597b395b354b392b3b093b983b07343b1
private theorem box14881_13_gram40_checked : box14881_13_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram40_run (by decide +kernel)

def box14881_13_gram38 : Tree 12 := .split 2 0x54b151b3 3 11 (-90615579953687) box14881_13_gram39 box14881_13_gram40
private theorem box14881_13_gram38_checked : box14881_13_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram38_run box14881_13_gram38_left_eq box14881_13_gram38_right_eq box14881_13_gram39_checked box14881_13_gram40_checked

def box14881_13_gram34 : Tree 12 := .split 12 0xa753a39897838073a8b975b853b8a59887b395b3b093b983 1 11 (108242619008312) box14881_13_gram35 box14881_13_gram38
private theorem box14881_13_gram34_checked : box14881_13_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram34_run box14881_13_gram34_left_eq box14881_13_gram34_right_eq box14881_13_gram35_checked box14881_13_gram38_checked

private def box14881_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram33_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073))).map Grid.toRows)
private def box14881_13_gram41_run0 : Option (Grid 12) := box14881_13_gram41_run0Rows.map Grid.ofRows
private theorem box14881_13_gram41_run0_eq : (box14881_13_gram33_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073)) = box14881_13_gram41_run0 := by decide +kernel

private theorem box14881_13_gram41_run : box14881_13_gram33_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073) = box14881_13_gram41_run0 :=
  box14881_13_gram41_run0_eq

private def box14881_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram41_run0 0 0 1 11 (108242619008312) false).map Grid.toRows)
private def box14881_13_gram41_left : Option (Grid 12) := box14881_13_gram41_leftRows.map Grid.ofRows
private theorem box14881_13_gram41_left_eq : splitChild? row14881Orientation.signs box14881_13_gram41_run0 0 0 1 11 (108242619008312) false = box14881_13_gram41_left := by decide +kernel

private def box14881_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram41_run0 0 0 1 11 (108242619008312) true).map Grid.toRows)
private def box14881_13_gram41_right : Option (Grid 12) := box14881_13_gram41_rightRows.map Grid.ofRows
private theorem box14881_13_gram41_right_eq : splitChild? row14881Orientation.signs box14881_13_gram41_run0 0 0 1 11 (108242619008312) true = box14881_13_gram41_right := by decide +kernel

private def box14881_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram41_left.bind (run row14881Orientation.signs 3 0x51b851b7b081))).map Grid.toRows)
private def box14881_13_gram42_run0 : Option (Grid 12) := box14881_13_gram42_run0Rows.map Grid.ofRows
private theorem box14881_13_gram42_run0_eq : (box14881_13_gram41_left.bind (run row14881Orientation.signs 3 0x51b851b7b081)) = box14881_13_gram42_run0 := by decide +kernel

private theorem box14881_13_gram42_run : box14881_13_gram41_left.bind (run row14881Orientation.signs 3 0x51b851b7b081) = box14881_13_gram42_run0 :=
  box14881_13_gram42_run0_eq

private def box14881_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram42_run0 0 0 3 11 (-81946012354067) false).map Grid.toRows)
private def box14881_13_gram42_left : Option (Grid 12) := box14881_13_gram42_leftRows.map Grid.ofRows
private theorem box14881_13_gram42_left_eq : splitChild? row14881Orientation.signs box14881_13_gram42_run0 0 0 3 11 (-81946012354067) false = box14881_13_gram42_left := by decide +kernel

private def box14881_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram42_run0 0 0 3 11 (-81946012354067) true).map Grid.toRows)
private def box14881_13_gram42_right : Option (Grid 12) := box14881_13_gram42_rightRows.map Grid.ofRows
private theorem box14881_13_gram42_right_eq : splitChild? row14881Orientation.signs box14881_13_gram42_run0 0 0 3 11 (-81946012354067) true = box14881_13_gram42_right := by decide +kernel

private def box14881_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram42_left.bind (run row14881Orientation.signs 32 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b2536052653294b032b0948063755073b253659254b140b1b08192b032b096b751b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_13_gram43_run0 : Option (Grid 12) := box14881_13_gram43_run0Rows.map Grid.ofRows
private theorem box14881_13_gram43_run0_eq : (box14881_13_gram42_left.bind (run row14881Orientation.signs 32 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b2536052653294b032b0948063755073b253659254b140b1b08192b032b096b751b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b07343b1)) = box14881_13_gram43_run0 := by decide +kernel

private def box14881_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram43_run0.bind (run row14881Orientation.signs 24 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b253))).map Grid.toRows)
private def box14881_13_gram43_run32 : Option (Grid 12) := box14881_13_gram43_run32Rows.map Grid.ofRows
private theorem box14881_13_gram43_run32_eq : (box14881_13_gram43_run0.bind (run row14881Orientation.signs 24 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b253)) = box14881_13_gram43_run32 := by decide +kernel

private theorem box14881_13_gram43_run : box14881_13_gram42_left.bind (run row14881Orientation.signs 56 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b2536052653294b032b0948063755073b253659254b140b1b08192b032b096b751b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b07343b1) = box14881_13_gram43_run32 :=
  run_from_eq row14881Orientation.signs 32 24 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b2536052653294b032b0948063755073b253659254b140b1b08192b032b096b751b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b07343b1 box14881_13_gram43_run0_eq (box14881_13_gram43_run32_eq)

def box14881_13_gram43 : Tree 12 := .close 56 0x64b1b671b6416180864064a996b786b794a6967561b46084b6536453653232b064a996b78695b675967586756375b2536052653294b032b0948063755073b253659254b140b1b08192b032b096b751b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b07343b1
private theorem box14881_13_gram43_checked : box14881_13_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram43_run (by decide +kernel)

private def box14881_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram42_right.bind (run row14881Orientation.signs 1 0xb031))).map Grid.toRows)
private def box14881_13_gram44_run0 : Option (Grid 12) := box14881_13_gram44_run0Rows.map Grid.ofRows
private theorem box14881_13_gram44_run0_eq : (box14881_13_gram42_right.bind (run row14881Orientation.signs 1 0xb031)) = box14881_13_gram44_run0 := by decide +kernel

private theorem box14881_13_gram44_run : box14881_13_gram42_right.bind (run row14881Orientation.signs 1 0xb031) = box14881_13_gram44_run0 :=
  box14881_13_gram44_run0_eq

def box14881_13_gram44 : Tree 12 := .close 1 0xb031
private theorem box14881_13_gram44_checked : box14881_13_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram44_run (by decide +kernel)

def box14881_13_gram42 : Tree 12 := .split 3 0x51b851b7b081 3 11 (-81946012354067) box14881_13_gram43 box14881_13_gram44
private theorem box14881_13_gram42_checked : box14881_13_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram42_run box14881_13_gram42_left_eq box14881_13_gram42_right_eq box14881_13_gram43_checked box14881_13_gram44_checked

private def box14881_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram41_right.bind (run row14881Orientation.signs 3 0x54b151b874b1))).map Grid.toRows)
private def box14881_13_gram45_run0 : Option (Grid 12) := box14881_13_gram45_run0Rows.map Grid.ofRows
private theorem box14881_13_gram45_run0_eq : (box14881_13_gram41_right.bind (run row14881Orientation.signs 3 0x54b151b874b1)) = box14881_13_gram45_run0 := by decide +kernel

private theorem box14881_13_gram45_run : box14881_13_gram41_right.bind (run row14881Orientation.signs 3 0x54b151b874b1) = box14881_13_gram45_run0 :=
  box14881_13_gram45_run0_eq

private def box14881_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram45_run0 0 0 3 11 (-81946012354067) false).map Grid.toRows)
private def box14881_13_gram45_left : Option (Grid 12) := box14881_13_gram45_leftRows.map Grid.ofRows
private theorem box14881_13_gram45_left_eq : splitChild? row14881Orientation.signs box14881_13_gram45_run0 0 0 3 11 (-81946012354067) false = box14881_13_gram45_left := by decide +kernel

private def box14881_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram45_run0 0 0 3 11 (-81946012354067) true).map Grid.toRows)
private def box14881_13_gram45_right : Option (Grid 12) := box14881_13_gram45_rightRows.map Grid.ofRows
private theorem box14881_13_gram45_right_eq : splitChild? row14881Orientation.signs box14881_13_gram45_run0 0 0 3 11 (-81946012354067) true = box14881_13_gram45_right := by decide +kernel

private def box14881_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram45_left.bind (run row14881Orientation.signs 32 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375b253659294b092b032b0948096b7b675b2536592408192b032b06397b29595b375b354b39783807392b053b896b7b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_13_gram46_run0 : Option (Grid 12) := box14881_13_gram46_run0Rows.map Grid.ofRows
private theorem box14881_13_gram46_run0_eq : (box14881_13_gram45_left.bind (run row14881Orientation.signs 32 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375b253659294b092b032b0948096b7b675b2536592408192b032b06397b29595b375b354b39783807392b053b896b7b295928587b395b392b3b093b983b07343b1)) = box14881_13_gram46_run0 := by decide +kernel

private def box14881_13_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram46_run0.bind (run row14881Orientation.signs 17 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375))).map Grid.toRows)
private def box14881_13_gram46_run32 : Option (Grid 12) := box14881_13_gram46_run32Rows.map Grid.ofRows
private theorem box14881_13_gram46_run32_eq : (box14881_13_gram46_run0.bind (run row14881Orientation.signs 17 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375)) = box14881_13_gram46_run32 := by decide +kernel

private theorem box14881_13_gram46_run : box14881_13_gram45_left.bind (run row14881Orientation.signs 49 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375b253659294b092b032b0948096b7b675b2536592408192b032b06397b29595b375b354b39783807392b053b896b7b295928587b395b392b3b093b983b07343b1) = box14881_13_gram46_run32 :=
  run_from_eq row14881Orientation.signs 32 17 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375b253659294b092b032b0948096b7b675b2536592408192b032b06397b29595b375b354b39783807392b053b896b7b295928587b395b392b3b093b983b07343b1 box14881_13_gram46_run0_eq (box14881_13_gram46_run32_eq)

def box14881_13_gram46 : Tree 12 := .close 49 0x431043b940b994a66453653264a996b76375b653653232b06375b253653232b06375b253659294b092b032b0948096b7b675b2536592408192b032b06397b29595b375b354b39783807392b053b896b7b295928587b395b392b3b093b983b07343b1
private theorem box14881_13_gram46_checked : box14881_13_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram46_run (by decide +kernel)

private def box14881_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram45_right.bind (run row14881Orientation.signs 32 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0b25394b042b032b0948096b7b295b67565926052b081408192b06397b29595b375b3978380735073748192b053b896b7b295928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_13_gram47_run0 : Option (Grid 12) := box14881_13_gram47_run0Rows.map Grid.ofRows
private theorem box14881_13_gram47_run0_eq : (box14881_13_gram45_right.bind (run row14881Orientation.signs 32 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0b25394b042b032b0948096b7b295b67565926052b081408192b06397b29595b375b3978380735073748192b053b896b7b295928597b387b395b392b3b983b073)) = box14881_13_gram47_run0 := by decide +kernel

private def box14881_13_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram47_run0.bind (run row14881Orientation.signs 32 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0))).map Grid.toRows)
private def box14881_13_gram47_run32 : Option (Grid 12) := box14881_13_gram47_run32Rows.map Grid.ofRows
private theorem box14881_13_gram47_run32_eq : (box14881_13_gram47_run0.bind (run row14881Orientation.signs 32 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0)) = box14881_13_gram47_run32 := by decide +kernel

private def box14881_13_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram47_run32.bind (run row14881Orientation.signs 28 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a66375))).map Grid.toRows)
private def box14881_13_gram47_run64 : Option (Grid 12) := box14881_13_gram47_run64Rows.map Grid.ofRows
private theorem box14881_13_gram47_run64_eq : (box14881_13_gram47_run32.bind (run row14881Orientation.signs 28 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a66375)) = box14881_13_gram47_run64 := by decide +kernel

private theorem box14881_13_gram47_run : box14881_13_gram45_right.bind (run row14881Orientation.signs 92 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0b25394b042b032b0948096b7b295b67565926052b081408192b06397b29595b375b3978380735073748192b053b896b7b295928597b387b395b392b3b983b073) = box14881_13_gram47_run64 :=
  run_from_eq row14881Orientation.signs 32 60 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0b25394b042b032b0948096b7b295b67565926052b081408192b06397b29595b375b3978380735073748192b053b896b7b295928597b387b395b392b3b983b073 box14881_13_gram47_run0_eq (run_from_eq row14881Orientation.signs 32 28 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0 box14881_13_gram47_run32_eq (box14881_13_gram47_run64_eq))

private def box14881_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram47_run64 0 0 1 11 (111880177317312) false).map Grid.toRows)
private def box14881_13_gram47_left : Option (Grid 12) := box14881_13_gram47_leftRows.map Grid.ofRows
private theorem box14881_13_gram47_left_eq : splitChild? row14881Orientation.signs box14881_13_gram47_run64 0 0 1 11 (111880177317312) false = box14881_13_gram47_left := by decide +kernel

private def box14881_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram47_run64 0 0 1 11 (111880177317312) true).map Grid.toRows)
private def box14881_13_gram47_right : Option (Grid 12) := box14881_13_gram47_rightRows.map Grid.ofRows
private theorem box14881_13_gram47_right_eq : splitChild? row14881Orientation.signs box14881_13_gram47_run64 0 0 1 11 (111880177317312) true = box14881_13_gram47_right := by decide +kernel

private def box14881_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram47_left.bind (run row14881Orientation.signs 27 0x64b1b671b641618064a996b786b794a6b67561b4b65364536532608194b032b064a994a661b454b394b164b154b143b140b1b0816180))).map Grid.toRows)
private def box14881_13_gram48_run0 : Option (Grid 12) := box14881_13_gram48_run0Rows.map Grid.ofRows
private theorem box14881_13_gram48_run0_eq : (box14881_13_gram47_left.bind (run row14881Orientation.signs 27 0x64b1b671b641618064a996b786b794a6b67561b4b65364536532608194b032b064a994a661b454b394b164b154b143b140b1b0816180)) = box14881_13_gram48_run0 := by decide +kernel

private theorem box14881_13_gram48_run : box14881_13_gram47_left.bind (run row14881Orientation.signs 27 0x64b1b671b641618064a996b786b794a6b67561b4b65364536532608194b032b064a994a661b454b394b164b154b143b140b1b0816180) = box14881_13_gram48_run0 :=
  box14881_13_gram48_run0_eq

def box14881_13_gram48 : Tree 12 := .close 27 0x64b1b671b641618064a996b786b794a6b67561b4b65364536532608194b032b064a994a661b454b394b164b154b143b140b1b0816180
private theorem box14881_13_gram48_checked : box14881_13_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram48_run (by decide +kernel)

private def box14881_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram47_right.bind (run row14881Orientation.signs 25 0x64a996b794a696a4b653645394b26342653242b12130321064a996b794a621b454b34263b653653264b143b192b061802130))).map Grid.toRows)
private def box14881_13_gram49_run0 : Option (Grid 12) := box14881_13_gram49_run0Rows.map Grid.ofRows
private theorem box14881_13_gram49_run0_eq : (box14881_13_gram47_right.bind (run row14881Orientation.signs 25 0x64a996b794a696a4b653645394b26342653242b12130321064a996b794a621b454b34263b653653264b143b192b061802130)) = box14881_13_gram49_run0 := by decide +kernel

private theorem box14881_13_gram49_run : box14881_13_gram47_right.bind (run row14881Orientation.signs 25 0x64a996b794a696a4b653645394b26342653242b12130321064a996b794a621b454b34263b653653264b143b192b061802130) = box14881_13_gram49_run0 :=
  box14881_13_gram49_run0_eq

def box14881_13_gram49 : Tree 12 := .close 25 0x64a996b794a696a4b653645394b26342653242b12130321064a996b794a621b454b34263b653653264b143b192b061802130
private theorem box14881_13_gram49_checked : box14881_13_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram49_run (by decide +kernel)

def box14881_13_gram47 : Tree 12 := .split 92 0x64a996b794a64276637561b4b653653264b16081618072b964a996b786b794a6637561b46084b653653232b0648064a996b786b794a663756084b653b253653232b0648064a996b786b763756084b653b253653232b064a996b786b76375b653b25365326375653232b06375b253653232b06375659292b0b25394b042b032b0948096b7b295b67565926052b081408192b06397b29595b375b3978380735073748192b053b896b7b295928597b387b395b392b3b983b073 1 11 (111880177317312) box14881_13_gram48 box14881_13_gram49
private theorem box14881_13_gram47_checked : box14881_13_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram47_run box14881_13_gram47_left_eq box14881_13_gram47_right_eq box14881_13_gram48_checked box14881_13_gram49_checked

def box14881_13_gram45 : Tree 12 := .split 3 0x54b151b874b1 3 11 (-81946012354067) box14881_13_gram46 box14881_13_gram47
private theorem box14881_13_gram45_checked : box14881_13_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram45_run box14881_13_gram45_left_eq box14881_13_gram45_right_eq box14881_13_gram46_checked box14881_13_gram47_checked

def box14881_13_gram41 : Tree 12 := .split 4 0x53b8b093b983b073 1 11 (108242619008312) box14881_13_gram42 box14881_13_gram45
private theorem box14881_13_gram41_checked : box14881_13_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram41_run box14881_13_gram41_left_eq box14881_13_gram41_right_eq box14881_13_gram42_checked box14881_13_gram45_checked

def box14881_13_gram33 : Tree 12 := .split 0 0x0 3 11 (-86280796153877) box14881_13_gram34 box14881_13_gram41
private theorem box14881_13_gram33_checked : box14881_13_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram33_run box14881_13_gram33_left_eq box14881_13_gram33_right_eq box14881_13_gram34_checked box14881_13_gram41_checked

private def box14881_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram32_right.bind (run row14881Orientation.signs 1 0xb041))).map Grid.toRows)
private def box14881_13_gram50_run0 : Option (Grid 12) := box14881_13_gram50_run0Rows.map Grid.ofRows
private theorem box14881_13_gram50_run0_eq : (box14881_13_gram32_right.bind (run row14881Orientation.signs 1 0xb041)) = box14881_13_gram50_run0 := by decide +kernel

private theorem box14881_13_gram50_run : box14881_13_gram32_right.bind (run row14881Orientation.signs 1 0xb041) = box14881_13_gram50_run0 :=
  box14881_13_gram50_run0_eq

private def box14881_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram50_run0 0 0 3 11 (-86280796153877) false).map Grid.toRows)
private def box14881_13_gram50_left : Option (Grid 12) := box14881_13_gram50_leftRows.map Grid.ofRows
private theorem box14881_13_gram50_left_eq : splitChild? row14881Orientation.signs box14881_13_gram50_run0 0 0 3 11 (-86280796153877) false = box14881_13_gram50_left := by decide +kernel

private def box14881_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram50_run0 0 0 3 11 (-86280796153877) true).map Grid.toRows)
private def box14881_13_gram50_right : Option (Grid 12) := box14881_13_gram50_rightRows.map Grid.ofRows
private theorem box14881_13_gram50_right_eq : splitChild? row14881Orientation.signs box14881_13_gram50_run0 0 0 3 11 (-86280796153877) true = box14881_13_gram50_right := by decide +kernel

private def box14881_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram50_left.bind (run row14881Orientation.signs 32 0x42a992b772a6a276a795a295b25372534253a543a59292b042b032b0a39495b375b354b392b39783b253925394b032b0321053b887b321b3b98343b140b1b031))).map Grid.toRows)
private def box14881_13_gram51_run0 : Option (Grid 12) := box14881_13_gram51_run0Rows.map Grid.ofRows
private theorem box14881_13_gram51_run0_eq : (box14881_13_gram50_left.bind (run row14881Orientation.signs 32 0x42a992b772a6a276a795a295b25372534253a543a59292b042b032b0a39495b375b354b392b39783b253925394b032b0321053b887b321b3b98343b140b1b031)) = box14881_13_gram51_run0 := by decide +kernel

private theorem box14881_13_gram51_run : box14881_13_gram50_left.bind (run row14881Orientation.signs 32 0x42a992b772a6a276a795a295b25372534253a543a59292b042b032b0a39495b375b354b392b39783b253925394b032b0321053b887b321b3b98343b140b1b031) = box14881_13_gram51_run0 :=
  box14881_13_gram51_run0_eq

def box14881_13_gram51 : Tree 12 := .close 32 0x42a992b772a6a276a795a295b25372534253a543a59292b042b032b0a39495b375b354b392b39783b253925394b032b0321053b887b321b3b98343b140b1b031
private theorem box14881_13_gram51_checked : box14881_13_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram51_run (by decide +kernel)

private def box14881_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram50_right.bind (run row14881Orientation.signs 9 0x95b375b394b053b8928592b351b3b093b983))).map Grid.toRows)
private def box14881_13_gram52_run0 : Option (Grid 12) := box14881_13_gram52_run0Rows.map Grid.ofRows
private theorem box14881_13_gram52_run0_eq : (box14881_13_gram50_right.bind (run row14881Orientation.signs 9 0x95b375b394b053b8928592b351b3b093b983)) = box14881_13_gram52_run0 := by decide +kernel

private theorem box14881_13_gram52_run : box14881_13_gram50_right.bind (run row14881Orientation.signs 9 0x95b375b394b053b8928592b351b3b093b983) = box14881_13_gram52_run0 :=
  box14881_13_gram52_run0_eq

private def box14881_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram52_run0 0 0 1 11 (122792852244314) false).map Grid.toRows)
private def box14881_13_gram52_left : Option (Grid 12) := box14881_13_gram52_leftRows.map Grid.ofRows
private theorem box14881_13_gram52_left_eq : splitChild? row14881Orientation.signs box14881_13_gram52_run0 0 0 1 11 (122792852244314) false = box14881_13_gram52_left := by decide +kernel

private def box14881_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram52_run0 0 0 1 11 (122792852244314) true).map Grid.toRows)
private def box14881_13_gram52_right : Option (Grid 12) := box14881_13_gram52_rightRows.map Grid.ofRows
private theorem box14881_13_gram52_right_eq : splitChild? row14881Orientation.signs box14881_13_gram52_run0 0 0 1 11 (122792852244314) true = box14881_13_gram52_right := by decide +kernel

private def box14881_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram52_left.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box14881_13_gram53_run0 : Option (Grid 12) := box14881_13_gram53_run0Rows.map Grid.ofRows
private theorem box14881_13_gram53_run0_eq : (box14881_13_gram52_left.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_13_gram53_run0 := by decide +kernel

private theorem box14881_13_gram53_run : box14881_13_gram52_left.bind (run row14881Orientation.signs 1 0x54b1) = box14881_13_gram53_run0 :=
  box14881_13_gram53_run0_eq

private def box14881_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram53_run0 0 0 3 11 (-81946012354067) false).map Grid.toRows)
private def box14881_13_gram53_left : Option (Grid 12) := box14881_13_gram53_leftRows.map Grid.ofRows
private theorem box14881_13_gram53_left_eq : splitChild? row14881Orientation.signs box14881_13_gram53_run0 0 0 3 11 (-81946012354067) false = box14881_13_gram53_left := by decide +kernel

private def box14881_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram53_run0 0 0 3 11 (-81946012354067) true).map Grid.toRows)
private def box14881_13_gram53_right : Option (Grid 12) := box14881_13_gram53_rightRows.map Grid.ofRows
private theorem box14881_13_gram53_right_eq : splitChild? row14881Orientation.signs box14881_13_gram53_run0 0 0 3 11 (-81946012354067) true = box14881_13_gram53_right := by decide +kernel

private def box14881_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram53_left.bind (run row14881Orientation.signs 32 0x957696a46453653232b064a996b7b67596756375b253653232b06375b253659292b032b094b76397b29595b375b374b39783745392b053b896b7b295928597b387b395b354b392b3b98343b1b031))).map Grid.toRows)
private def box14881_13_gram54_run0 : Option (Grid 12) := box14881_13_gram54_run0Rows.map Grid.ofRows
private theorem box14881_13_gram54_run0_eq : (box14881_13_gram53_left.bind (run row14881Orientation.signs 32 0x957696a46453653232b064a996b7b67596756375b253653232b06375b253659292b032b094b76397b29595b375b374b39783745392b053b896b7b295928597b387b395b354b392b3b98343b1b031)) = box14881_13_gram54_run0 := by decide +kernel

private def box14881_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram54_run0.bind (run row14881Orientation.signs 7 0x957696a46453653232b064a996b7))).map Grid.toRows)
private def box14881_13_gram54_run32 : Option (Grid 12) := box14881_13_gram54_run32Rows.map Grid.ofRows
private theorem box14881_13_gram54_run32_eq : (box14881_13_gram54_run0.bind (run row14881Orientation.signs 7 0x957696a46453653232b064a996b7)) = box14881_13_gram54_run32 := by decide +kernel

private theorem box14881_13_gram54_run : box14881_13_gram53_left.bind (run row14881Orientation.signs 39 0x957696a46453653232b064a996b7b67596756375b253653232b06375b253659292b032b094b76397b29595b375b374b39783745392b053b896b7b295928597b387b395b354b392b3b98343b1b031) = box14881_13_gram54_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x957696a46453653232b064a996b7b67596756375b253653232b06375b253659292b032b094b76397b29595b375b374b39783745392b053b896b7b295928597b387b395b354b392b3b98343b1b031 box14881_13_gram54_run0_eq (box14881_13_gram54_run32_eq)

def box14881_13_gram54 : Tree 12 := .close 39 0x957696a46453653232b064a996b7b67596756375b253653232b06375b253659292b032b094b76397b29595b375b374b39783745392b053b896b7b295928597b387b395b354b392b3b98343b1b031
private theorem box14881_13_gram54_checked : box14881_13_gram54.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram54_run (by decide +kernel)

private def box14881_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram53_right.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375659292b0b25332b0948096b7b295605292b042b0b295b67595b375b354b397836573507392b053b86397b295928597b387b395b394b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_13_gram55_run0 : Option (Grid 12) := box14881_13_gram55_run0Rows.map Grid.ofRows
private theorem box14881_13_gram55_run0_eq : (box14881_13_gram53_right.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375659292b0b25332b0948096b7b295605292b042b0b295b67595b375b354b397836573507392b053b86397b295928597b387b395b394b392b3b093b983b07343b1)) = box14881_13_gram55_run0 := by decide +kernel

private def box14881_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram55_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375))).map Grid.toRows)
private def box14881_13_gram55_run32 : Option (Grid 12) := box14881_13_gram55_run32Rows.map Grid.ofRows
private theorem box14881_13_gram55_run32_eq : (box14881_13_gram55_run0.bind (run row14881Orientation.signs 32 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375)) = box14881_13_gram55_run32 := by decide +kernel

private def box14881_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram55_run32.bind (run row14881Orientation.signs 9 0x64a996b794a66375b6536453653264a996b7))).map Grid.toRows)
private def box14881_13_gram55_run64 : Option (Grid 12) := box14881_13_gram55_run64Rows.map Grid.ofRows
private theorem box14881_13_gram55_run64_eq : (box14881_13_gram55_run32.bind (run row14881Orientation.signs 9 0x64a996b794a66375b6536453653264a996b7)) = box14881_13_gram55_run64 := by decide +kernel

private theorem box14881_13_gram55_run : box14881_13_gram53_right.bind (run row14881Orientation.signs 73 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375659292b0b25332b0948096b7b295605292b042b0b295b67595b375b354b397836573507392b053b86397b295928597b387b395b394b392b3b093b983b07343b1) = box14881_13_gram55_run64 :=
  run_from_eq row14881Orientation.signs 32 41 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375659292b0b25332b0948096b7b295605292b042b0b295b67595b375b354b397836573507392b053b86397b295928597b387b395b394b392b3b093b983b07343b1 box14881_13_gram55_run0_eq (run_from_eq row14881Orientation.signs 32 9 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375 box14881_13_gram55_run32_eq (box14881_13_gram55_run64_eq))

private def box14881_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram55_run64 0 0 1 11 (119155293935313) false).map Grid.toRows)
private def box14881_13_gram55_left : Option (Grid 12) := box14881_13_gram55_leftRows.map Grid.ofRows
private theorem box14881_13_gram55_left_eq : splitChild? row14881Orientation.signs box14881_13_gram55_run64 0 0 1 11 (119155293935313) false = box14881_13_gram55_left := by decide +kernel

private def box14881_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram55_run64 0 0 1 11 (119155293935313) true).map Grid.toRows)
private def box14881_13_gram55_right : Option (Grid 12) := box14881_13_gram55_rightRows.map Grid.ofRows
private theorem box14881_13_gram55_right_eq : splitChild? row14881Orientation.signs box14881_13_gram55_run64 0 0 1 11 (119155293935313) true = box14881_13_gram55_right := by decide +kernel

private def box14881_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram55_left.bind (run row14881Orientation.signs 32 0x206442636453406263426042653242b1608140312130321043b964a996b786b794a6427661b421b496a44263b65374536453653264a996b794a64276637594b354b3b6536453653274b143b12130))).map Grid.toRows)
private def box14881_13_gram56_run0 : Option (Grid 12) := box14881_13_gram56_run0Rows.map Grid.ofRows
private theorem box14881_13_gram56_run0_eq : (box14881_13_gram55_left.bind (run row14881Orientation.signs 32 0x206442636453406263426042653242b1608140312130321043b964a996b786b794a6427661b421b496a44263b65374536453653264a996b794a64276637594b354b3b6536453653274b143b12130)) = box14881_13_gram56_run0 := by decide +kernel

private def box14881_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram56_run0.bind (run row14881Orientation.signs 7 0x2064426364534062634260426532))).map Grid.toRows)
private def box14881_13_gram56_run32 : Option (Grid 12) := box14881_13_gram56_run32Rows.map Grid.ofRows
private theorem box14881_13_gram56_run32_eq : (box14881_13_gram56_run0.bind (run row14881Orientation.signs 7 0x2064426364534062634260426532)) = box14881_13_gram56_run32 := by decide +kernel

private theorem box14881_13_gram56_run : box14881_13_gram55_left.bind (run row14881Orientation.signs 39 0x206442636453406263426042653242b1608140312130321043b964a996b786b794a6427661b421b496a44263b65374536453653264a996b794a64276637594b354b3b6536453653274b143b12130) = box14881_13_gram56_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x206442636453406263426042653242b1608140312130321043b964a996b786b794a6427661b421b496a44263b65374536453653264a996b794a64276637594b354b3b6536453653274b143b12130 box14881_13_gram56_run0_eq (box14881_13_gram56_run32_eq)

def box14881_13_gram56 : Tree 12 := .close 39 0x206442636453406263426042653242b1608140312130321043b964a996b786b794a6427661b421b496a44263b65374536453653264a996b794a64276637594b354b3b6536453653274b143b12130
private theorem box14881_13_gram56_checked : box14881_13_gram56.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box14881_13_gram56_run (by decide +kernel)

private def box14881_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram55_right.bind (run row14881Orientation.signs 9 0x431043b940b994a696a494b3645343b1b031))).map Grid.toRows)
private def box14881_13_gram57_run0 : Option (Grid 12) := box14881_13_gram57_run0Rows.map Grid.ofRows
private theorem box14881_13_gram57_run0_eq : (box14881_13_gram55_right.bind (run row14881Orientation.signs 9 0x431043b940b994a696a494b3645343b1b031)) = box14881_13_gram57_run0 := by decide +kernel

private theorem box14881_13_gram57_run : box14881_13_gram55_right.bind (run row14881Orientation.signs 9 0x431043b940b994a696a494b3645343b1b031) = box14881_13_gram57_run0 :=
  box14881_13_gram57_run0_eq

def box14881_13_gram57 : Tree 12 := .close 9 0x431043b940b994a696a494b3645343b1b031
private theorem box14881_13_gram57_checked : box14881_13_gram57.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram57_run (by decide +kernel)

def box14881_13_gram55 : Tree 12 := .split 73 0x64a996b794a66375b6536453653264a996b794a66375b6536453653232b064a996b794a66375b6536453b253653232b064a996b76375b653b253653232b06375b2536532637565326375653232b072956375659292b0b25332b0948096b7b295605292b042b0b295b67595b375b354b397836573507392b053b86397b295928597b387b395b394b392b3b093b983b07343b1 1 11 (119155293935313) box14881_13_gram56 box14881_13_gram57
private theorem box14881_13_gram55_checked : box14881_13_gram55.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram55_run box14881_13_gram55_left_eq box14881_13_gram55_right_eq box14881_13_gram56_checked box14881_13_gram57_checked

def box14881_13_gram53 : Tree 12 := .split 1 0x54b1 3 11 (-81946012354067) box14881_13_gram54 box14881_13_gram55
private theorem box14881_13_gram53_checked : box14881_13_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram53_run box14881_13_gram53_left_eq box14881_13_gram53_right_eq box14881_13_gram54_checked box14881_13_gram55_checked

private def box14881_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram52_right.bind (run row14881Orientation.signs 28 0xb24121b042a992b772a6a276a795a295b2537253a543a59292b032b0a395a29592b3b253a54332b0b295a39494b092b054b343b140b1b031))).map Grid.toRows)
private def box14881_13_gram58_run0 : Option (Grid 12) := box14881_13_gram58_run0Rows.map Grid.ofRows
private theorem box14881_13_gram58_run0_eq : (box14881_13_gram52_right.bind (run row14881Orientation.signs 28 0xb24121b042a992b772a6a276a795a295b2537253a543a59292b032b0a395a29592b3b253a54332b0b295a39494b092b054b343b140b1b031)) = box14881_13_gram58_run0 := by decide +kernel

private theorem box14881_13_gram58_run : box14881_13_gram52_right.bind (run row14881Orientation.signs 28 0xb24121b042a992b772a6a276a795a295b2537253a543a59292b032b0a395a29592b3b253a54332b0b295a39494b092b054b343b140b1b031) = box14881_13_gram58_run0 :=
  box14881_13_gram58_run0_eq

def box14881_13_gram58 : Tree 12 := .close 28 0xb24121b042a992b772a6a276a795a295b2537253a543a59292b032b0a395a29592b3b253a54332b0b295a39494b092b054b343b140b1b031
private theorem box14881_13_gram58_checked : box14881_13_gram58.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box14881_13_gram58_run (by decide +kernel)

def box14881_13_gram52 : Tree 12 := .split 9 0x95b375b394b053b8928592b351b3b093b983 1 11 (122792852244314) box14881_13_gram53 box14881_13_gram58
private theorem box14881_13_gram52_checked : box14881_13_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram52_run box14881_13_gram52_left_eq box14881_13_gram52_right_eq box14881_13_gram53_checked box14881_13_gram58_checked

def box14881_13_gram50 : Tree 12 := .split 1 0xb041 3 11 (-86280796153877) box14881_13_gram51 box14881_13_gram52
private theorem box14881_13_gram50_checked : box14881_13_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box14881_13_gram50_run box14881_13_gram50_left_eq box14881_13_gram50_right_eq box14881_13_gram51_checked box14881_13_gram52_checked

def box14881_13_gram32 : Tree 12 := .split 2 0xa59895b3 1 11 (115517735626313) box14881_13_gram33 box14881_13_gram50
theorem box14881_13_gram32_checked : box14881_13_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box14881_13_gram32_run box14881_13_gram32_left_eq box14881_13_gram32_right_eq box14881_13_gram33_checked box14881_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
