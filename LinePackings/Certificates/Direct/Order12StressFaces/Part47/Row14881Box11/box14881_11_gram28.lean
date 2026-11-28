module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box11.Bounds

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_11_gram28_run : box14881_11_gram27_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram27_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram27_left

private def box14881_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram27_left 0 0 1 11 (116513794686802) false).map Grid.toRows)
private def box14881_11_gram28_left : Option (Grid 12) := box14881_11_gram28_leftRows.map Grid.ofRows
private theorem box14881_11_gram28_left_eq : splitChild? row14881Orientation.signs box14881_11_gram27_left 0 0 1 11 (116513794686802) false = box14881_11_gram28_left := by decide +kernel

private def box14881_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram27_left 0 0 1 11 (116513794686802) true).map Grid.toRows)
private def box14881_11_gram28_right : Option (Grid 12) := box14881_11_gram28_rightRows.map Grid.ofRows
private theorem box14881_11_gram28_right_eq : splitChild? row14881Orientation.signs box14881_11_gram27_left 0 0 1 11 (116513794686802) true = box14881_11_gram28_right := by decide +kernel

private theorem box14881_11_gram29_run : box14881_11_gram28_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram28_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram28_left

private def box14881_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram28_left 0 0 3 11 (-84624087338315) false).map Grid.toRows)
private def box14881_11_gram29_left : Option (Grid 12) := box14881_11_gram29_leftRows.map Grid.ofRows
private theorem box14881_11_gram29_left_eq : splitChild? row14881Orientation.signs box14881_11_gram28_left 0 0 3 11 (-84624087338315) false = box14881_11_gram29_left := by decide +kernel

private def box14881_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram28_left 0 0 3 11 (-84624087338315) true).map Grid.toRows)
private def box14881_11_gram29_right : Option (Grid 12) := box14881_11_gram29_rightRows.map Grid.ofRows
private theorem box14881_11_gram29_right_eq : splitChild? row14881Orientation.signs box14881_11_gram28_left 0 0 3 11 (-84624087338315) true = box14881_11_gram29_right := by decide +kernel

private def box14881_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram29_left.bind (run row14881Orientation.signs 3 0x53b8b093b983))).map Grid.toRows)
private def box14881_11_gram30_run0 : Option (Grid 12) := box14881_11_gram30_run0Rows.map Grid.ofRows
private theorem box14881_11_gram30_run0_eq : (box14881_11_gram29_left.bind (run row14881Orientation.signs 3 0x53b8b093b983)) = box14881_11_gram30_run0 := by decide +kernel

private theorem box14881_11_gram30_run : box14881_11_gram29_left.bind (run row14881Orientation.signs 3 0x53b8b093b983) = box14881_11_gram30_run0 :=
  box14881_11_gram30_run0_eq

private def box14881_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram30_run0 0 0 1 11 (108907682802453) false).map Grid.toRows)
private def box14881_11_gram30_left : Option (Grid 12) := box14881_11_gram30_leftRows.map Grid.ofRows
private theorem box14881_11_gram30_left_eq : splitChild? row14881Orientation.signs box14881_11_gram30_run0 0 0 1 11 (108907682802453) false = box14881_11_gram30_left := by decide +kernel

private def box14881_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram30_run0 0 0 1 11 (108907682802453) true).map Grid.toRows)
private def box14881_11_gram30_right : Option (Grid 12) := box14881_11_gram30_rightRows.map Grid.ofRows
private theorem box14881_11_gram30_right_eq : splitChild? row14881Orientation.signs box14881_11_gram30_run0 0 0 1 11 (108907682802453) true = box14881_11_gram30_right := by decide +kernel

private def box14881_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram30_left.bind (run row14881Orientation.signs 2 0x43b1b081))).map Grid.toRows)
private def box14881_11_gram31_run0 : Option (Grid 12) := box14881_11_gram31_run0Rows.map Grid.ofRows
private theorem box14881_11_gram31_run0_eq : (box14881_11_gram30_left.bind (run row14881Orientation.signs 2 0x43b1b081)) = box14881_11_gram31_run0 := by decide +kernel

private theorem box14881_11_gram31_run : box14881_11_gram30_left.bind (run row14881Orientation.signs 2 0x43b1b081) = box14881_11_gram31_run0 :=
  box14881_11_gram31_run0_eq

private def box14881_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram31_run0 0 0 3 11 (-89010244736281) false).map Grid.toRows)
private def box14881_11_gram31_left : Option (Grid 12) := box14881_11_gram31_leftRows.map Grid.ofRows
private theorem box14881_11_gram31_left_eq : splitChild? row14881Orientation.signs box14881_11_gram31_run0 0 0 3 11 (-89010244736281) false = box14881_11_gram31_left := by decide +kernel

private def box14881_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram31_run0 0 0 3 11 (-89010244736281) true).map Grid.toRows)
private def box14881_11_gram31_right : Option (Grid 12) := box14881_11_gram31_rightRows.map Grid.ofRows
private theorem box14881_11_gram31_right_eq : splitChild? row14881Orientation.signs box14881_11_gram31_run0 0 0 3 11 (-89010244736281) true = box14881_11_gram31_right := by decide +kernel

private def box14881_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram31_left.bind (run row14881Orientation.signs 32 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173b25365926152b05294b092b042b032b09480218082b5b29595b375b3519397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_11_gram32_run0 : Option (Grid 12) := box14881_11_gram32_run0Rows.map Grid.ofRows
private theorem box14881_11_gram32_run0_eq : (box14881_11_gram31_left.bind (run row14881Orientation.signs 32 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173b25365926152b05294b092b042b032b09480218082b5b29595b375b3519397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1)) = box14881_11_gram32_run0 := by decide +kernel

private def box14881_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram32_run0.bind (run row14881Orientation.signs 20 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173))).map Grid.toRows)
private def box14881_11_gram32_run32 : Option (Grid 12) := box14881_11_gram32_run32Rows.map Grid.ofRows
private theorem box14881_11_gram32_run32_eq : (box14881_11_gram32_run0.bind (run row14881Orientation.signs 20 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173)) = box14881_11_gram32_run32 := by decide +kernel

private theorem box14881_11_gram32_run : box14881_11_gram31_left.bind (run row14881Orientation.signs 52 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173b25365926152b05294b092b042b032b09480218082b5b29595b375b3519397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1) = box14881_11_gram32_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173b25365926152b05294b092b042b032b09480218082b5b29595b375b3519397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1 box14881_11_gram32_run0_eq (box14881_11_gram32_run32_eq)

def box14881_11_gram32 : Tree 12 := .close 52 0x2176617561b4b6536453725354b2653232b0218064a932b896b782b5b67596756375819351939173b25365926152b05294b092b042b032b09480218082b5b29595b375b3519397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b07343b1
private theorem box14881_11_gram32_checked : box14881_11_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram32_run (by decide +kernel)

private def box14881_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram31_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b6536453653254b194b032b064a951b89675637590b3819351939173b2536592b052b08194b092b032b0b29595b375b397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b073))).map Grid.toRows)
private def box14881_11_gram33_run0 : Option (Grid 12) := box14881_11_gram33_run0Rows.map Grid.ofRows
private theorem box14881_11_gram33_run0_eq : (box14881_11_gram31_right.bind (run row14881Orientation.signs 32 0x64a996b794a6b6759675b6536453653254b194b032b064a951b89675637590b3819351939173b2536592b052b08194b092b032b0b29595b375b397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b073)) = box14881_11_gram33_run0 := by decide +kernel

private def box14881_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram33_run0.bind (run row14881Orientation.signs 13 0x64a996b794a6b6759675b6536453653254b194b032b064a951b8))).map Grid.toRows)
private def box14881_11_gram33_run32 : Option (Grid 12) := box14881_11_gram33_run32Rows.map Grid.ofRows
private theorem box14881_11_gram33_run32_eq : (box14881_11_gram33_run0.bind (run row14881Orientation.signs 13 0x64a996b794a6b6759675b6536453653254b194b032b064a951b8)) = box14881_11_gram33_run32 := by decide +kernel

private theorem box14881_11_gram33_run : box14881_11_gram31_right.bind (run row14881Orientation.signs 45 0x64a996b794a6b6759675b6536453653254b194b032b064a951b89675637590b3819351939173b2536592b052b08194b092b032b0b29595b375b397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b073) = box14881_11_gram33_run32 :=
  run_from_eq row14881Orientation.signs 32 13 0x64a996b794a6b6759675b6536453653254b194b032b064a951b89675637590b3819351939173b2536592b052b08194b092b032b0b29595b375b397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b073 box14881_11_gram33_run0_eq (box14881_11_gram33_run32_eq)

def box14881_11_gram33 : Tree 12 := .close 45 0x64a996b794a6b6759675b6536453653254b194b032b064a951b89675637590b3819351939173b2536592b052b08194b092b032b0b29595b375b397838073507340b192b075b853b896b7b295928597b387b395b392b3b983b073
private theorem box14881_11_gram33_checked : box14881_11_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram33_run (by decide +kernel)

def box14881_11_gram31 : Tree 12 := .split 2 0x43b1b081 3 11 (-89010244736281) box14881_11_gram32 box14881_11_gram33
private theorem box14881_11_gram31_checked : box14881_11_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram31_run box14881_11_gram31_left_eq box14881_11_gram31_right_eq box14881_11_gram32_checked box14881_11_gram33_checked

private def box14881_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram30_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_11_gram34_run0 : Option (Grid 12) := box14881_11_gram34_run0Rows.map Grid.ofRows
private theorem box14881_11_gram34_run0_eq : (box14881_11_gram30_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_11_gram34_run0 := by decide +kernel

private theorem box14881_11_gram34_run : box14881_11_gram30_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_11_gram34_run0 :=
  box14881_11_gram34_run0_eq

private def box14881_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram34_run0 0 0 3 11 (-89010244736281) false).map Grid.toRows)
private def box14881_11_gram34_left : Option (Grid 12) := box14881_11_gram34_leftRows.map Grid.ofRows
private theorem box14881_11_gram34_left_eq : splitChild? row14881Orientation.signs box14881_11_gram34_run0 0 0 3 11 (-89010244736281) false = box14881_11_gram34_left := by decide +kernel

private def box14881_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram34_run0 0 0 3 11 (-89010244736281) true).map Grid.toRows)
private def box14881_11_gram34_right : Option (Grid 12) := box14881_11_gram34_rightRows.map Grid.ofRows
private theorem box14881_11_gram34_right_eq : splitChild? row14881Orientation.signs box14881_11_gram34_run0 0 0 3 11 (-89010244736281) true = box14881_11_gram34_right := by decide +kernel

private def box14881_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram34_left.bind (run row14881Orientation.signs 32 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b2536592b05274b192b032b096b7b295b67595b375b381939783b083657380735073745392b075b853b8b295928587b395b374b354b392b391b3b093b983b07343b1))).map Grid.toRows)
private def box14881_11_gram35_run0 : Option (Grid 12) := box14881_11_gram35_run0Rows.map Grid.ofRows
private theorem box14881_11_gram35_run0_eq : (box14881_11_gram34_left.bind (run row14881Orientation.signs 32 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b2536592b05274b192b032b096b7b295b67595b375b381939783b083657380735073745392b075b853b8b295928587b395b374b354b392b391b3b093b983b07343b1)) = box14881_11_gram35_run0 := by decide +kernel

private def box14881_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram35_run0.bind (run row14881Orientation.signs 18 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b253))).map Grid.toRows)
private def box14881_11_gram35_run32 : Option (Grid 12) := box14881_11_gram35_run32Rows.map Grid.ofRows
private theorem box14881_11_gram35_run32_eq : (box14881_11_gram35_run0.bind (run row14881Orientation.signs 18 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b253)) = box14881_11_gram35_run32 := by decide +kernel

private theorem box14881_11_gram35_run : box14881_11_gram34_left.bind (run row14881Orientation.signs 50 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b2536592b05274b192b032b096b7b295b67595b375b381939783b083657380735073745392b075b853b8b295928587b395b374b354b392b391b3b093b983b07343b1) = box14881_11_gram35_run32 :=
  run_from_eq row14881Orientation.signs 32 18 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b2536592b05274b192b032b096b7b295b67595b375b381939783b083657380735073745392b075b853b8b295928587b395b374b354b392b391b3b093b983b07343b1 box14881_11_gram35_run0_eq (box14881_11_gram35_run32_eq)

def box14881_11_gram35 : Tree 12 := .close 50 0x426343626342643242b142b032b021b0218064a932b896b794b782b5b67596756375b2536592b05274b192b032b096b7b295b67595b375b381939783b083657380735073745392b075b853b8b295928587b395b374b354b392b391b3b093b983b07343b1
private theorem box14881_11_gram35_checked : box14881_11_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram35_run (by decide +kernel)

private def box14881_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram34_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3819391735073b2536592b052408194b092b032b0b29595b375b354b39783b0838073507392b075b853b896b7b295928597b387b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_11_gram36_run0 : Option (Grid 12) := box14881_11_gram36_run0Rows.map Grid.ofRows
private theorem box14881_11_gram36_run0_eq : (box14881_11_gram34_right.bind (run row14881Orientation.signs 32 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3819391735073b2536592b052408194b092b032b0b29595b375b354b39783b0838073507392b075b853b896b7b295928597b387b395b392b3b093b983b07343b1)) = box14881_11_gram36_run0 := by decide +kernel

private def box14881_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram36_run0.bind (run row14881Orientation.signs 20 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3))).map Grid.toRows)
private def box14881_11_gram36_run32 : Option (Grid 12) := box14881_11_gram36_run32Rows.map Grid.ofRows
private theorem box14881_11_gram36_run32_eq : (box14881_11_gram36_run0.bind (run row14881Orientation.signs 20 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3)) = box14881_11_gram36_run32 := by decide +kernel

private theorem box14881_11_gram36_run : box14881_11_gram34_right.bind (run row14881Orientation.signs 52 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3819391735073b2536592b052408194b092b032b0b29595b375b354b39783b0838073507392b075b853b896b7b295928597b387b395b392b3b093b983b07343b1) = box14881_11_gram36_run32 :=
  run_from_eq row14881Orientation.signs 32 20 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3819391735073b2536592b052408194b092b032b0b29595b375b354b39783b0838073507392b075b853b896b7b295928597b387b395b392b3b093b983b07343b1 box14881_11_gram36_run0_eq (box14881_11_gram36_run32_eq)

def box14881_11_gram36 : Tree 12 := .close 52 0x864064a996b786b794a6b6759675b653645360526532408194b032b064a996b7b6759675637590b3819391735073b2536592b052408194b092b032b0b29595b375b354b39783b0838073507392b075b853b896b7b295928597b387b395b392b3b093b983b07343b1
private theorem box14881_11_gram36_checked : box14881_11_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram36_run (by decide +kernel)

def box14881_11_gram34 : Tree 12 := .split 2 0x54b151b3 3 11 (-89010244736281) box14881_11_gram35 box14881_11_gram36
private theorem box14881_11_gram34_checked : box14881_11_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram34_run box14881_11_gram34_left_eq box14881_11_gram34_right_eq box14881_11_gram35_checked box14881_11_gram36_checked

def box14881_11_gram30 : Tree 12 := .split 3 0x53b8b093b983 1 11 (108907682802453) box14881_11_gram31 box14881_11_gram34
private theorem box14881_11_gram30_checked : box14881_11_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram30_run box14881_11_gram30_left_eq box14881_11_gram30_right_eq box14881_11_gram31_checked box14881_11_gram34_checked

private def box14881_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram29_right.bind (run row14881Orientation.signs 4 0x53b887b3b093b983))).map Grid.toRows)
private def box14881_11_gram37_run0 : Option (Grid 12) := box14881_11_gram37_run0Rows.map Grid.ofRows
private theorem box14881_11_gram37_run0_eq : (box14881_11_gram29_right.bind (run row14881Orientation.signs 4 0x53b887b3b093b983)) = box14881_11_gram37_run0 := by decide +kernel

private theorem box14881_11_gram37_run : box14881_11_gram29_right.bind (run row14881Orientation.signs 4 0x53b887b3b093b983) = box14881_11_gram37_run0 :=
  box14881_11_gram37_run0_eq

private def box14881_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram37_run0 0 0 1 11 (108907682802453) false).map Grid.toRows)
private def box14881_11_gram37_left : Option (Grid 12) := box14881_11_gram37_leftRows.map Grid.ofRows
private theorem box14881_11_gram37_left_eq : splitChild? row14881Orientation.signs box14881_11_gram37_run0 0 0 1 11 (108907682802453) false = box14881_11_gram37_left := by decide +kernel

private def box14881_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram37_run0 0 0 1 11 (108907682802453) true).map Grid.toRows)
private def box14881_11_gram37_right : Option (Grid 12) := box14881_11_gram37_rightRows.map Grid.ofRows
private theorem box14881_11_gram37_right_eq : splitChild? row14881Orientation.signs box14881_11_gram37_run0 0 0 1 11 (108907682802453) true = box14881_11_gram37_right := by decide +kernel

private def box14881_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram37_left.bind (run row14881Orientation.signs 3 0x81b781b371b3))).map Grid.toRows)
private def box14881_11_gram38_run0 : Option (Grid 12) := box14881_11_gram38_run0Rows.map Grid.ofRows
private theorem box14881_11_gram38_run0_eq : (box14881_11_gram37_left.bind (run row14881Orientation.signs 3 0x81b781b371b3)) = box14881_11_gram38_run0 := by decide +kernel

private theorem box14881_11_gram38_run : box14881_11_gram37_left.bind (run row14881Orientation.signs 3 0x81b781b371b3) = box14881_11_gram38_run0 :=
  box14881_11_gram38_run0_eq

def box14881_11_gram38 : Tree 12 := .close 3 0x81b781b371b3
private theorem box14881_11_gram38_checked : box14881_11_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram38_run (by decide +kernel)

private def box14881_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram37_right.bind (run row14881Orientation.signs 1 0xb081))).map Grid.toRows)
private def box14881_11_gram39_run0 : Option (Grid 12) := box14881_11_gram39_run0Rows.map Grid.ofRows
private theorem box14881_11_gram39_run0_eq : (box14881_11_gram37_right.bind (run row14881Orientation.signs 1 0xb081)) = box14881_11_gram39_run0 := by decide +kernel

private theorem box14881_11_gram39_run : box14881_11_gram37_right.bind (run row14881Orientation.signs 1 0xb081) = box14881_11_gram39_run0 :=
  box14881_11_gram39_run0_eq

private def box14881_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram39_run0 0 0 3 11 (-80237929940349) false).map Grid.toRows)
private def box14881_11_gram39_left : Option (Grid 12) := box14881_11_gram39_leftRows.map Grid.ofRows
private theorem box14881_11_gram39_left_eq : splitChild? row14881Orientation.signs box14881_11_gram39_run0 0 0 3 11 (-80237929940349) false = box14881_11_gram39_left := by decide +kernel

private def box14881_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram39_run0 0 0 3 11 (-80237929940349) true).map Grid.toRows)
private def box14881_11_gram39_right : Option (Grid 12) := box14881_11_gram39_rightRows.map Grid.ofRows
private theorem box14881_11_gram39_right_eq : splitChild? row14881Orientation.signs box14881_11_gram39_run0 0 0 3 11 (-80237929940349) true = box14881_11_gram39_right := by decide +kernel

private def box14881_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram39_left.bind (run row14881Orientation.signs 32 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375b653b25360526532603294b032b0b67563755073b2536592b081408192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_11_gram40_run0 : Option (Grid 12) := box14881_11_gram40_run0Rows.map Grid.ofRows
private theorem box14881_11_gram40_run0_eq : (box14881_11_gram39_left.bind (run row14881Orientation.signs 32 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375b653b25360526532603294b032b0b67563755073b2536592b081408192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073)) = box14881_11_gram40_run0 := by decide +kernel

private def box14881_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram40_run0.bind (run row14881Orientation.signs 21 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375))).map Grid.toRows)
private def box14881_11_gram40_run32 : Option (Grid 12) := box14881_11_gram40_run32Rows.map Grid.ofRows
private theorem box14881_11_gram40_run32_eq : (box14881_11_gram40_run0.bind (run row14881Orientation.signs 21 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375)) = box14881_11_gram40_run32 := by decide +kernel

private theorem box14881_11_gram40_run : box14881_11_gram39_left.bind (run row14881Orientation.signs 53 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375b653b25360526532603294b032b0b67563755073b2536592b081408192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073) = box14881_11_gram40_run32 :=
  run_from_eq row14881Orientation.signs 32 21 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375b653b25360526532603294b032b0b67563755073b2536592b081408192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073 box14881_11_gram40_run0_eq (box14881_11_gram40_run32_eq)

def box14881_11_gram40 : Tree 12 := .close 53 0x64b1b64164806180864064a996b786b794a6b675967561b46084b653653232b0648064a996b786b76375b653b25360526532603294b032b0b67563755073b2536592b081408192b032b096b76397b29595b375b39783807392b053b8b295928587b395b392b3b983b073
private theorem box14881_11_gram40_checked : box14881_11_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram40_run (by decide +kernel)

private def box14881_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram39_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532603232b06375b253659294b092b042b032b0b2536052b081408132b0948096b76397b29595b375b397838073507392b053b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_11_gram41_run0 : Option (Grid 12) := box14881_11_gram41_run0Rows.map Grid.ofRows
private theorem box14881_11_gram41_run0_eq : (box14881_11_gram39_right.bind (run row14881Orientation.signs 32 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532603232b06375b253659294b092b042b032b0b2536052b081408132b0948096b76397b29595b375b397838073507392b053b8b295928587b395b392b3b983b073)) = box14881_11_gram41_run0 := by decide +kernel

private def box14881_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram41_run0.bind (run row14881Orientation.signs 31 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532))).map Grid.toRows)
private def box14881_11_gram41_run32 : Option (Grid 12) := box14881_11_gram41_run32Rows.map Grid.ofRows
private theorem box14881_11_gram41_run32_eq : (box14881_11_gram41_run0.bind (run row14881Orientation.signs 31 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532)) = box14881_11_gram41_run32 := by decide +kernel

private theorem box14881_11_gram41_run : box14881_11_gram39_right.bind (run row14881Orientation.signs 63 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532603232b06375b253659294b092b042b032b0b2536052b081408132b0948096b76397b29595b375b397838073507392b053b8b295928587b395b392b3b983b073) = box14881_11_gram41_run32 :=
  run_from_eq row14881Orientation.signs 32 31 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532603232b06375b253659294b092b042b032b0b2536052b081408132b0948096b76397b29595b375b397838073507392b053b8b295928587b395b392b3b983b073 box14881_11_gram41_run0_eq (box14881_11_gram41_run32_eq)

def box14881_11_gram41 : Tree 12 := .close 63 0x846264b142b1b6418641648061802180864064a996b786b794a6b675967561b4608482b3b653653232b0648064a996b786b782b5b6756375b653b2536532603232b06375b253659294b092b042b032b0b2536052b081408132b0948096b76397b29595b375b397838073507392b053b8b295928587b395b392b3b983b073
private theorem box14881_11_gram41_checked : box14881_11_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram41_run (by decide +kernel)

def box14881_11_gram39 : Tree 12 := .split 1 0xb081 3 11 (-80237929940349) box14881_11_gram40 box14881_11_gram41
private theorem box14881_11_gram39_checked : box14881_11_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram39_run box14881_11_gram39_left_eq box14881_11_gram39_right_eq box14881_11_gram40_checked box14881_11_gram41_checked

def box14881_11_gram37 : Tree 12 := .split 4 0x53b887b3b093b983 1 11 (108907682802453) box14881_11_gram38 box14881_11_gram39
private theorem box14881_11_gram37_checked : box14881_11_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram37_run box14881_11_gram37_left_eq box14881_11_gram37_right_eq box14881_11_gram38_checked box14881_11_gram39_checked

def box14881_11_gram29 : Tree 12 := .split 0 0x0 3 11 (-84624087338315) box14881_11_gram30 box14881_11_gram37
private theorem box14881_11_gram29_checked : box14881_11_gram29.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram29_run box14881_11_gram29_left_eq box14881_11_gram29_right_eq box14881_11_gram30_checked box14881_11_gram37_checked

private theorem box14881_11_gram42_run : box14881_11_gram28_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram28_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram28_right

private def box14881_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram28_right 0 0 3 11 (-84624087338315) false).map Grid.toRows)
private def box14881_11_gram42_left : Option (Grid 12) := box14881_11_gram42_leftRows.map Grid.ofRows
private theorem box14881_11_gram42_left_eq : splitChild? row14881Orientation.signs box14881_11_gram28_right 0 0 3 11 (-84624087338315) false = box14881_11_gram42_left := by decide +kernel

private def box14881_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram28_right 0 0 3 11 (-84624087338315) true).map Grid.toRows)
private def box14881_11_gram42_right : Option (Grid 12) := box14881_11_gram42_rightRows.map Grid.ofRows
private theorem box14881_11_gram42_right_eq : splitChild? row14881Orientation.signs box14881_11_gram28_right 0 0 3 11 (-84624087338315) true = box14881_11_gram42_right := by decide +kernel

private def box14881_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram42_left.bind (run row14881Orientation.signs 32 0x4362634242b1218064a996b794a682b596756375b6536453b253653294b042b032b06375b2536592408192b032b096b76397b29595b375b354b381939783807392b053b8928587b395b392b391b381b3b98343b1b031))).map Grid.toRows)
private def box14881_11_gram43_run0 : Option (Grid 12) := box14881_11_gram43_run0Rows.map Grid.ofRows
private theorem box14881_11_gram43_run0_eq : (box14881_11_gram42_left.bind (run row14881Orientation.signs 32 0x4362634242b1218064a996b794a682b596756375b6536453b253653294b042b032b06375b2536592408192b032b096b76397b29595b375b354b381939783807392b053b8928587b395b392b391b381b3b98343b1b031)) = box14881_11_gram43_run0 := by decide +kernel

private def box14881_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram43_run0.bind (run row14881Orientation.signs 11 0x4362634242b1218064a996b794a682b596756375b653))).map Grid.toRows)
private def box14881_11_gram43_run32 : Option (Grid 12) := box14881_11_gram43_run32Rows.map Grid.ofRows
private theorem box14881_11_gram43_run32_eq : (box14881_11_gram43_run0.bind (run row14881Orientation.signs 11 0x4362634242b1218064a996b794a682b596756375b653)) = box14881_11_gram43_run32 := by decide +kernel

private theorem box14881_11_gram43_run : box14881_11_gram42_left.bind (run row14881Orientation.signs 43 0x4362634242b1218064a996b794a682b596756375b6536453b253653294b042b032b06375b2536592408192b032b096b76397b29595b375b354b381939783807392b053b8928587b395b392b391b381b3b98343b1b031) = box14881_11_gram43_run32 :=
  run_from_eq row14881Orientation.signs 32 11 0x4362634242b1218064a996b794a682b596756375b6536453b253653294b042b032b06375b2536592408192b032b096b76397b29595b375b354b381939783807392b053b8928587b395b392b391b381b3b98343b1b031 box14881_11_gram43_run0_eq (box14881_11_gram43_run32_eq)

def box14881_11_gram43 : Tree 12 := .close 43 0x4362634242b1218064a996b794a682b596756375b6536453b253653294b042b032b06375b2536592408192b032b096b76397b29595b375b354b381939783807392b053b8928587b395b392b391b381b3b98343b1b031
private theorem box14881_11_gram43_checked : box14881_11_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram43_run (by decide +kernel)

private def box14881_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram42_right.bind (run row14881Orientation.signs 12 0x95b375b351b3978353b86397928597b387b395b392b3b983))).map Grid.toRows)
private def box14881_11_gram44_run0 : Option (Grid 12) := box14881_11_gram44_run0Rows.map Grid.ofRows
private theorem box14881_11_gram44_run0_eq : (box14881_11_gram42_right.bind (run row14881Orientation.signs 12 0x95b375b351b3978353b86397928597b387b395b392b3b983)) = box14881_11_gram44_run0 := by decide +kernel

private theorem box14881_11_gram44_run : box14881_11_gram42_right.bind (run row14881Orientation.signs 12 0x95b375b351b3978353b86397928597b387b395b392b3b983) = box14881_11_gram44_run0 :=
  box14881_11_gram44_run0_eq

private def box14881_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram44_run0 0 0 1 11 (124119906571150) false).map Grid.toRows)
private def box14881_11_gram44_left : Option (Grid 12) := box14881_11_gram44_leftRows.map Grid.ofRows
private theorem box14881_11_gram44_left_eq : splitChild? row14881Orientation.signs box14881_11_gram44_run0 0 0 1 11 (124119906571150) false = box14881_11_gram44_left := by decide +kernel

private def box14881_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram44_run0 0 0 1 11 (124119906571150) true).map Grid.toRows)
private def box14881_11_gram44_right : Option (Grid 12) := box14881_11_gram44_rightRows.map Grid.ofRows
private theorem box14881_11_gram44_right_eq : splitChild? row14881Orientation.signs box14881_11_gram44_run0 0 0 1 11 (124119906571150) true = box14881_11_gram44_right := by decide +kernel

private def box14881_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram44_left.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box14881_11_gram45_run0 : Option (Grid 12) := box14881_11_gram45_run0Rows.map Grid.ofRows
private theorem box14881_11_gram45_run0_eq : (box14881_11_gram44_left.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_11_gram45_run0 := by decide +kernel

private theorem box14881_11_gram45_run : box14881_11_gram44_left.bind (run row14881Orientation.signs 1 0x54b1) = box14881_11_gram45_run0 :=
  box14881_11_gram45_run0_eq

private def box14881_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram45_run0 0 0 3 11 (-80237929940349) false).map Grid.toRows)
private def box14881_11_gram45_left : Option (Grid 12) := box14881_11_gram45_leftRows.map Grid.ofRows
private theorem box14881_11_gram45_left_eq : splitChild? row14881Orientation.signs box14881_11_gram45_run0 0 0 3 11 (-80237929940349) false = box14881_11_gram45_left := by decide +kernel

private def box14881_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram45_run0 0 0 3 11 (-80237929940349) true).map Grid.toRows)
private def box14881_11_gram45_right : Option (Grid 12) := box14881_11_gram45_rightRows.map Grid.ofRows
private theorem box14881_11_gram45_right_eq : splitChild? row14881Orientation.signs box14881_11_gram45_run0 0 0 3 11 (-80237929940349) true = box14881_11_gram45_right := by decide +kernel

private def box14881_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram45_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967596a4b6536453653232b064a996b7b67596756375b253653232b06375b253659292b032b06397b29595b375b354b394b092b053b896b7b295928597b395b3b093b98343b1b031))).map Grid.toRows)
private def box14881_11_gram46_run0 : Option (Grid 12) := box14881_11_gram46_run0Rows.map Grid.ofRows
private theorem box14881_11_gram46_run0_eq : (box14881_11_gram45_left.bind (run row14881Orientation.signs 32 0x64a996b794a6b675967596a4b6536453653232b064a996b7b67596756375b253653232b06375b253659292b032b06397b29595b375b354b394b092b053b896b7b295928597b395b3b093b98343b1b031)) = box14881_11_gram46_run0 := by decide +kernel

private def box14881_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram46_run0.bind (run row14881Orientation.signs 8 0x64a996b794a6b675967596a4b6536453))).map Grid.toRows)
private def box14881_11_gram46_run32 : Option (Grid 12) := box14881_11_gram46_run32Rows.map Grid.ofRows
private theorem box14881_11_gram46_run32_eq : (box14881_11_gram46_run0.bind (run row14881Orientation.signs 8 0x64a996b794a6b675967596a4b6536453)) = box14881_11_gram46_run32 := by decide +kernel

private theorem box14881_11_gram46_run : box14881_11_gram45_left.bind (run row14881Orientation.signs 40 0x64a996b794a6b675967596a4b6536453653232b064a996b7b67596756375b253653232b06375b253659292b032b06397b29595b375b354b394b092b053b896b7b295928597b395b3b093b98343b1b031) = box14881_11_gram46_run32 :=
  run_from_eq row14881Orientation.signs 32 8 0x64a996b794a6b675967596a4b6536453653232b064a996b7b67596756375b253653232b06375b253659292b032b06397b29595b375b354b394b092b053b896b7b295928597b395b3b093b98343b1b031 box14881_11_gram46_run0_eq (box14881_11_gram46_run32_eq)

def box14881_11_gram46 : Tree 12 := .close 40 0x64a996b794a6b675967596a4b6536453653232b064a996b7b67596756375b253653232b06375b253659292b032b06397b29595b375b354b394b092b053b896b7b295928597b395b3b093b98343b1b031
private theorem box14881_11_gram46_checked : box14881_11_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box14881_11_gram46_run (by decide +kernel)

private def box14881_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram45_right.bind (run row14881Orientation.signs 32 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375b253659294b092b032b096b7b67592b3b25365926052408192b032b0b29595b397838073507392b053b896b7b295928587b395b375b354b3b093b983b07343b1))).map Grid.toRows)
private def box14881_11_gram47_run0 : Option (Grid 12) := box14881_11_gram47_run0Rows.map Grid.ofRows
private theorem box14881_11_gram47_run0_eq : (box14881_11_gram45_right.bind (run row14881Orientation.signs 32 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375b253659294b092b032b096b7b67592b3b25365926052408192b032b0b29595b397838073507392b053b896b7b295928587b395b375b354b3b093b983b07343b1)) = box14881_11_gram47_run0 := by decide +kernel

private def box14881_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram47_run0.bind (run row14881Orientation.signs 25 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375))).map Grid.toRows)
private def box14881_11_gram47_run32 : Option (Grid 12) := box14881_11_gram47_run32Rows.map Grid.ofRows
private theorem box14881_11_gram47_run32_eq : (box14881_11_gram47_run0.bind (run row14881Orientation.signs 25 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375)) = box14881_11_gram47_run32 := by decide +kernel

private theorem box14881_11_gram47_run : box14881_11_gram45_right.bind (run row14881Orientation.signs 57 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375b253659294b092b032b096b7b67592b3b25365926052408192b032b0b29595b397838073507392b053b896b7b295928587b395b375b354b3b093b983b07343b1) = box14881_11_gram47_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375b253659294b092b032b096b7b67592b3b25365926052408192b032b0b29595b397838073507392b053b896b7b295928587b395b375b354b3b093b983b07343b1 box14881_11_gram47_run0_eq (box14881_11_gram47_run32_eq)

def box14881_11_gram47 : Tree 12 := .close 57 0x64b1b6416180864064a996b786b794a661b46084b6536453653264a996b786b76375b653653232b06375b253653232b06375b253659294b092b032b096b7b67592b3b25365926052408192b032b0b29595b397838073507392b053b896b7b295928587b395b375b354b3b093b983b07343b1
private theorem box14881_11_gram47_checked : box14881_11_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram47_run (by decide +kernel)

def box14881_11_gram45 : Tree 12 := .split 1 0x54b1 3 11 (-80237929940349) box14881_11_gram46 box14881_11_gram47
private theorem box14881_11_gram45_checked : box14881_11_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram45_run box14881_11_gram45_left_eq box14881_11_gram45_right_eq box14881_11_gram46_checked box14881_11_gram47_checked

private def box14881_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram44_right.bind (run row14881Orientation.signs 30 0x65434362653242b121b064a996b794a696756375b6536453653232b06375b253659292b042b032b096b7b25332b0b29594b092b054b343b140b1b031))).map Grid.toRows)
private def box14881_11_gram48_run0 : Option (Grid 12) := box14881_11_gram48_run0Rows.map Grid.ofRows
private theorem box14881_11_gram48_run0_eq : (box14881_11_gram44_right.bind (run row14881Orientation.signs 30 0x65434362653242b121b064a996b794a696756375b6536453653232b06375b253659292b042b032b096b7b25332b0b29594b092b054b343b140b1b031)) = box14881_11_gram48_run0 := by decide +kernel

private theorem box14881_11_gram48_run : box14881_11_gram44_right.bind (run row14881Orientation.signs 30 0x65434362653242b121b064a996b794a696756375b6536453653232b06375b253659292b042b032b096b7b25332b0b29594b092b054b343b140b1b031) = box14881_11_gram48_run0 :=
  box14881_11_gram48_run0_eq

def box14881_11_gram48 : Tree 12 := .close 30 0x65434362653242b121b064a996b794a696756375b6536453653232b06375b253659292b042b032b096b7b25332b0b29594b092b054b343b140b1b031
private theorem box14881_11_gram48_checked : box14881_11_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_11_gram48_run (by decide +kernel)

def box14881_11_gram44 : Tree 12 := .split 12 0x95b375b351b3978353b86397928597b387b395b392b3b983 1 11 (124119906571150) box14881_11_gram45 box14881_11_gram48
private theorem box14881_11_gram44_checked : box14881_11_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram44_run box14881_11_gram44_left_eq box14881_11_gram44_right_eq box14881_11_gram45_checked box14881_11_gram48_checked

def box14881_11_gram42 : Tree 12 := .split 0 0x0 3 11 (-84624087338315) box14881_11_gram43 box14881_11_gram44
private theorem box14881_11_gram42_checked : box14881_11_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box14881_11_gram42_run box14881_11_gram42_left_eq box14881_11_gram42_right_eq box14881_11_gram43_checked box14881_11_gram44_checked

def box14881_11_gram28 : Tree 12 := .split 0 0x0 1 11 (116513794686802) box14881_11_gram29 box14881_11_gram42
theorem box14881_11_gram28_checked : box14881_11_gram28.checkToFrom row14881Orientation.signs (fun _ => false) box14881_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box14881_11_gram28_run box14881_11_gram28_left_eq box14881_11_gram28_right_eq box14881_11_gram29_checked box14881_11_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
