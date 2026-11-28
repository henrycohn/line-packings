module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box14.Bounds

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_14_gram35_run : box14881_14_gram34_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram34_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram34_left

private def box14881_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram34_left 0 0 3 11 (-87110919135924) false).map Grid.toRows)
private def box14881_14_gram35_left : Option (Grid 12) := box14881_14_gram35_leftRows.map Grid.ofRows
private theorem box14881_14_gram35_left_eq : splitChild? row14881Orientation.signs box14881_14_gram34_left 0 0 3 11 (-87110919135924) false = box14881_14_gram35_left := by decide +kernel

private def box14881_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram34_left 0 0 3 11 (-87110919135924) true).map Grid.toRows)
private def box14881_14_gram35_right : Option (Grid 12) := box14881_14_gram35_rightRows.map Grid.ofRows
private theorem box14881_14_gram35_right_eq : splitChild? row14881Orientation.signs box14881_14_gram34_left 0 0 3 11 (-87110919135924) true = box14881_14_gram35_right := by decide +kernel

private def box14881_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram35_left.bind (run row14881Orientation.signs 5 0x53b8a59895b3b093b983))).map Grid.toRows)
private def box14881_14_gram36_run0 : Option (Grid 12) := box14881_14_gram36_run0Rows.map Grid.ofRows
private theorem box14881_14_gram36_run0_eq : (box14881_14_gram35_left.bind (run row14881Orientation.signs 5 0x53b8a59895b3b093b983)) = box14881_14_gram36_run0 := by decide +kernel

private theorem box14881_14_gram36_run : box14881_14_gram35_left.bind (run row14881Orientation.signs 5 0x53b8a59895b3b093b983) = box14881_14_gram36_run0 :=
  box14881_14_gram36_run0_eq

private def box14881_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram36_run0 0 0 1 11 (107905325203359) false).map Grid.toRows)
private def box14881_14_gram36_left : Option (Grid 12) := box14881_14_gram36_leftRows.map Grid.ofRows
private theorem box14881_14_gram36_left_eq : splitChild? row14881Orientation.signs box14881_14_gram36_run0 0 0 1 11 (107905325203359) false = box14881_14_gram36_left := by decide +kernel

private def box14881_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram36_run0 0 0 1 11 (107905325203359) true).map Grid.toRows)
private def box14881_14_gram36_right : Option (Grid 12) := box14881_14_gram36_rightRows.map Grid.ofRows
private theorem box14881_14_gram36_right_eq : splitChild? row14881Orientation.signs box14881_14_gram36_run0 0 0 1 11 (107905325203359) true = box14881_14_gram36_right := by decide +kernel

private def box14881_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram36_left.bind (run row14881Orientation.signs 2 0x43b1b081))).map Grid.toRows)
private def box14881_14_gram37_run0 : Option (Grid 12) := box14881_14_gram37_run0Rows.map Grid.ofRows
private theorem box14881_14_gram37_run0_eq : (box14881_14_gram36_left.bind (run row14881Orientation.signs 2 0x43b1b081)) = box14881_14_gram37_run0 := by decide +kernel

private theorem box14881_14_gram37_run : box14881_14_gram36_left.bind (run row14881Orientation.signs 2 0x43b1b081) = box14881_14_gram37_run0 :=
  box14881_14_gram37_run0_eq

private def box14881_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram37_run0 0 0 3 11 (-91419913145990) false).map Grid.toRows)
private def box14881_14_gram37_left : Option (Grid 12) := box14881_14_gram37_leftRows.map Grid.ofRows
private theorem box14881_14_gram37_left_eq : splitChild? row14881Orientation.signs box14881_14_gram37_run0 0 0 3 11 (-91419913145990) false = box14881_14_gram37_left := by decide +kernel

private def box14881_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram37_run0 0 0 3 11 (-91419913145990) true).map Grid.toRows)
private def box14881_14_gram37_right : Option (Grid 12) := box14881_14_gram37_rightRows.map Grid.ofRows
private theorem box14881_14_gram37_right_eq : splitChild? row14881Orientation.signs box14881_14_gram37_run0 0 0 3 11 (-91419913145990) true = box14881_14_gram37_right := by decide +kernel

private def box14881_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram37_left.bind (run row14881Orientation.signs 32 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b092b032b0948096b7b295b67595b375b3819351939783b083657391738073507340b192b053b86397b295928597b387b395b375b392b390b3b093b983b07343b1))).map Grid.toRows)
private def box14881_14_gram38_run0 : Option (Grid 12) := box14881_14_gram38_run0Rows.map Grid.ofRows
private theorem box14881_14_gram38_run0_eq : (box14881_14_gram37_left.bind (run row14881Orientation.signs 32 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b092b032b0948096b7b295b67595b375b3819351939783b083657391738073507340b192b053b86397b295928597b387b395b375b392b390b3b093b983b07343b1)) = box14881_14_gram38_run0 := by decide +kernel

private def box14881_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram38_run0.bind (run row14881Orientation.signs 32 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b0))).map Grid.toRows)
private def box14881_14_gram38_run32 : Option (Grid 12) := box14881_14_gram38_run32Rows.map Grid.ofRows
private theorem box14881_14_gram38_run32_eq : (box14881_14_gram38_run0.bind (run row14881Orientation.signs 32 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b0)) = box14881_14_gram38_run32 := by decide +kernel

private theorem box14881_14_gram38_run : box14881_14_gram37_left.bind (run row14881Orientation.signs 64 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b092b032b0948096b7b295b67595b375b3819351939783b083657391738073507340b192b053b86397b295928597b387b395b375b392b390b3b093b983b07343b1) = box14881_14_gram38_run32 :=
  run_from_eq row14881Orientation.signs 32 32 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b092b032b0948096b7b295b67595b375b3819351939783b083657391738073507340b192b053b86397b295928597b387b395b375b392b390b3b093b983b07343b1 box14881_14_gram38_run0_eq (box14881_14_gram38_run32_eq)

def box14881_14_gram38 : Tree 12 := .close 64 0x643242b132b021b0218064a942a996b794a6a29682b5b67596756375b6536453b253653254b194b092b042b032b064a996b7b67596756375b2536592b05294b092b032b0948096b7b295b67595b375b3819351939783b083657391738073507340b192b053b86397b295928597b387b395b375b392b390b3b093b983b07343b1
private theorem box14881_14_gram38_checked : box14881_14_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram38_run (by decide +kernel)

private def box14881_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram37_right.bind (run row14881Orientation.signs 32 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b063758193519391735073b2536592b08194b092b032b0948096b76397b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b3b983b073))).map Grid.toRows)
private def box14881_14_gram39_run0 : Option (Grid 12) := box14881_14_gram39_run0Rows.map Grid.ofRows
private theorem box14881_14_gram39_run0_eq : (box14881_14_gram37_right.bind (run row14881Orientation.signs 32 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b063758193519391735073b2536592b08194b092b032b0948096b76397b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b3b983b073)) = box14881_14_gram39_run0 := by decide +kernel

private def box14881_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram39_run0.bind (run row14881Orientation.signs 24 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b0))).map Grid.toRows)
private def box14881_14_gram39_run32 : Option (Grid 12) := box14881_14_gram39_run32Rows.map Grid.ofRows
private theorem box14881_14_gram39_run32_eq : (box14881_14_gram39_run0.bind (run row14881Orientation.signs 24 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b0)) = box14881_14_gram39_run32 := by decide +kernel

private theorem box14881_14_gram39_run : box14881_14_gram37_right.bind (run row14881Orientation.signs 56 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b063758193519391735073b2536592b08194b092b032b0948096b76397b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b3b983b073) = box14881_14_gram39_run32 :=
  run_from_eq row14881Orientation.signs 32 24 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b063758193519391735073b2536592b08194b092b032b0948096b76397b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b3b983b073 box14881_14_gram39_run0_eq (box14881_14_gram39_run32_eq)

def box14881_14_gram39 : Tree 12 := .close 56 0xb671b6416180864064a996b786b794a6967561b46084b6536453653264a996b786b76375b6536052653284b154b132b063758193519391735073b2536592b08194b092b032b0948096b76397b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b3b983b073
private theorem box14881_14_gram39_checked : box14881_14_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram39_run (by decide +kernel)

def box14881_14_gram37 : Tree 12 := .split 2 0x43b1b081 3 11 (-91419913145990) box14881_14_gram38 box14881_14_gram39
private theorem box14881_14_gram37_checked : box14881_14_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram37_run box14881_14_gram37_left_eq box14881_14_gram37_right_eq box14881_14_gram38_checked box14881_14_gram39_checked

private def box14881_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram36_right.bind (run row14881Orientation.signs 3 0x54b151b374b1))).map Grid.toRows)
private def box14881_14_gram40_run0 : Option (Grid 12) := box14881_14_gram40_run0Rows.map Grid.ofRows
private theorem box14881_14_gram40_run0_eq : (box14881_14_gram36_right.bind (run row14881Orientation.signs 3 0x54b151b374b1)) = box14881_14_gram40_run0 := by decide +kernel

private theorem box14881_14_gram40_run : box14881_14_gram36_right.bind (run row14881Orientation.signs 3 0x54b151b374b1) = box14881_14_gram40_run0 :=
  box14881_14_gram40_run0_eq

private def box14881_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram40_run0 0 0 3 11 (-91419913145990) false).map Grid.toRows)
private def box14881_14_gram40_left : Option (Grid 12) := box14881_14_gram40_leftRows.map Grid.ofRows
private theorem box14881_14_gram40_left_eq : splitChild? row14881Orientation.signs box14881_14_gram40_run0 0 0 3 11 (-91419913145990) false = box14881_14_gram40_left := by decide +kernel

private def box14881_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram40_run0 0 0 3 11 (-91419913145990) true).map Grid.toRows)
private def box14881_14_gram40_right : Option (Grid 12) := box14881_14_gram40_rightRows.map Grid.ofRows
private theorem box14881_14_gram40_right_eq : splitChild? row14881Orientation.signs box14881_14_gram40_run0 0 0 3 11 (-91419913145990) true = box14881_14_gram40_right := by decide +kernel

private def box14881_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram40_left.bind (run row14881Orientation.signs 32 0xa276a795a2957253a543a59292b032b0a276a795a395b2957295a394a57495b3a75392b0a5b975b853b894b7928597b387b395b374b354b392b3b983745343b1b031))).map Grid.toRows)
private def box14881_14_gram41_run0 : Option (Grid 12) := box14881_14_gram41_run0Rows.map Grid.ofRows
private theorem box14881_14_gram41_run0_eq : (box14881_14_gram40_left.bind (run row14881Orientation.signs 32 0xa276a795a2957253a543a59292b032b0a276a795a395b2957295a394a57495b3a75392b0a5b975b853b894b7928597b387b395b374b354b392b3b983745343b1b031)) = box14881_14_gram41_run0 := by decide +kernel

private def box14881_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram41_run0.bind (run row14881Orientation.signs 1 0xa276))).map Grid.toRows)
private def box14881_14_gram41_run32 : Option (Grid 12) := box14881_14_gram41_run32Rows.map Grid.ofRows
private theorem box14881_14_gram41_run32_eq : (box14881_14_gram41_run0.bind (run row14881Orientation.signs 1 0xa276)) = box14881_14_gram41_run32 := by decide +kernel

private theorem box14881_14_gram41_run : box14881_14_gram40_left.bind (run row14881Orientation.signs 33 0xa276a795a2957253a543a59292b032b0a276a795a395b2957295a394a57495b3a75392b0a5b975b853b894b7928597b387b395b374b354b392b3b983745343b1b031) = box14881_14_gram41_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0xa276a795a2957253a543a59292b032b0a276a795a395b2957295a394a57495b3a75392b0a5b975b853b894b7928597b387b395b374b354b392b3b983745343b1b031 box14881_14_gram41_run0_eq (box14881_14_gram41_run32_eq)

def box14881_14_gram41 : Tree 12 := .close 33 0xa276a795a2957253a543a59292b032b0a276a795a395b2957295a394a57495b3a75392b0a5b975b853b894b7928597b387b395b374b354b392b3b983745343b1b031
private theorem box14881_14_gram41_checked : box14881_14_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram41_run (by decide +kernel)

private def box14881_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram40_right.bind (run row14881Orientation.signs 32 0x431043b940b994a696756453653232b064a996b7b6756375b653b253653232b06375b253659292b032b0948096b794b76397b295b67595b375b3978365738073745340b192b053b8b295928587b395b375b354b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_14_gram42_run0 : Option (Grid 12) := box14881_14_gram42_run0Rows.map Grid.ofRows
private theorem box14881_14_gram42_run0_eq : (box14881_14_gram40_right.bind (run row14881Orientation.signs 32 0x431043b940b994a696756453653232b064a996b7b6756375b653b253653232b06375b253659292b032b0948096b794b76397b295b67595b375b3978365738073745340b192b053b8b295928587b395b375b354b392b3b093b983b07343b1)) = box14881_14_gram42_run0 := by decide +kernel

private def box14881_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram42_run0.bind (run row14881Orientation.signs 15 0x431043b940b994a696756453653232b064a996b7b6756375b653b2536532))).map Grid.toRows)
private def box14881_14_gram42_run32 : Option (Grid 12) := box14881_14_gram42_run32Rows.map Grid.ofRows
private theorem box14881_14_gram42_run32_eq : (box14881_14_gram42_run0.bind (run row14881Orientation.signs 15 0x431043b940b994a696756453653232b064a996b7b6756375b653b2536532)) = box14881_14_gram42_run32 := by decide +kernel

private theorem box14881_14_gram42_run : box14881_14_gram40_right.bind (run row14881Orientation.signs 47 0x431043b940b994a696756453653232b064a996b7b6756375b653b253653232b06375b253659292b032b0948096b794b76397b295b67595b375b3978365738073745340b192b053b8b295928587b395b375b354b392b3b093b983b07343b1) = box14881_14_gram42_run32 :=
  run_from_eq row14881Orientation.signs 32 15 0x431043b940b994a696756453653232b064a996b7b6756375b653b253653232b06375b253659292b032b0948096b794b76397b295b67595b375b3978365738073745340b192b053b8b295928587b395b375b354b392b3b093b983b07343b1 box14881_14_gram42_run0_eq (box14881_14_gram42_run32_eq)

def box14881_14_gram42 : Tree 12 := .close 47 0x431043b940b994a696756453653232b064a996b7b6756375b653b253653232b06375b253659292b032b0948096b794b76397b295b67595b375b3978365738073745340b192b053b8b295928587b395b375b354b392b3b093b983b07343b1
private theorem box14881_14_gram42_checked : box14881_14_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram42_run (by decide +kernel)

def box14881_14_gram40 : Tree 12 := .split 3 0x54b151b374b1 3 11 (-91419913145990) box14881_14_gram41 box14881_14_gram42
private theorem box14881_14_gram40_checked : box14881_14_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram40_run box14881_14_gram40_left_eq box14881_14_gram40_right_eq box14881_14_gram41_checked box14881_14_gram42_checked

def box14881_14_gram36 : Tree 12 := .split 5 0x53b8a59895b3b093b983 1 11 (107905325203359) box14881_14_gram37 box14881_14_gram40
private theorem box14881_14_gram36_checked : box14881_14_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram36_run box14881_14_gram36_left_eq box14881_14_gram36_right_eq box14881_14_gram37_checked box14881_14_gram40_checked

private def box14881_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram35_right.bind (run row14881Orientation.signs 6 0x519353b895b3b093b983b073))).map Grid.toRows)
private def box14881_14_gram43_run0 : Option (Grid 12) := box14881_14_gram43_run0Rows.map Grid.ofRows
private theorem box14881_14_gram43_run0_eq : (box14881_14_gram35_right.bind (run row14881Orientation.signs 6 0x519353b895b3b093b983b073)) = box14881_14_gram43_run0 := by decide +kernel

private theorem box14881_14_gram43_run : box14881_14_gram35_right.bind (run row14881Orientation.signs 6 0x519353b895b3b093b983b073) = box14881_14_gram43_run0 :=
  box14881_14_gram43_run0_eq

private def box14881_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram43_run0 0 0 1 11 (107905325203359) false).map Grid.toRows)
private def box14881_14_gram43_left : Option (Grid 12) := box14881_14_gram43_leftRows.map Grid.ofRows
private theorem box14881_14_gram43_left_eq : splitChild? row14881Orientation.signs box14881_14_gram43_run0 0 0 1 11 (107905325203359) false = box14881_14_gram43_left := by decide +kernel

private def box14881_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram43_run0 0 0 1 11 (107905325203359) true).map Grid.toRows)
private def box14881_14_gram43_right : Option (Grid 12) := box14881_14_gram43_rightRows.map Grid.ofRows
private theorem box14881_14_gram43_right_eq : splitChild? row14881Orientation.signs box14881_14_gram43_run0 0 0 1 11 (107905325203359) true = box14881_14_gram43_right := by decide +kernel

private def box14881_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram43_left.bind (run row14881Orientation.signs 2 0x51b8b081))).map Grid.toRows)
private def box14881_14_gram44_run0 : Option (Grid 12) := box14881_14_gram44_run0Rows.map Grid.ofRows
private theorem box14881_14_gram44_run0_eq : (box14881_14_gram43_left.bind (run row14881Orientation.signs 2 0x51b8b081)) = box14881_14_gram44_run0 := by decide +kernel

private theorem box14881_14_gram44_run : box14881_14_gram43_left.bind (run row14881Orientation.signs 2 0x51b8b081) = box14881_14_gram44_run0 :=
  box14881_14_gram44_run0_eq

private def box14881_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram44_run0 0 0 3 11 (-82801925125858) false).map Grid.toRows)
private def box14881_14_gram44_left : Option (Grid 12) := box14881_14_gram44_leftRows.map Grid.ofRows
private theorem box14881_14_gram44_left_eq : splitChild? row14881Orientation.signs box14881_14_gram44_run0 0 0 3 11 (-82801925125858) false = box14881_14_gram44_left := by decide +kernel

private def box14881_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram44_run0 0 0 3 11 (-82801925125858) true).map Grid.toRows)
private def box14881_14_gram44_right : Option (Grid 12) := box14881_14_gram44_rightRows.map Grid.ofRows
private theorem box14881_14_gram44_right_eq : splitChild? row14881Orientation.signs box14881_14_gram44_run0 0 0 3 11 (-82801925125858) true = box14881_14_gram44_right := by decide +kernel

private def box14881_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram44_left.bind (run row14881Orientation.signs 32 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b09480218096b782b5b6755073b253659254b140b1b08192b032b051b76397b29595b375b39783807392b053b896b7b295928597b387b395b392b3b983b07343b1))).map Grid.toRows)
private def box14881_14_gram45_run0 : Option (Grid 12) := box14881_14_gram45_run0Rows.map Grid.ofRows
private theorem box14881_14_gram45_run0_eq : (box14881_14_gram44_left.bind (run row14881Orientation.signs 32 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b09480218096b782b5b6755073b253659254b140b1b08192b032b051b76397b29595b375b39783807392b053b896b7b295928597b387b395b392b3b983b07343b1)) = box14881_14_gram45_run0 := by decide +kernel

private def box14881_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram45_run0.bind (run row14881Orientation.signs 32 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b0))).map Grid.toRows)
private def box14881_14_gram45_run32 : Option (Grid 12) := box14881_14_gram45_run32Rows.map Grid.ofRows
private theorem box14881_14_gram45_run32_eq : (box14881_14_gram45_run0.bind (run row14881Orientation.signs 32 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b0)) = box14881_14_gram45_run32 := by decide +kernel

private def box14881_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram45_run32.bind (run row14881Orientation.signs 6 0x3264426342b1436121b06180))).map Grid.toRows)
private def box14881_14_gram45_run64 : Option (Grid 12) := box14881_14_gram45_run64Rows.map Grid.ofRows
private theorem box14881_14_gram45_run64_eq : (box14881_14_gram45_run32.bind (run row14881Orientation.signs 6 0x3264426342b1436121b06180)) = box14881_14_gram45_run64 := by decide +kernel

private theorem box14881_14_gram45_run : box14881_14_gram44_left.bind (run row14881Orientation.signs 70 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b09480218096b782b5b6755073b253659254b140b1b08192b032b051b76397b29595b375b39783807392b053b896b7b295928597b387b395b392b3b983b07343b1) = box14881_14_gram45_run64 :=
  run_from_eq row14881Orientation.signs 32 38 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b09480218096b782b5b6755073b253659254b140b1b08192b032b051b76397b29595b375b39783807392b053b896b7b295928597b387b395b392b3b983b07343b1 box14881_14_gram45_run0_eq (run_from_eq row14881Orientation.signs 32 6 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b0 box14881_14_gram45_run32_eq (box14881_14_gram45_run64_eq))

def box14881_14_gram45 : Tree 12 := .close 70 0x3264426342b1436121b0618064a996b786b794a621769675637561b46084b65364537253653232b064a996b786b7b6756375b653b253653232b06375b25365926152605294b092b042b032b09480218096b782b5b6755073b253659254b140b1b08192b032b051b76397b29595b375b39783807392b053b896b7b295928597b387b395b392b3b983b07343b1
private theorem box14881_14_gram45_checked : box14881_14_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram45_run (by decide +kernel)

private def box14881_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram44_right.bind (run row14881Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box14881_14_gram46_run0 : Option (Grid 12) := box14881_14_gram46_run0Rows.map Grid.ofRows
private theorem box14881_14_gram46_run0_eq : (box14881_14_gram44_right.bind (run row14881Orientation.signs 2 0x30b1b031)) = box14881_14_gram46_run0 := by decide +kernel

private theorem box14881_14_gram46_run : box14881_14_gram44_right.bind (run row14881Orientation.signs 2 0x30b1b031) = box14881_14_gram46_run0 :=
  box14881_14_gram46_run0_eq

def box14881_14_gram46 : Tree 12 := .close 2 0x30b1b031
private theorem box14881_14_gram46_checked : box14881_14_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram46_run (by decide +kernel)

def box14881_14_gram44 : Tree 12 := .split 2 0x51b8b081 3 11 (-82801925125858) box14881_14_gram45 box14881_14_gram46
private theorem box14881_14_gram44_checked : box14881_14_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram44_run box14881_14_gram44_left_eq box14881_14_gram44_right_eq box14881_14_gram45_checked box14881_14_gram46_checked

private def box14881_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram43_right.bind (run row14881Orientation.signs 2 0x74b154b1))).map Grid.toRows)
private def box14881_14_gram47_run0 : Option (Grid 12) := box14881_14_gram47_run0Rows.map Grid.ofRows
private theorem box14881_14_gram47_run0_eq : (box14881_14_gram43_right.bind (run row14881Orientation.signs 2 0x74b154b1)) = box14881_14_gram47_run0 := by decide +kernel

private theorem box14881_14_gram47_run : box14881_14_gram43_right.bind (run row14881Orientation.signs 2 0x74b154b1) = box14881_14_gram47_run0 :=
  box14881_14_gram47_run0_eq

private def box14881_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram47_run0 0 0 3 11 (-82801925125858) false).map Grid.toRows)
private def box14881_14_gram47_left : Option (Grid 12) := box14881_14_gram47_leftRows.map Grid.ofRows
private theorem box14881_14_gram47_left_eq : splitChild? row14881Orientation.signs box14881_14_gram47_run0 0 0 3 11 (-82801925125858) false = box14881_14_gram47_left := by decide +kernel

private def box14881_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram47_run0 0 0 3 11 (-82801925125858) true).map Grid.toRows)
private def box14881_14_gram47_right : Option (Grid 12) := box14881_14_gram47_rightRows.map Grid.ofRows
private theorem box14881_14_gram47_right_eq : splitChild? row14881Orientation.signs box14881_14_gram47_run0 0 0 3 11 (-82801925125858) true = box14881_14_gram47_right := by decide +kernel

private def box14881_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram47_left.bind (run row14881Orientation.signs 32 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b092b042b032b0948096b77295b6757453b2536592408192b032b096b76397b29595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_14_gram48_run0 : Option (Grid 12) := box14881_14_gram48_run0Rows.map Grid.ofRows
private theorem box14881_14_gram48_run0_eq : (box14881_14_gram47_left.bind (run row14881Orientation.signs 32 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b092b042b032b0948096b77295b6757453b2536592408192b032b096b76397b29595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1)) = box14881_14_gram48_run0 := by decide +kernel

private def box14881_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram48_run0.bind (run row14881Orientation.signs 32 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b0))).map Grid.toRows)
private def box14881_14_gram48_run32 : Option (Grid 12) := box14881_14_gram48_run32Rows.map Grid.ofRows
private theorem box14881_14_gram48_run32_eq : (box14881_14_gram48_run0.bind (run row14881Orientation.signs 32 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b0)) = box14881_14_gram48_run32 := by decide +kernel

private def box14881_14_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram48_run32.bind (run row14881Orientation.signs 13 0x957696a494b3436263426532643242b12130321064a996b794a6))).map Grid.toRows)
private def box14881_14_gram48_run64 : Option (Grid 12) := box14881_14_gram48_run64Rows.map Grid.ofRows
private theorem box14881_14_gram48_run64_eq : (box14881_14_gram48_run32.bind (run row14881Orientation.signs 13 0x957696a494b3436263426532643242b12130321064a996b794a6)) = box14881_14_gram48_run64 := by decide +kernel

private theorem box14881_14_gram48_run : box14881_14_gram47_left.bind (run row14881Orientation.signs 77 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b092b042b032b0948096b77295b6757453b2536592408192b032b096b76397b29595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1) = box14881_14_gram48_run64 :=
  run_from_eq row14881Orientation.signs 32 45 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b092b042b032b0948096b77295b6757453b2536592408192b032b096b76397b29595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1 box14881_14_gram48_run0_eq (run_from_eq row14881Orientation.signs 32 13 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b0 box14881_14_gram48_run32_eq (box14881_14_gram48_run64_eq))

def box14881_14_gram48 : Tree 12 := .close 77 0x957696a494b3436263426532643242b12130321064a996b794a6637521b44263b65364536532218064a996b794a6427682b56375b6536453653232b064a996b76375b653b253653232b06375b253653232b06375b253659294b092b042b032b0948096b77295b6757453b2536592408192b032b096b76397b29595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_14_gram48_checked : box14881_14_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram48_run (by decide +kernel)

private def box14881_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram47_right.bind (run row14881Orientation.signs 31 0x6375b253653232b06375b253653232b06375659292b0b25342b032b0b295b08192b096b76397b29575b3978392b053b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_14_gram49_run0 : Option (Grid 12) := box14881_14_gram49_run0Rows.map Grid.ofRows
private theorem box14881_14_gram49_run0_eq : (box14881_14_gram47_right.bind (run row14881Orientation.signs 31 0x6375b253653232b06375b253653232b06375659292b0b25342b032b0b295b08192b096b76397b29575b3978392b053b8b295928587b395b392b3b983b073)) = box14881_14_gram49_run0 := by decide +kernel

private theorem box14881_14_gram49_run : box14881_14_gram47_right.bind (run row14881Orientation.signs 31 0x6375b253653232b06375b253653232b06375659292b0b25342b032b0b295b08192b096b76397b29575b3978392b053b8b295928587b395b392b3b983b073) = box14881_14_gram49_run0 :=
  box14881_14_gram49_run0_eq

private def box14881_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram49_run0 0 0 1 11 (111459681235674) false).map Grid.toRows)
private def box14881_14_gram49_left : Option (Grid 12) := box14881_14_gram49_leftRows.map Grid.ofRows
private theorem box14881_14_gram49_left_eq : splitChild? row14881Orientation.signs box14881_14_gram49_run0 0 0 1 11 (111459681235674) false = box14881_14_gram49_left := by decide +kernel

private def box14881_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram49_run0 0 0 1 11 (111459681235674) true).map Grid.toRows)
private def box14881_14_gram49_right : Option (Grid 12) := box14881_14_gram49_rightRows.map Grid.ofRows
private theorem box14881_14_gram49_right_eq : splitChild? row14881Orientation.signs box14881_14_gram49_run0 0 0 1 11 (111459681235674) true = box14881_14_gram49_right := by decide +kernel

private def box14881_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram49_left.bind (run row14881Orientation.signs 32 0x421040b994a621b442636453653242b1213064a996b794a66375b6536453b253653232b064a996b7b6756375b653b253653232b06375b253653294b032b09480637554b3653243b140b1b08132b0))).map Grid.toRows)
private def box14881_14_gram50_run0 : Option (Grid 12) := box14881_14_gram50_run0Rows.map Grid.ofRows
private theorem box14881_14_gram50_run0_eq : (box14881_14_gram49_left.bind (run row14881Orientation.signs 32 0x421040b994a621b442636453653242b1213064a996b794a66375b6536453b253653232b064a996b7b6756375b653b253653232b06375b253653294b032b09480637554b3653243b140b1b08132b0)) = box14881_14_gram50_run0 := by decide +kernel

private def box14881_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram50_run0.bind (run row14881Orientation.signs 7 0x421040b994a621b4426364536532))).map Grid.toRows)
private def box14881_14_gram50_run32 : Option (Grid 12) := box14881_14_gram50_run32Rows.map Grid.ofRows
private theorem box14881_14_gram50_run32_eq : (box14881_14_gram50_run0.bind (run row14881Orientation.signs 7 0x421040b994a621b4426364536532)) = box14881_14_gram50_run32 := by decide +kernel

private theorem box14881_14_gram50_run : box14881_14_gram49_left.bind (run row14881Orientation.signs 39 0x421040b994a621b442636453653242b1213064a996b794a66375b6536453b253653232b064a996b7b6756375b653b253653232b06375b253653294b032b09480637554b3653243b140b1b08132b0) = box14881_14_gram50_run32 :=
  run_from_eq row14881Orientation.signs 32 7 0x421040b994a621b442636453653242b1213064a996b794a66375b6536453b253653232b064a996b7b6756375b653b253653232b06375b253653294b032b09480637554b3653243b140b1b08132b0 box14881_14_gram50_run0_eq (box14881_14_gram50_run32_eq)

def box14881_14_gram50 : Tree 12 := .close 39 0x421040b994a621b442636453653242b1213064a996b794a66375b6536453b253653232b064a996b7b6756375b653b253653232b06375b253653294b032b09480637554b3653243b140b1b08132b0
private theorem box14881_14_gram50_checked : box14881_14_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram50_run (by decide +kernel)

private def box14881_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram49_right.bind (run row14881Orientation.signs 18 0x65326375653263756532637565326375653263756532637565326375653274b192b032b0))).map Grid.toRows)
private def box14881_14_gram51_run0 : Option (Grid 12) := box14881_14_gram51_run0Rows.map Grid.ofRows
private theorem box14881_14_gram51_run0_eq : (box14881_14_gram49_right.bind (run row14881Orientation.signs 18 0x65326375653263756532637565326375653263756532637565326375653274b192b032b0)) = box14881_14_gram51_run0 := by decide +kernel

private theorem box14881_14_gram51_run : box14881_14_gram49_right.bind (run row14881Orientation.signs 18 0x65326375653263756532637565326375653263756532637565326375653274b192b032b0) = box14881_14_gram51_run0 :=
  box14881_14_gram51_run0_eq

private def box14881_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram51_run0 0 0 3 11 (-80647428120825) false).map Grid.toRows)
private def box14881_14_gram51_left : Option (Grid 12) := box14881_14_gram51_leftRows.map Grid.ofRows
private theorem box14881_14_gram51_left_eq : splitChild? row14881Orientation.signs box14881_14_gram51_run0 0 0 3 11 (-80647428120825) false = box14881_14_gram51_left := by decide +kernel

private def box14881_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram51_run0 0 0 3 11 (-80647428120825) true).map Grid.toRows)
private def box14881_14_gram51_right : Option (Grid 12) := box14881_14_gram51_rightRows.map Grid.ofRows
private theorem box14881_14_gram51_right_eq : splitChild? row14881Orientation.signs box14881_14_gram51_run0 0 0 3 11 (-80647428120825) true = box14881_14_gram51_right := by decide +kernel

private def box14881_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram51_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b794a682b5637561b4608495b375b397838073b6536453b253653232b064a953b896b786b7b295637597b387b395b375b394b354b392b3b093b983b073b65343b1))).map Grid.toRows)
private def box14881_14_gram52_run0 : Option (Grid 12) := box14881_14_gram52_run0Rows.map Grid.ofRows
private theorem box14881_14_gram52_run0_eq : (box14881_14_gram51_left.bind (run row14881Orientation.signs 32 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b794a682b5637561b4608495b375b397838073b6536453b253653232b064a953b896b786b7b295637597b387b395b375b394b354b392b3b093b983b073b65343b1)) = box14881_14_gram52_run0 := by decide +kernel

private def box14881_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram52_run0.bind (run row14881Orientation.signs 16 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b7))).map Grid.toRows)
private def box14881_14_gram52_run32 : Option (Grid 12) := box14881_14_gram52_run32Rows.map Grid.ofRows
private theorem box14881_14_gram52_run32_eq : (box14881_14_gram52_run0.bind (run row14881Orientation.signs 16 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b7)) = box14881_14_gram52_run32 := by decide +kernel

private theorem box14881_14_gram52_run : box14881_14_gram51_left.bind (run row14881Orientation.signs 48 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b794a682b5637561b4608495b375b397838073b6536453b253653232b064a953b896b786b7b295637597b387b395b375b394b354b392b3b093b983b073b65343b1) = box14881_14_gram52_run32 :=
  run_from_eq row14881Orientation.signs 32 16 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b794a682b5637561b4608495b375b397838073b6536453b253653232b064a953b896b786b7b295637597b387b395b375b394b354b392b3b093b983b073b65343b1 box14881_14_gram52_run0_eq (box14881_14_gram52_run32_eq)

def box14881_14_gram52 : Tree 12 := .close 48 0x421040b994a62176729561b496a4b6536453653242b132b06180218064a996b794a682b5637561b4608495b375b397838073b6536453b253653232b064a953b896b786b7b295637597b387b395b375b394b354b392b3b093b983b073b65343b1
private theorem box14881_14_gram52_checked : box14881_14_gram52.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box14881_14_gram52_run (by decide +kernel)

private def box14881_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram51_right.bind (run row14881Orientation.signs 32 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084b65374536453b253653232b064a996b7637595b375b354b39783b653b253653232b053b886b7637587b375b394b392b3b093b983b073b653b253653243b132b0))).map Grid.toRows)
private def box14881_14_gram53_run0 : Option (Grid 12) := box14881_14_gram53_run0Rows.map Grid.ofRows
private theorem box14881_14_gram53_run0_eq : (box14881_14_gram51_right.bind (run row14881Orientation.signs 32 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084b65374536453b253653232b064a996b7637595b375b354b39783b653b253653232b053b886b7637587b375b394b392b3b093b983b073b653b253653243b132b0)) = box14881_14_gram53_run0 := by decide +kernel

private def box14881_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram53_run0.bind (run row14881Orientation.signs 27 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084))).map Grid.toRows)
private def box14881_14_gram53_run32 : Option (Grid 12) := box14881_14_gram53_run32Rows.map Grid.ofRows
private theorem box14881_14_gram53_run32_eq : (box14881_14_gram53_run0.bind (run row14881Orientation.signs 27 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084)) = box14881_14_gram53_run32 := by decide +kernel

private theorem box14881_14_gram53_run : box14881_14_gram51_right.bind (run row14881Orientation.signs 59 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084b65374536453b253653232b064a996b7637595b375b354b39783b653b253653232b053b886b7637587b375b394b392b3b093b983b073b653b253653243b132b0) = box14881_14_gram53_run32 :=
  run_from_eq row14881Orientation.signs 32 27 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084b65374536453b253653232b064a996b7637595b375b354b39783b653b253653232b053b886b7637587b375b394b392b3b093b983b073b653b253653243b132b0 box14881_14_gram53_run0_eq (box14881_14_gram53_run32_eq)

def box14881_14_gram53 : Tree 12 := .close 59 0xb53232b1b24132412130321043b942b994a642762176729561b4b6536453653292b032b06180213064a996b794a6b675637561b46084b65374536453b253653232b064a996b7637595b375b354b39783b653b253653232b053b886b7637587b375b394b392b3b093b983b073b653b253653243b132b0
private theorem box14881_14_gram53_checked : box14881_14_gram53.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box14881_14_gram53_run (by decide +kernel)

def box14881_14_gram51 : Tree 12 := .split 18 0x65326375653263756532637565326375653263756532637565326375653274b192b032b0 3 11 (-80647428120825) box14881_14_gram52 box14881_14_gram53
private theorem box14881_14_gram51_checked : box14881_14_gram51.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram51_run box14881_14_gram51_left_eq box14881_14_gram51_right_eq box14881_14_gram52_checked box14881_14_gram53_checked

def box14881_14_gram49 : Tree 12 := .split 31 0x6375b253653232b06375b253653232b06375659292b0b25342b032b0b295b08192b096b76397b29575b3978392b053b8b295928587b395b392b3b983b073 1 11 (111459681235674) box14881_14_gram50 box14881_14_gram51
private theorem box14881_14_gram49_checked : box14881_14_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram49_run box14881_14_gram49_left_eq box14881_14_gram49_right_eq box14881_14_gram50_checked box14881_14_gram51_checked

def box14881_14_gram47 : Tree 12 := .split 2 0x74b154b1 3 11 (-82801925125858) box14881_14_gram48 box14881_14_gram49
private theorem box14881_14_gram47_checked : box14881_14_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram47_run box14881_14_gram47_left_eq box14881_14_gram47_right_eq box14881_14_gram48_checked box14881_14_gram49_checked

def box14881_14_gram43 : Tree 12 := .split 6 0x519353b895b3b093b983b073 1 11 (107905325203359) box14881_14_gram44 box14881_14_gram47
private theorem box14881_14_gram43_checked : box14881_14_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box14881_14_gram43_run box14881_14_gram43_left_eq box14881_14_gram43_right_eq box14881_14_gram44_checked box14881_14_gram47_checked

def box14881_14_gram35 : Tree 12 := .split 0 0x0 3 11 (-87110919135924) box14881_14_gram36 box14881_14_gram43
theorem box14881_14_gram35_checked : box14881_14_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box14881_14_gram35_run box14881_14_gram35_left_eq box14881_14_gram35_right_eq box14881_14_gram36_checked box14881_14_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
