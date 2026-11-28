module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Box12.Bounds

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box14881_12_gram30_run : box14881_12_gram29_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram29_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram29_left

private def box14881_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram29_left 0 0 1 11 (116017651456868) false).map Grid.toRows)
private def box14881_12_gram30_left : Option (Grid 12) := box14881_12_gram30_leftRows.map Grid.ofRows
private theorem box14881_12_gram30_left_eq : splitChild? row14881Orientation.signs box14881_12_gram29_left 0 0 1 11 (116017651456868) false = box14881_12_gram30_left := by decide +kernel

private def box14881_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram29_left 0 0 1 11 (116017651456868) true).map Grid.toRows)
private def box14881_12_gram30_right : Option (Grid 12) := box14881_12_gram30_rightRows.map Grid.ofRows
private theorem box14881_12_gram30_right_eq : splitChild? row14881Orientation.signs box14881_12_gram29_left 0 0 1 11 (116017651456868) true = box14881_12_gram30_right := by decide +kernel

private theorem box14881_12_gram31_run : box14881_12_gram30_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram30_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram30_left

private def box14881_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram30_left 0 0 3 11 (-85451855367957) false).map Grid.toRows)
private def box14881_12_gram31_left : Option (Grid 12) := box14881_12_gram31_leftRows.map Grid.ofRows
private theorem box14881_12_gram31_left_eq : splitChild? row14881Orientation.signs box14881_12_gram30_left 0 0 3 11 (-85451855367957) false = box14881_12_gram31_left := by decide +kernel

private def box14881_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram30_left 0 0 3 11 (-85451855367957) true).map Grid.toRows)
private def box14881_12_gram31_right : Option (Grid 12) := box14881_12_gram31_rightRows.map Grid.ofRows
private theorem box14881_12_gram31_right_eq : splitChild? row14881Orientation.signs box14881_12_gram30_left 0 0 3 11 (-85451855367957) true = box14881_12_gram31_right := by decide +kernel

private def box14881_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram31_left.bind (run row14881Orientation.signs 7 0x819391739783807353b887b3b093))).map Grid.toRows)
private def box14881_12_gram32_run0 : Option (Grid 12) := box14881_12_gram32_run0Rows.map Grid.ofRows
private theorem box14881_12_gram32_run0_eq : (box14881_12_gram31_left.bind (run row14881Orientation.signs 7 0x819391739783807353b887b3b093)) = box14881_12_gram32_run0 := by decide +kernel

private theorem box14881_12_gram32_run : box14881_12_gram31_left.bind (run row14881Orientation.signs 7 0x819391739783807353b887b3b093) = box14881_12_gram32_run0 :=
  box14881_12_gram32_run0_eq

private def box14881_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram32_run0 0 0 1 11 (108576734848137) false).map Grid.toRows)
private def box14881_12_gram32_left : Option (Grid 12) := box14881_12_gram32_leftRows.map Grid.ofRows
private theorem box14881_12_gram32_left_eq : splitChild? row14881Orientation.signs box14881_12_gram32_run0 0 0 1 11 (108576734848137) false = box14881_12_gram32_left := by decide +kernel

private def box14881_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram32_run0 0 0 1 11 (108576734848137) true).map Grid.toRows)
private def box14881_12_gram32_right : Option (Grid 12) := box14881_12_gram32_rightRows.map Grid.ofRows
private theorem box14881_12_gram32_right_eq : splitChild? row14881Orientation.signs box14881_12_gram32_run0 0 0 1 11 (108576734848137) true = box14881_12_gram32_right := by decide +kernel

private def box14881_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram32_left.bind (run row14881Orientation.signs 2 0x43b1b081))).map Grid.toRows)
private def box14881_12_gram33_run0 : Option (Grid 12) := box14881_12_gram33_run0Rows.map Grid.ofRows
private theorem box14881_12_gram33_run0_eq : (box14881_12_gram32_left.bind (run row14881Orientation.signs 2 0x43b1b081)) = box14881_12_gram33_run0 := by decide +kernel

private theorem box14881_12_gram33_run : box14881_12_gram32_left.bind (run row14881Orientation.signs 2 0x43b1b081) = box14881_12_gram33_run0 :=
  box14881_12_gram33_run0_eq

private def box14881_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram33_run0 0 0 3 11 (-89812360726423) false).map Grid.toRows)
private def box14881_12_gram33_left : Option (Grid 12) := box14881_12_gram33_leftRows.map Grid.ofRows
private theorem box14881_12_gram33_left_eq : splitChild? row14881Orientation.signs box14881_12_gram33_run0 0 0 3 11 (-89812360726423) false = box14881_12_gram33_left := by decide +kernel

private def box14881_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram33_run0 0 0 3 11 (-89812360726423) true).map Grid.toRows)
private def box14881_12_gram33_right : Option (Grid 12) := box14881_12_gram33_rightRows.map Grid.ofRows
private theorem box14881_12_gram33_right_eq : splitChild? row14881Orientation.signs box14881_12_gram33_run0 0 0 3 11 (-89812360726423) true = box14881_12_gram33_right := by decide +kernel

private def box14881_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram33_left.bind (run row14881Orientation.signs 32 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675637551939173b2536592b05294b092b032b0948096b7b295b67595b375b3978365738073507340b192b053b8b295928587b395b375b392b390b3b983b07343b1))).map Grid.toRows)
private def box14881_12_gram34_run0 : Option (Grid 12) := box14881_12_gram34_run0Rows.map Grid.ofRows
private theorem box14881_12_gram34_run0_eq : (box14881_12_gram33_left.bind (run row14881Orientation.signs 32 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675637551939173b2536592b05294b092b032b0948096b7b295b67595b375b3978365738073507340b192b053b8b295928587b395b375b392b390b3b983b07343b1)) = box14881_12_gram34_run0 := by decide +kernel

private def box14881_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram34_run0.bind (run row14881Orientation.signs 14 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675))).map Grid.toRows)
private def box14881_12_gram34_run32 : Option (Grid 12) := box14881_12_gram34_run32Rows.map Grid.ofRows
private theorem box14881_12_gram34_run32_eq : (box14881_12_gram34_run0.bind (run row14881Orientation.signs 14 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675)) = box14881_12_gram34_run32 := by decide +kernel

private theorem box14881_12_gram34_run : box14881_12_gram33_left.bind (run row14881Orientation.signs 46 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675637551939173b2536592b05294b092b032b0948096b7b295b67595b375b3978365738073507340b192b053b8b295928587b395b375b392b390b3b983b07343b1) = box14881_12_gram34_run32 :=
  run_from_eq row14881Orientation.signs 32 14 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675637551939173b2536592b05294b092b032b0948096b7b295b67595b375b3978365738073507340b192b053b8b295928587b395b375b392b390b3b983b07343b1 box14881_12_gram34_run0_eq (box14881_12_gram34_run32_eq)

def box14881_12_gram34 : Tree 12 := .close 46 0x94a6967596a46453653254b194b032b064a932b896b782b5b6759675637551939173b2536592b05294b092b032b0948096b7b295b67595b375b3978365738073507340b192b053b8b295928587b395b375b392b390b3b983b07343b1
private theorem box14881_12_gram34_checked : box14881_12_gram34.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram34_run (by decide +kernel)

private def box14881_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram33_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b675967563758193519391735073b2536592b08194b092b032b0948096b7b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b390b3b983b073))).map Grid.toRows)
private def box14881_12_gram35_run0 : Option (Grid 12) := box14881_12_gram35_run0Rows.map Grid.ofRows
private theorem box14881_12_gram35_run0_eq : (box14881_12_gram33_right.bind (run row14881Orientation.signs 32 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b675967563758193519391735073b2536592b08194b092b032b0948096b7b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b390b3b983b073)) = box14881_12_gram35_run0 := by decide +kernel

private def box14881_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram35_run0.bind (run row14881Orientation.signs 25 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b6759675))).map Grid.toRows)
private def box14881_12_gram35_run32 : Option (Grid 12) := box14881_12_gram35_run32Rows.map Grid.ofRows
private theorem box14881_12_gram35_run32_eq : (box14881_12_gram35_run0.bind (run row14881Orientation.signs 25 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b6759675)) = box14881_12_gram35_run32 := by decide +kernel

private theorem box14881_12_gram35_run : box14881_12_gram33_right.bind (run row14881Orientation.signs 57 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b675967563758193519391735073b2536592b08194b092b032b0948096b7b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b390b3b983b073) = box14881_12_gram35_run32 :=
  run_from_eq row14881Orientation.signs 32 25 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b675967563758193519391735073b2536592b08194b092b032b0948096b7b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b390b3b983b073 box14881_12_gram35_run0_eq (box14881_12_gram35_run32_eq)

def box14881_12_gram35 : Tree 12 := .close 57 0x86416180864064a996b786b794a6b675967561b46084b65364536052653284b154b194b032b064a996b786b7b695b675967563758193519391735073b2536592b08194b092b032b0948096b7b295b67595b375b397836573807340b192b053b8b295928587b395b375b392b390b3b983b073
private theorem box14881_12_gram35_checked : box14881_12_gram35.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram35_run (by decide +kernel)

def box14881_12_gram33 : Tree 12 := .split 2 0x43b1b081 3 11 (-89812360726423) box14881_12_gram34 box14881_12_gram35
private theorem box14881_12_gram33_checked : box14881_12_gram33.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram33_run box14881_12_gram33_left_eq box14881_12_gram33_right_eq box14881_12_gram34_checked box14881_12_gram35_checked

private def box14881_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram32_right.bind (run row14881Orientation.signs 2 0x54b151b3))).map Grid.toRows)
private def box14881_12_gram36_run0 : Option (Grid 12) := box14881_12_gram36_run0Rows.map Grid.ofRows
private theorem box14881_12_gram36_run0_eq : (box14881_12_gram32_right.bind (run row14881Orientation.signs 2 0x54b151b3)) = box14881_12_gram36_run0 := by decide +kernel

private theorem box14881_12_gram36_run : box14881_12_gram32_right.bind (run row14881Orientation.signs 2 0x54b151b3) = box14881_12_gram36_run0 :=
  box14881_12_gram36_run0_eq

private def box14881_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram36_run0 0 0 3 11 (-89812360726423) false).map Grid.toRows)
private def box14881_12_gram36_left : Option (Grid 12) := box14881_12_gram36_leftRows.map Grid.ofRows
private theorem box14881_12_gram36_left_eq : splitChild? row14881Orientation.signs box14881_12_gram36_run0 0 0 3 11 (-89812360726423) false = box14881_12_gram36_left := by decide +kernel

private def box14881_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram36_run0 0 0 3 11 (-89812360726423) true).map Grid.toRows)
private def box14881_12_gram36_right : Option (Grid 12) := box14881_12_gram36_rightRows.map Grid.ofRows
private theorem box14881_12_gram36_right_eq : splitChild? row14881Orientation.signs box14881_12_gram36_run0 0 0 3 11 (-89812360726423) true = box14881_12_gram36_right := by decide +kernel

private def box14881_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram36_left.bind (run row14881Orientation.signs 32 0x976596a46453653232b064a996b7b67596756375b253659292b032b094b7b29595b375b374b39783b0838073745392b053b896b7b295928597b387b395b354b392b3b98343b1b031))).map Grid.toRows)
private def box14881_12_gram37_run0 : Option (Grid 12) := box14881_12_gram37_run0Rows.map Grid.ofRows
private theorem box14881_12_gram37_run0_eq : (box14881_12_gram36_left.bind (run row14881Orientation.signs 32 0x976596a46453653232b064a996b7b67596756375b253659292b032b094b7b29595b375b374b39783b0838073745392b053b896b7b295928597b387b395b354b392b3b98343b1b031)) = box14881_12_gram37_run0 := by decide +kernel

private def box14881_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram37_run0.bind (run row14881Orientation.signs 4 0x976596a464536532))).map Grid.toRows)
private def box14881_12_gram37_run32 : Option (Grid 12) := box14881_12_gram37_run32Rows.map Grid.ofRows
private theorem box14881_12_gram37_run32_eq : (box14881_12_gram37_run0.bind (run row14881Orientation.signs 4 0x976596a464536532)) = box14881_12_gram37_run32 := by decide +kernel

private theorem box14881_12_gram37_run : box14881_12_gram36_left.bind (run row14881Orientation.signs 36 0x976596a46453653232b064a996b7b67596756375b253659292b032b094b7b29595b375b374b39783b0838073745392b053b896b7b295928597b387b395b354b392b3b98343b1b031) = box14881_12_gram37_run32 :=
  run_from_eq row14881Orientation.signs 32 4 0x976596a46453653232b064a996b7b67596756375b253659292b032b094b7b29595b375b374b39783b0838073745392b053b896b7b295928597b387b395b354b392b3b98343b1b031 box14881_12_gram37_run0_eq (box14881_12_gram37_run32_eq)

def box14881_12_gram37 : Tree 12 := .close 36 0x976596a46453653232b064a996b7b67596756375b253659292b032b094b7b29595b375b374b39783b0838073745392b053b896b7b295928597b387b395b354b392b3b98343b1b031
private theorem box14881_12_gram37_checked : box14881_12_gram37.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram37_run (by decide +kernel)

private def box14881_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram36_right.bind (run row14881Orientation.signs 32 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052408194b092b032b0948096b7b295b67595b375b354b3978365738073507340b192b075b853b86397b295928597b387b395b375b392b390b3b093b983b07343b1))).map Grid.toRows)
private def box14881_12_gram38_run0 : Option (Grid 12) := box14881_12_gram38_run0Rows.map Grid.ofRows
private theorem box14881_12_gram38_run0_eq : (box14881_12_gram36_right.bind (run row14881Orientation.signs 32 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052408194b092b032b0948096b7b295b67595b375b354b3978365738073507340b192b075b853b86397b295928597b387b395b375b392b390b3b093b983b07343b1)) = box14881_12_gram38_run0 := by decide +kernel

private def box14881_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram38_run0.bind (run row14881Orientation.signs 32 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052))).map Grid.toRows)
private def box14881_12_gram38_run32 : Option (Grid 12) := box14881_12_gram38_run32Rows.map Grid.ofRows
private theorem box14881_12_gram38_run32_eq : (box14881_12_gram38_run0.bind (run row14881Orientation.signs 32 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052)) = box14881_12_gram38_run32 := by decide +kernel

private def box14881_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram38_run32.bind (run row14881Orientation.signs 12 0x80438462436286426342643242b140b132b02180864064a9))).map Grid.toRows)
private def box14881_12_gram38_run64 : Option (Grid 12) := box14881_12_gram38_run64Rows.map Grid.ofRows
private theorem box14881_12_gram38_run64_eq : (box14881_12_gram38_run32.bind (run row14881Orientation.signs 12 0x80438462436286426342643242b140b132b02180864064a9)) = box14881_12_gram38_run64 := by decide +kernel

private theorem box14881_12_gram38_run : box14881_12_gram36_right.bind (run row14881Orientation.signs 76 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052408194b092b032b0948096b7b295b67595b375b354b3978365738073507340b192b075b853b86397b295928597b387b395b375b392b390b3b093b983b07343b1) = box14881_12_gram38_run64 :=
  run_from_eq row14881Orientation.signs 32 44 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052408194b092b032b0948096b7b295b67595b375b354b3978365738073507340b192b075b853b86397b295928597b387b395b375b392b390b3b093b983b07343b1 box14881_12_gram38_run0_eq (run_from_eq row14881Orientation.signs 32 12 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052 box14881_12_gram38_run32_eq (box14881_12_gram38_run64_eq))

def box14881_12_gram38 : Tree 12 := .close 76 0x80438462436286426342643242b140b132b02180864064a942a996b786b794a6a29682b5b6759675637582b3b6536453b253b0526052653240b194b092b042b032b064a996b7b67596756375819391735073b2536592b052408194b092b032b0948096b7b295b67595b375b354b3978365738073507340b192b075b853b86397b295928597b387b395b375b392b390b3b093b983b07343b1
private theorem box14881_12_gram38_checked : box14881_12_gram38.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram38_run (by decide +kernel)

def box14881_12_gram36 : Tree 12 := .split 2 0x54b151b3 3 11 (-89812360726423) box14881_12_gram37 box14881_12_gram38
private theorem box14881_12_gram36_checked : box14881_12_gram36.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram36_run box14881_12_gram36_left_eq box14881_12_gram36_right_eq box14881_12_gram37_checked box14881_12_gram38_checked

def box14881_12_gram32 : Tree 12 := .split 7 0x819391739783807353b887b3b093 1 11 (108576734848137) box14881_12_gram33 box14881_12_gram36
private theorem box14881_12_gram32_checked : box14881_12_gram32.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram32_run box14881_12_gram32_left_eq box14881_12_gram32_right_eq box14881_12_gram33_checked box14881_12_gram36_checked

private def box14881_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram31_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073))).map Grid.toRows)
private def box14881_12_gram39_run0 : Option (Grid 12) := box14881_12_gram39_run0Rows.map Grid.ofRows
private theorem box14881_12_gram39_run0_eq : (box14881_12_gram31_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073)) = box14881_12_gram39_run0 := by decide +kernel

private theorem box14881_12_gram39_run : box14881_12_gram31_right.bind (run row14881Orientation.signs 4 0x53b8b093b983b073) = box14881_12_gram39_run0 :=
  box14881_12_gram39_run0_eq

private def box14881_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram39_run0 0 0 1 11 (108576734848137) false).map Grid.toRows)
private def box14881_12_gram39_left : Option (Grid 12) := box14881_12_gram39_leftRows.map Grid.ofRows
private theorem box14881_12_gram39_left_eq : splitChild? row14881Orientation.signs box14881_12_gram39_run0 0 0 1 11 (108576734848137) false = box14881_12_gram39_left := by decide +kernel

private def box14881_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram39_run0 0 0 1 11 (108576734848137) true).map Grid.toRows)
private def box14881_12_gram39_right : Option (Grid 12) := box14881_12_gram39_rightRows.map Grid.ofRows
private theorem box14881_12_gram39_right_eq : splitChild? row14881Orientation.signs box14881_12_gram39_run0 0 0 1 11 (108576734848137) true = box14881_12_gram39_right := by decide +kernel

private def box14881_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081))).map Grid.toRows)
private def box14881_12_gram40_run0 : Option (Grid 12) := box14881_12_gram40_run0Rows.map Grid.ofRows
private theorem box14881_12_gram40_run0_eq : (box14881_12_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081)) = box14881_12_gram40_run0 := by decide +kernel

private theorem box14881_12_gram40_run : box14881_12_gram39_left.bind (run row14881Orientation.signs 3 0x30b1b031b081) = box14881_12_gram40_run0 :=
  box14881_12_gram40_run0_eq

def box14881_12_gram40 : Tree 12 := .close 3 0x30b1b031b081
private theorem box14881_12_gram40_checked : box14881_12_gram40.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram40_run (by decide +kernel)

private def box14881_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram39_right.bind (run row14881Orientation.signs 5 0x54b151b874b143b1b081))).map Grid.toRows)
private def box14881_12_gram41_run0 : Option (Grid 12) := box14881_12_gram41_run0Rows.map Grid.ofRows
private theorem box14881_12_gram41_run0_eq : (box14881_12_gram39_right.bind (run row14881Orientation.signs 5 0x54b151b874b143b1b081)) = box14881_12_gram41_run0 := by decide +kernel

private theorem box14881_12_gram41_run : box14881_12_gram39_right.bind (run row14881Orientation.signs 5 0x54b151b874b143b1b081) = box14881_12_gram41_run0 :=
  box14881_12_gram41_run0_eq

private def box14881_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram41_run0 0 0 3 11 (-81091350009491) false).map Grid.toRows)
private def box14881_12_gram41_left : Option (Grid 12) := box14881_12_gram41_leftRows.map Grid.ofRows
private theorem box14881_12_gram41_left_eq : splitChild? row14881Orientation.signs box14881_12_gram41_run0 0 0 3 11 (-81091350009491) false = box14881_12_gram41_left := by decide +kernel

private def box14881_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram41_run0 0 0 3 11 (-81091350009491) true).map Grid.toRows)
private def box14881_12_gram41_right : Option (Grid 12) := box14881_12_gram41_rightRows.map Grid.ofRows
private theorem box14881_12_gram41_right_eq : splitChild? row14881Orientation.signs box14881_12_gram41_run0 0 0 3 11 (-81091350009491) true = box14881_12_gram41_right := by decide +kernel

private def box14881_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram41_left.bind (run row14881Orientation.signs 32 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b032b094802130637551935073b2536592408192b042b032b096b76397b295729595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_12_gram42_run0 : Option (Grid 12) := box14881_12_gram42_run0Rows.map Grid.ofRows
private theorem box14881_12_gram42_run0_eq : (box14881_12_gram41_left.bind (run row14881Orientation.signs 32 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b032b094802130637551935073b2536592408192b042b032b096b76397b295729595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1)) = box14881_12_gram42_run0 := by decide +kernel

private def box14881_12_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram42_run0.bind (run row14881Orientation.signs 26 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b0))).map Grid.toRows)
private def box14881_12_gram42_run32 : Option (Grid 12) := box14881_12_gram42_run32Rows.map Grid.ofRows
private theorem box14881_12_gram42_run32_eq : (box14881_12_gram42_run0.bind (run row14881Orientation.signs 26 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b0)) = box14881_12_gram42_run32 := by decide +kernel

private theorem box14881_12_gram42_run : box14881_12_gram41_left.bind (run row14881Orientation.signs 58 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b032b094802130637551935073b2536592408192b042b032b096b76397b295729595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1) = box14881_12_gram42_run32 :=
  run_from_eq row14881Orientation.signs 32 26 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b032b094802130637551935073b2536592408192b042b032b096b76397b295729595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1 box14881_12_gram42_run0_eq (box14881_12_gram42_run32_eq)

def box14881_12_gram42 : Tree 12 := .close 58 0x421040b994a6217661b4b6536453653242b132b06180218064a996b786b782b56375b653b25365326375615260526532603294b032b094802130637551935073b2536592408192b042b032b096b76397b295729595b375b354b39783807392b053b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_12_gram42_checked : box14881_12_gram42.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram42_run (by decide +kernel)

private def box14881_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram41_right.bind (run row14881Orientation.signs 32 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b253659294b092b042b032b096b77295b675b25365926052b08192b032b096b76397b29595b375b35193978380735073748192b053b8b295928587b395b392b3b983b073))).map Grid.toRows)
private def box14881_12_gram43_run0 : Option (Grid 12) := box14881_12_gram43_run0Rows.map Grid.ofRows
private theorem box14881_12_gram43_run0_eq : (box14881_12_gram41_right.bind (run row14881Orientation.signs 32 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b253659294b092b042b032b096b77295b675b25365926052b08192b032b096b76397b29595b375b35193978380735073748192b053b8b295928587b395b392b3b983b073)) = box14881_12_gram43_run0 := by decide +kernel

private def box14881_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram43_run0.bind (run row14881Orientation.signs 32 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b2536592))).map Grid.toRows)
private def box14881_12_gram43_run32 : Option (Grid 12) := box14881_12_gram43_run32Rows.map Grid.ofRows
private theorem box14881_12_gram43_run32_eq : (box14881_12_gram43_run0.bind (run row14881Orientation.signs 32 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b2536592)) = box14881_12_gram43_run32 := by decide +kernel

private def box14881_12_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram43_run32.bind (run row14881Orientation.signs 8 0x61434362634242b14361618021303210))).map Grid.toRows)
private def box14881_12_gram43_run64 : Option (Grid 12) := box14881_12_gram43_run64Rows.map Grid.ofRows
private theorem box14881_12_gram43_run64_eq : (box14881_12_gram43_run32.bind (run row14881Orientation.signs 8 0x61434362634242b14361618021303210)) = box14881_12_gram43_run64 := by decide +kernel

private theorem box14881_12_gram43_run : box14881_12_gram41_right.bind (run row14881Orientation.signs 72 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b253659294b092b042b032b096b77295b675b25365926052b08192b032b096b76397b29595b375b35193978380735073748192b053b8b295928587b395b392b3b983b073) = box14881_12_gram43_run64 :=
  run_from_eq row14881Orientation.signs 32 40 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b253659294b092b042b032b096b77295b675b25365926052b08192b032b096b76397b29595b375b35193978380735073748192b053b8b295928587b395b392b3b983b073 box14881_12_gram43_run0_eq (run_from_eq row14881Orientation.signs 32 8 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b2536592 box14881_12_gram43_run32_eq (box14881_12_gram43_run64_eq))

def box14881_12_gram43 : Tree 12 := .close 72 0x61434362634242b1436161802130321064a996b786b794a642762176637561b46084b65365326480618064a996b786b7b6756375b653653232b06375b25361526532603232b0218082b56375b253659294b092b042b032b096b77295b675b25365926052b08192b032b096b76397b29595b375b35193978380735073748192b053b8b295928587b395b392b3b983b073
private theorem box14881_12_gram43_checked : box14881_12_gram43.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram43_run (by decide +kernel)

def box14881_12_gram41 : Tree 12 := .split 5 0x54b151b874b143b1b081 3 11 (-81091350009491) box14881_12_gram42 box14881_12_gram43
private theorem box14881_12_gram41_checked : box14881_12_gram41.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram41_run box14881_12_gram41_left_eq box14881_12_gram41_right_eq box14881_12_gram42_checked box14881_12_gram43_checked

def box14881_12_gram39 : Tree 12 := .split 4 0x53b8b093b983b073 1 11 (108576734848137) box14881_12_gram40 box14881_12_gram41
private theorem box14881_12_gram39_checked : box14881_12_gram39.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram39_run box14881_12_gram39_left_eq box14881_12_gram39_right_eq box14881_12_gram40_checked box14881_12_gram41_checked

def box14881_12_gram31 : Tree 12 := .split 0 0x0 3 11 (-85451855367957) box14881_12_gram32 box14881_12_gram39
private theorem box14881_12_gram31_checked : box14881_12_gram31.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram31_run box14881_12_gram31_left_eq box14881_12_gram31_right_eq box14881_12_gram32_checked box14881_12_gram39_checked

private theorem box14881_12_gram44_run : box14881_12_gram30_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram30_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram30_right

private def box14881_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram30_right 0 0 3 11 (-85451855367957) false).map Grid.toRows)
private def box14881_12_gram44_left : Option (Grid 12) := box14881_12_gram44_leftRows.map Grid.ofRows
private theorem box14881_12_gram44_left_eq : splitChild? row14881Orientation.signs box14881_12_gram30_right 0 0 3 11 (-85451855367957) false = box14881_12_gram44_left := by decide +kernel

private def box14881_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram30_right 0 0 3 11 (-85451855367957) true).map Grid.toRows)
private def box14881_12_gram44_right : Option (Grid 12) := box14881_12_gram44_rightRows.map Grid.ofRows
private theorem box14881_12_gram44_right_eq : splitChild? row14881Orientation.signs box14881_12_gram30_right 0 0 3 11 (-85451855367957) true = box14881_12_gram44_right := by decide +kernel

private def box14881_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram44_left.bind (run row14881Orientation.signs 32 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b032b094806375b2536592408184b092b042b032b0b29595b375b354b381939783807392b053b896b76397928597b387b395b392b391b381b3b98343b140b1b031))).map Grid.toRows)
private def box14881_12_gram45_run0 : Option (Grid 12) := box14881_12_gram45_run0Rows.map Grid.ofRows
private theorem box14881_12_gram45_run0_eq : (box14881_12_gram44_left.bind (run row14881Orientation.signs 32 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b032b094806375b2536592408184b092b042b032b0b29595b375b354b381939783807392b053b896b76397928597b387b395b392b391b381b3b98343b140b1b031)) = box14881_12_gram45_run0 := by decide +kernel

private def box14881_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram45_run0.bind (run row14881Orientation.signs 16 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b0))).map Grid.toRows)
private def box14881_12_gram45_run32 : Option (Grid 12) := box14881_12_gram45_run32Rows.map Grid.ofRows
private theorem box14881_12_gram45_run32_eq : (box14881_12_gram45_run0.bind (run row14881Orientation.signs 16 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b0)) = box14881_12_gram45_run32 := by decide +kernel

private theorem box14881_12_gram45_run : box14881_12_gram44_left.bind (run row14881Orientation.signs 48 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b032b094806375b2536592408184b092b042b032b0b29595b375b354b381939783807392b053b896b76397928597b387b395b392b391b381b3b98343b140b1b031) = box14881_12_gram45_run32 :=
  run_from_eq row14881Orientation.signs 32 16 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b032b094806375b2536592408184b092b042b032b0b29595b375b354b381939783807392b053b896b76397928597b387b395b392b391b381b3b98343b140b1b031 box14881_12_gram45_run0_eq (box14881_12_gram45_run32_eq)

def box14881_12_gram45 : Tree 12 := .close 48 0x643242b132b0218064a996b794a682b59675637596a4b6536453b253653294b032b094806375b2536592408184b092b042b032b0b29595b375b354b381939783807392b053b896b76397928597b387b395b392b391b381b3b98343b140b1b031
private theorem box14881_12_gram45_checked : box14881_12_gram45.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram45_run (by decide +kernel)

private def box14881_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram44_right.bind (run row14881Orientation.signs 10 0x519395b375b353b8a5986397928597b395b3b983))).map Grid.toRows)
private def box14881_12_gram46_run0 : Option (Grid 12) := box14881_12_gram46_run0Rows.map Grid.ofRows
private theorem box14881_12_gram46_run0_eq : (box14881_12_gram44_right.bind (run row14881Orientation.signs 10 0x519395b375b353b8a5986397928597b395b3b983)) = box14881_12_gram46_run0 := by decide +kernel

private theorem box14881_12_gram46_run : box14881_12_gram44_right.bind (run row14881Orientation.signs 10 0x519395b375b353b8a5986397928597b395b3b983) = box14881_12_gram46_run0 :=
  box14881_12_gram46_run0_eq

private def box14881_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram46_run0 0 0 1 11 (123458568065599) false).map Grid.toRows)
private def box14881_12_gram46_left : Option (Grid 12) := box14881_12_gram46_leftRows.map Grid.ofRows
private theorem box14881_12_gram46_left_eq : splitChild? row14881Orientation.signs box14881_12_gram46_run0 0 0 1 11 (123458568065599) false = box14881_12_gram46_left := by decide +kernel

private def box14881_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram46_run0 0 0 1 11 (123458568065599) true).map Grid.toRows)
private def box14881_12_gram46_right : Option (Grid 12) := box14881_12_gram46_rightRows.map Grid.ofRows
private theorem box14881_12_gram46_right_eq : splitChild? row14881Orientation.signs box14881_12_gram46_run0 0 0 1 11 (123458568065599) true = box14881_12_gram46_right := by decide +kernel

private def box14881_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram46_left.bind (run row14881Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box14881_12_gram47_run0 : Option (Grid 12) := box14881_12_gram47_run0Rows.map Grid.ofRows
private theorem box14881_12_gram47_run0_eq : (box14881_12_gram46_left.bind (run row14881Orientation.signs 1 0x54b1)) = box14881_12_gram47_run0 := by decide +kernel

private theorem box14881_12_gram47_run : box14881_12_gram46_left.bind (run row14881Orientation.signs 1 0x54b1) = box14881_12_gram47_run0 :=
  box14881_12_gram47_run0_eq

private def box14881_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram47_run0 0 0 3 11 (-81091350009491) false).map Grid.toRows)
private def box14881_12_gram47_left : Option (Grid 12) := box14881_12_gram47_leftRows.map Grid.ofRows
private theorem box14881_12_gram47_left_eq : splitChild? row14881Orientation.signs box14881_12_gram47_run0 0 0 3 11 (-81091350009491) false = box14881_12_gram47_left := by decide +kernel

private def box14881_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram47_run0 0 0 3 11 (-81091350009491) true).map Grid.toRows)
private def box14881_12_gram47_right : Option (Grid 12) := box14881_12_gram47_rightRows.map Grid.ofRows
private theorem box14881_12_gram47_right_eq : splitChild? row14881Orientation.signs box14881_12_gram47_run0 0 0 3 11 (-81091350009491) true = box14881_12_gram47_right := by decide +kernel

private def box14881_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram47_left.bind (run row14881Orientation.signs 32 0x94a6967596a46453653264a996756375653232b06375b253659292b032b096b794b7b29595b375b374b39783745392b053b8b29587b395b354b392b3b98343b1b031))).map Grid.toRows)
private def box14881_12_gram48_run0 : Option (Grid 12) := box14881_12_gram48_run0Rows.map Grid.ofRows
private theorem box14881_12_gram48_run0_eq : (box14881_12_gram47_left.bind (run row14881Orientation.signs 32 0x94a6967596a46453653264a996756375653232b06375b253659292b032b096b794b7b29595b375b374b39783745392b053b8b29587b395b354b392b3b98343b1b031)) = box14881_12_gram48_run0 := by decide +kernel

private def box14881_12_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram48_run0.bind (run row14881Orientation.signs 1 0x94a6))).map Grid.toRows)
private def box14881_12_gram48_run32 : Option (Grid 12) := box14881_12_gram48_run32Rows.map Grid.ofRows
private theorem box14881_12_gram48_run32_eq : (box14881_12_gram48_run0.bind (run row14881Orientation.signs 1 0x94a6)) = box14881_12_gram48_run32 := by decide +kernel

private theorem box14881_12_gram48_run : box14881_12_gram47_left.bind (run row14881Orientation.signs 33 0x94a6967596a46453653264a996756375653232b06375b253659292b032b096b794b7b29595b375b374b39783745392b053b8b29587b395b354b392b3b98343b1b031) = box14881_12_gram48_run32 :=
  run_from_eq row14881Orientation.signs 32 1 0x94a6967596a46453653264a996756375653232b06375b253659292b032b096b794b7b29595b375b374b39783745392b053b8b29587b395b354b392b3b98343b1b031 box14881_12_gram48_run0_eq (box14881_12_gram48_run32_eq)

def box14881_12_gram48 : Tree 12 := .close 33 0x94a6967596a46453653264a996756375653232b06375b253659292b032b096b794b7b29595b375b374b39783745392b053b8b29587b395b354b392b3b98343b1b031
private theorem box14881_12_gram48_checked : box14881_12_gram48.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box14881_12_gram48_run (by decide +kernel)

private def box14881_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram47_right.bind (run row14881Orientation.signs 32 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375b253653232b06375b253659294b092b032b096b7b295b675659292b096b76397b29595b375b354b3978392b053b8b295928587b395b392b3b093b983b07343b1))).map Grid.toRows)
private def box14881_12_gram49_run0 : Option (Grid 12) := box14881_12_gram49_run0Rows.map Grid.ofRows
private theorem box14881_12_gram49_run0_eq : (box14881_12_gram47_right.bind (run row14881Orientation.signs 32 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375b253653232b06375b253659294b092b032b096b7b295b675659292b096b76397b29595b375b354b3978392b053b8b295928587b395b392b3b093b983b07343b1)) = box14881_12_gram49_run0 := by decide +kernel

private def box14881_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram49_run0.bind (run row14881Orientation.signs 23 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375))).map Grid.toRows)
private def box14881_12_gram49_run32 : Option (Grid 12) := box14881_12_gram49_run32Rows.map Grid.ofRows
private theorem box14881_12_gram49_run32_eq : (box14881_12_gram49_run0.bind (run row14881Orientation.signs 23 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375)) = box14881_12_gram49_run32 := by decide +kernel

private theorem box14881_12_gram49_run : box14881_12_gram47_right.bind (run row14881Orientation.signs 55 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375b253653232b06375b253659294b092b032b096b7b295b675659292b096b76397b29595b375b354b3978392b053b8b295928587b395b392b3b093b983b07343b1) = box14881_12_gram49_run32 :=
  run_from_eq row14881Orientation.signs 32 23 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375b253653232b06375b253659294b092b032b096b7b295b675659292b096b76397b29595b375b354b3978392b053b8b295928587b395b392b3b093b983b07343b1 box14881_12_gram49_run0_eq (box14881_12_gram49_run32_eq)

def box14881_12_gram49 : Tree 12 := .close 55 0x40b994a696a46453653264a996b794a66375b6536453653264a996b76375b653653232b06375b253653232b06375b253653232b06375b253659294b092b032b096b7b295b675659292b096b76397b29595b375b354b3978392b053b8b295928587b395b392b3b093b983b07343b1
private theorem box14881_12_gram49_checked : box14881_12_gram49.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram49_run (by decide +kernel)

def box14881_12_gram47 : Tree 12 := .split 1 0x54b1 3 11 (-81091350009491) box14881_12_gram48 box14881_12_gram49
private theorem box14881_12_gram47_checked : box14881_12_gram47.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram47_run box14881_12_gram47_left_eq box14881_12_gram47_right_eq box14881_12_gram48_checked box14881_12_gram49_checked

private def box14881_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram46_right.bind (run row14881Orientation.signs 32 0x42a992b794a672a6a276a795a295967596a46453a543a592653242b192b021b0a276a795a3956375b2537253a592659292b042b032b096b7a29592b3b253a54332b0b295a39494b092b054b390b343b140b1b031))).map Grid.toRows)
private def box14881_12_gram50_run0 : Option (Grid 12) := box14881_12_gram50_run0Rows.map Grid.ofRows
private theorem box14881_12_gram50_run0_eq : (box14881_12_gram46_right.bind (run row14881Orientation.signs 32 0x42a992b794a672a6a276a795a295967596a46453a543a592653242b192b021b0a276a795a3956375b2537253a592659292b042b032b096b7a29592b3b253a54332b0b295a39494b092b054b390b343b140b1b031)) = box14881_12_gram50_run0 := by decide +kernel

private def box14881_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram50_run0.bind (run row14881Orientation.signs 10 0x42a992b794a672a6a276a795a295967596a46453))).map Grid.toRows)
private def box14881_12_gram50_run32 : Option (Grid 12) := box14881_12_gram50_run32Rows.map Grid.ofRows
private theorem box14881_12_gram50_run32_eq : (box14881_12_gram50_run0.bind (run row14881Orientation.signs 10 0x42a992b794a672a6a276a795a295967596a46453)) = box14881_12_gram50_run32 := by decide +kernel

private theorem box14881_12_gram50_run : box14881_12_gram46_right.bind (run row14881Orientation.signs 42 0x42a992b794a672a6a276a795a295967596a46453a543a592653242b192b021b0a276a795a3956375b2537253a592659292b042b032b096b7a29592b3b253a54332b0b295a39494b092b054b390b343b140b1b031) = box14881_12_gram50_run32 :=
  run_from_eq row14881Orientation.signs 32 10 0x42a992b794a672a6a276a795a295967596a46453a543a592653242b192b021b0a276a795a3956375b2537253a592659292b042b032b096b7a29592b3b253a54332b0b295a39494b092b054b390b343b140b1b031 box14881_12_gram50_run0_eq (box14881_12_gram50_run32_eq)

def box14881_12_gram50 : Tree 12 := .close 42 0x42a992b794a672a6a276a795a295967596a46453a543a592653242b192b021b0a276a795a3956375b2537253a592659292b042b032b096b7a29592b3b253a54332b0b295a39494b092b054b390b343b140b1b031
private theorem box14881_12_gram50_checked : box14881_12_gram50.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box14881_12_gram50_run (by decide +kernel)

def box14881_12_gram46 : Tree 12 := .split 10 0x519395b375b353b8a5986397928597b395b3b983 1 11 (123458568065599) box14881_12_gram47 box14881_12_gram50
private theorem box14881_12_gram46_checked : box14881_12_gram46.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram44_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram46_run box14881_12_gram46_left_eq box14881_12_gram46_right_eq box14881_12_gram47_checked box14881_12_gram50_checked

def box14881_12_gram44 : Tree 12 := .split 0 0x0 3 11 (-85451855367957) box14881_12_gram45 box14881_12_gram46
private theorem box14881_12_gram44_checked : box14881_12_gram44.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box14881_12_gram44_run box14881_12_gram44_left_eq box14881_12_gram44_right_eq box14881_12_gram45_checked box14881_12_gram46_checked

def box14881_12_gram30 : Tree 12 := .split 0 0x0 1 11 (116017651456868) box14881_12_gram31 box14881_12_gram44
theorem box14881_12_gram30_checked : box14881_12_gram30.checkToFrom row14881Orientation.signs (fun _ => false) box14881_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box14881_12_gram30_run box14881_12_gram30_left_eq box14881_12_gram30_right_eq box14881_12_gram31_checked box14881_12_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
