module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box00.Bounds

/-! # Gram checks for row 27785 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27785_0_gram10_run : box27785_0_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_0_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_0_gram0_right

private def box27785_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram0_right 0 0 3 4 (122461523356815) false).map Grid.toRows)
private def box27785_0_gram10_left : Option (Grid 12) := box27785_0_gram10_leftRows.map Grid.ofRows
private theorem box27785_0_gram10_left_eq : splitChild? row27785Orientation.signs box27785_0_gram0_right 0 0 3 4 (122461523356815) false = box27785_0_gram10_left := by decide +kernel

private def box27785_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram0_right 0 0 3 4 (122461523356815) true).map Grid.toRows)
private def box27785_0_gram10_right : Option (Grid 12) := box27785_0_gram10_rightRows.map Grid.ofRows
private theorem box27785_0_gram10_right_eq : splitChild? row27785Orientation.signs box27785_0_gram0_right 0 0 3 4 (122461523356815) true = box27785_0_gram10_right := by decide +kernel

private def box27785_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram10_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_0_gram11_run0 : Option (Grid 12) := box27785_0_gram11_run0Rows.map Grid.ofRows
private theorem box27785_0_gram11_run0_eq : (box27785_0_gram10_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_0_gram11_run0 := by decide +kernel

private theorem box27785_0_gram11_run : box27785_0_gram10_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_0_gram11_run0 :=
  box27785_0_gram11_run0_eq

private def box27785_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram11_run0 0 0 4 8 (-59664643829556) false).map Grid.toRows)
private def box27785_0_gram11_left : Option (Grid 12) := box27785_0_gram11_leftRows.map Grid.ofRows
private theorem box27785_0_gram11_left_eq : splitChild? row27785Orientation.signs box27785_0_gram11_run0 0 0 4 8 (-59664643829556) false = box27785_0_gram11_left := by decide +kernel

private def box27785_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram11_run0 0 0 4 8 (-59664643829556) true).map Grid.toRows)
private def box27785_0_gram11_right : Option (Grid 12) := box27785_0_gram11_rightRows.map Grid.ofRows
private theorem box27785_0_gram11_right_eq : splitChild? row27785Orientation.signs box27785_0_gram11_run0 0 0 4 8 (-59664643829556) true = box27785_0_gram11_right := by decide +kernel

private theorem box27785_0_gram12_run : box27785_0_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_0_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_0_gram11_left

private def box27785_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram11_left 0 0 3 4 (81613625512499) false).map Grid.toRows)
private def box27785_0_gram12_left : Option (Grid 12) := box27785_0_gram12_leftRows.map Grid.ofRows
private theorem box27785_0_gram12_left_eq : splitChild? row27785Orientation.signs box27785_0_gram11_left 0 0 3 4 (81613625512499) false = box27785_0_gram12_left := by decide +kernel

private def box27785_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram11_left 0 0 3 4 (81613625512499) true).map Grid.toRows)
private def box27785_0_gram12_right : Option (Grid 12) := box27785_0_gram12_rightRows.map Grid.ofRows
private theorem box27785_0_gram12_right_eq : splitChild? row27785Orientation.signs box27785_0_gram11_left 0 0 3 4 (81613625512499) true = box27785_0_gram12_right := by decide +kernel

private def box27785_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram12_left.bind (run row27785Orientation.signs 10 0x53a885a4a354845385434351534185a454a35431))).map Grid.toRows)
private def box27785_0_gram13_run0 : Option (Grid 12) := box27785_0_gram13_run0Rows.map Grid.ofRows
private theorem box27785_0_gram13_run0_eq : (box27785_0_gram12_left.bind (run row27785Orientation.signs 10 0x53a885a4a354845385434351534185a454a35431)) = box27785_0_gram13_run0 := by decide +kernel

private theorem box27785_0_gram13_run : box27785_0_gram12_left.bind (run row27785Orientation.signs 10 0x53a885a4a354845385434351534185a454a35431) = box27785_0_gram13_run0 :=
  box27785_0_gram13_run0_eq

def box27785_0_gram13 : Tree 12 := .close 10 0x53a885a4a354845385434351534185a454a35431
private theorem box27785_0_gram13_checked : box27785_0_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram13_run (by decide +kernel)

private def box27785_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143))).map Grid.toRows)
private def box27785_0_gram14_run0 : Option (Grid 12) := box27785_0_gram14_run0Rows.map Grid.ofRows
private theorem box27785_0_gram14_run0_eq : (box27785_0_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143)) = box27785_0_gram14_run0 := by decide +kernel

private theorem box27785_0_gram14_run : box27785_0_gram12_right.bind (run row27785Orientation.signs 3 0xb384a1939143) = box27785_0_gram14_run0 :=
  box27785_0_gram14_run0_eq

private def box27785_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram14_run0 0 0 4 8 (-82692026707379) false).map Grid.toRows)
private def box27785_0_gram14_left : Option (Grid 12) := box27785_0_gram14_leftRows.map Grid.ofRows
private theorem box27785_0_gram14_left_eq : splitChild? row27785Orientation.signs box27785_0_gram14_run0 0 0 4 8 (-82692026707379) false = box27785_0_gram14_left := by decide +kernel

private def box27785_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram14_run0 0 0 4 8 (-82692026707379) true).map Grid.toRows)
private def box27785_0_gram14_right : Option (Grid 12) := box27785_0_gram14_rightRows.map Grid.ofRows
private theorem box27785_0_gram14_right_eq : splitChild? row27785Orientation.signs box27785_0_gram14_run0 0 0 4 8 (-82692026707379) true = box27785_0_gram14_right := by decide +kernel

private def box27785_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram14_left.bind (run row27785Orientation.signs 7 0x75a471a4a784b184a184b0838043))).map Grid.toRows)
private def box27785_0_gram15_run0 : Option (Grid 12) := box27785_0_gram15_run0Rows.map Grid.ofRows
private theorem box27785_0_gram15_run0_eq : (box27785_0_gram14_left.bind (run row27785Orientation.signs 7 0x75a471a4a784b184a184b0838043)) = box27785_0_gram15_run0 := by decide +kernel

private theorem box27785_0_gram15_run : box27785_0_gram14_left.bind (run row27785Orientation.signs 7 0x75a471a4a784b184a184b0838043) = box27785_0_gram15_run0 :=
  box27785_0_gram15_run0_eq

private def box27785_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram15_run0 0 0 3 4 (102037574434657) false).map Grid.toRows)
private def box27785_0_gram15_left : Option (Grid 12) := box27785_0_gram15_leftRows.map Grid.ofRows
private theorem box27785_0_gram15_left_eq : splitChild? row27785Orientation.signs box27785_0_gram15_run0 0 0 3 4 (102037574434657) false = box27785_0_gram15_left := by decide +kernel

private def box27785_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram15_run0 0 0 3 4 (102037574434657) true).map Grid.toRows)
private def box27785_0_gram15_right : Option (Grid 12) := box27785_0_gram15_rightRows.map Grid.ofRows
private theorem box27785_0_gram15_right_eq : splitChild? row27785Orientation.signs box27785_0_gram15_run0 0 0 3 4 (102037574434657) true = box27785_0_gram15_right := by decide +kernel

private def box27785_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram15_left.bind (run row27785Orientation.signs 32 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b24042b773b442b0b490b340b072b7a8ba84b490b072b7a8ba40b0435031b490b0435043b0725341b49075a473a470a4b08454a3b493a04390438043a04154314031))).map Grid.toRows)
private def box27785_0_gram16_run0 : Option (Grid 12) := box27785_0_gram16_run0Rows.map Grid.ofRows
private theorem box27785_0_gram16_run0_eq : (box27785_0_gram15_left.bind (run row27785Orientation.signs 32 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b24042b773b442b0b490b340b072b7a8ba84b490b072b7a8ba40b0435031b490b0435043b0725341b49075a473a470a4b08454a3b493a04390438043a04154314031)) = box27785_0_gram16_run0 := by decide +kernel

private def box27785_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram16_run0.bind (run row27785Orientation.signs 32 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b240))).map Grid.toRows)
private def box27785_0_gram16_run32 : Option (Grid 12) := box27785_0_gram16_run32Rows.map Grid.ofRows
private theorem box27785_0_gram16_run32_eq : (box27785_0_gram16_run0.bind (run row27785Orientation.signs 32 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b240)) = box27785_0_gram16_run32 := by decide +kernel

private theorem box27785_0_gram16_run : box27785_0_gram15_left.bind (run row27785Orientation.signs 64 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b24042b773b442b0b490b340b072b7a8ba84b490b072b7a8ba40b0435031b490b0435043b0725341b49075a473a470a4b08454a3b493a04390438043a04154314031) = box27785_0_gram16_run32 :=
  run_from_eq row27785Orientation.signs 32 32 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b24042b773b442b0b490b340b072b7a8ba84b490b072b7a8ba40b0435031b490b0435043b0725341b49075a473a470a4b08454a3b493a04390438043a04154314031 box27785_0_gram16_run0_eq (box27785_0_gram16_run32_eq)

private def box27785_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram16_run32 0 0 4 8 (-94205718146290) false).map Grid.toRows)
private def box27785_0_gram16_left : Option (Grid 12) := box27785_0_gram16_leftRows.map Grid.ofRows
private theorem box27785_0_gram16_left_eq : splitChild? row27785Orientation.signs box27785_0_gram16_run32 0 0 4 8 (-94205718146290) false = box27785_0_gram16_left := by decide +kernel

private def box27785_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram16_run32 0 0 4 8 (-94205718146290) true).map Grid.toRows)
private def box27785_0_gram16_right : Option (Grid 12) := box27785_0_gram16_rightRows.map Grid.ofRows
private theorem box27785_0_gram16_right_eq : splitChild? row27785Orientation.signs box27785_0_gram16_run32 0 0 4 8 (-94205718146290) true = box27785_0_gram16_right := by decide +kernel

private def box27785_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram16_left.bind (run row27785Orientation.signs 12 0x21858275217585a475a471a4a784a18452a3753282713210))).map Grid.toRows)
private def box27785_0_gram17_run0 : Option (Grid 12) := box27785_0_gram17_run0Rows.map Grid.ofRows
private theorem box27785_0_gram17_run0_eq : (box27785_0_gram16_left.bind (run row27785Orientation.signs 12 0x21858275217585a475a471a4a784a18452a3753282713210)) = box27785_0_gram17_run0 := by decide +kernel

private theorem box27785_0_gram17_run : box27785_0_gram16_left.bind (run row27785Orientation.signs 12 0x21858275217585a475a471a4a784a18452a3753282713210) = box27785_0_gram17_run0 :=
  box27785_0_gram17_run0_eq

def box27785_0_gram17 : Tree 12 := .close 12 0x21858275217585a475a471a4a784a18452a3753282713210
private theorem box27785_0_gram17_checked : box27785_0_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram17_run (by decide +kernel)

private def box27785_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram16_right.bind (run row27785Orientation.signs 17 0x715275325271214042a882a7327575a471a4a7847384a184a2537352753282713210))).map Grid.toRows)
private def box27785_0_gram18_run0 : Option (Grid 12) := box27785_0_gram18_run0Rows.map Grid.ofRows
private theorem box27785_0_gram18_run0_eq : (box27785_0_gram16_right.bind (run row27785Orientation.signs 17 0x715275325271214042a882a7327575a471a4a7847384a184a2537352753282713210)) = box27785_0_gram18_run0 := by decide +kernel

private theorem box27785_0_gram18_run : box27785_0_gram16_right.bind (run row27785Orientation.signs 17 0x715275325271214042a882a7327575a471a4a7847384a184a2537352753282713210) = box27785_0_gram18_run0 :=
  box27785_0_gram18_run0_eq

def box27785_0_gram18 : Tree 12 := .close 17 0x715275325271214042a882a7327575a471a4a7847384a184a2537352753282713210
private theorem box27785_0_gram18_checked : box27785_0_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram18_run (by decide +kernel)

def box27785_0_gram16 : Tree 12 := .split 64 0x52b6a27452a32150b240321042b752b6b27652a3a253b543a25142b0b49052a376b2b072a2512150b24042b752b6b276a2745273b54376b242b03270b340b24042b773b442b0b490b340b072b7a8ba84b490b072b7a8ba40b0435031b490b0435043b0725341b49075a473a470a4b08454a3b493a04390438043a04154314031 4 8 (-94205718146290) box27785_0_gram17 box27785_0_gram18
private theorem box27785_0_gram16_checked : box27785_0_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram16_run box27785_0_gram16_left_eq box27785_0_gram16_right_eq box27785_0_gram17_checked box27785_0_gram18_checked

private def box27785_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram15_right.bind (run row27785Orientation.signs 32 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b775b6b27676b2b240b7a842b7b541b490ba40b072b7a871a4ba7475a3b193a193b043b490a94070a4b3847384b084a08454a3b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_0_gram19_run0 : Option (Grid 12) := box27785_0_gram19_run0Rows.map Grid.ofRows
private theorem box27785_0_gram19_run0_eq : (box27785_0_gram15_right.bind (run row27785Orientation.signs 32 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b775b6b27676b2b240b7a842b7b541b490ba40b072b7a871a4ba7475a3b193a193b043b490a94070a4b3847384b084a08454a3b0839143a04390438043a0414031)) = box27785_0_gram19_run0 := by decide +kernel

private def box27785_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram19_run0.bind (run row27785Orientation.signs 16 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b7))).map Grid.toRows)
private def box27785_0_gram19_run32 : Option (Grid 12) := box27785_0_gram19_run32Rows.map Grid.ofRows
private theorem box27785_0_gram19_run32_eq : (box27785_0_gram19_run0.bind (run row27785Orientation.signs 16 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b7)) = box27785_0_gram19_run32 := by decide +kernel

private theorem box27785_0_gram19_run : box27785_0_gram15_right.bind (run row27785Orientation.signs 48 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b775b6b27676b2b240b7a842b7b541b490ba40b072b7a871a4ba7475a3b193a193b043b490a94070a4b3847384b084a08454a3b0839143a04390438043a0414031) = box27785_0_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b775b6b27676b2b240b7a842b7b541b490ba40b072b7a871a4ba7475a3b193a193b043b490a94070a4b3847384b084a08454a3b0839143a04390438043a0414031 box27785_0_gram19_run0_eq (box27785_0_gram19_run32_eq)

def box27785_0_gram19 : Tree 12 := .close 48 0x5372735252b6b571b24042b77532b49052b6b276527376b2b072b571b24042b775b6b27676b2b240b7a842b7b541b490ba40b072b7a871a4ba7475a3b193a193b043b490a94070a4b3847384b084a08454a3b0839143a04390438043a0414031
private theorem box27785_0_gram19_checked : box27785_0_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram19_run (by decide +kernel)

def box27785_0_gram15 : Tree 12 := .split 7 0x75a471a4a784b184a184b0838043 3 4 (102037574434657) box27785_0_gram16 box27785_0_gram19
private theorem box27785_0_gram15_checked : box27785_0_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram15_run box27785_0_gram15_left_eq box27785_0_gram15_right_eq box27785_0_gram16_checked box27785_0_gram19_checked

private def box27785_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram14_right.bind (run row27785Orientation.signs 4 0xa184a187a784b184))).map Grid.toRows)
private def box27785_0_gram20_run0 : Option (Grid 12) := box27785_0_gram20_run0Rows.map Grid.ofRows
private theorem box27785_0_gram20_run0_eq : (box27785_0_gram14_right.bind (run row27785Orientation.signs 4 0xa184a187a784b184)) = box27785_0_gram20_run0 := by decide +kernel

private theorem box27785_0_gram20_run : box27785_0_gram14_right.bind (run row27785Orientation.signs 4 0xa184a187a784b184) = box27785_0_gram20_run0 :=
  box27785_0_gram20_run0_eq

private def box27785_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram20_run0 0 0 3 4 (102037574434657) false).map Grid.toRows)
private def box27785_0_gram20_left : Option (Grid 12) := box27785_0_gram20_leftRows.map Grid.ofRows
private theorem box27785_0_gram20_left_eq : splitChild? row27785Orientation.signs box27785_0_gram20_run0 0 0 3 4 (102037574434657) false = box27785_0_gram20_left := by decide +kernel

private def box27785_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram20_run0 0 0 3 4 (102037574434657) true).map Grid.toRows)
private def box27785_0_gram20_right : Option (Grid 12) := box27785_0_gram20_rightRows.map Grid.ofRows
private theorem box27785_0_gram20_right_eq : splitChild? row27785Orientation.signs box27785_0_gram20_run0 0 0 3 4 (102037574434657) true = box27785_0_gram20_right := by decide +kernel

private def box27785_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram20_left.bind (run row27785Orientation.signs 32 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b5936072b281827195415341218085a475a470a454a3819398438271a05121808270984070a450a4a384a184a084b193b08391438143a04390438043a04154314031))).map Grid.toRows)
private def box27785_0_gram21_run0 : Option (Grid 12) := box27785_0_gram21_run0Rows.map Grid.ofRows
private theorem box27785_0_gram21_run0_eq : (box27785_0_gram20_left.bind (run row27785Orientation.signs 32 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b5936072b281827195415341218085a475a470a454a3819398438271a05121808270984070a450a4a384a184a084b193b08391438143a04390438043a04154314031)) = box27785_0_gram21_run0 := by decide +kernel

private def box27785_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram21_run0.bind (run row27785Orientation.signs 20 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b593))).map Grid.toRows)
private def box27785_0_gram21_run32 : Option (Grid 12) := box27785_0_gram21_run32Rows.map Grid.ofRows
private theorem box27785_0_gram21_run32_eq : (box27785_0_gram21_run0.bind (run row27785Orientation.signs 20 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b593)) = box27785_0_gram21_run32 := by decide +kernel

private theorem box27785_0_gram21_run : box27785_0_gram20_left.bind (run row27785Orientation.signs 52 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b5936072b281827195415341218085a475a470a454a3819398438271a05121808270984070a450a4a384a184a084b193b08391438143a04390438043a04154314031) = box27785_0_gram21_run32 :=
  run_from_eq row27785Orientation.signs 32 20 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b5936072b281827195415341218085a475a470a454a3819398438271a05121808270984070a450a4a384a184a084b193b08391438143a04390438043a04154314031 box27785_0_gram21_run0_eq (box27785_0_gram21_run32_eq)

def box27785_0_gram21 : Tree 12 := .close 52 0x715252717521752052b6b58452718521b490752052b6b0626052b281528182715031218052b6b5936072b281827195415341218085a475a470a454a3819398438271a05121808270984070a450a4a384a184a084b193b08391438143a04390438043a04154314031
private theorem box27785_0_gram21_checked : box27785_0_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram21_run (by decide +kernel)

private def box27785_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram20_right.bind (run row27785Orientation.signs 17 0xb490b193b043b072b49070a4b384b08454a3b493b0839143a04390438043a0414031))).map Grid.toRows)
private def box27785_0_gram22_run0 : Option (Grid 12) := box27785_0_gram22_run0Rows.map Grid.ofRows
private theorem box27785_0_gram22_run0_eq : (box27785_0_gram20_right.bind (run row27785Orientation.signs 17 0xb490b193b043b072b49070a4b384b08454a3b493b0839143a04390438043a0414031)) = box27785_0_gram22_run0 := by decide +kernel

private theorem box27785_0_gram22_run : box27785_0_gram20_right.bind (run row27785Orientation.signs 17 0xb490b193b043b072b49070a4b384b08454a3b493b0839143a04390438043a0414031) = box27785_0_gram22_run0 :=
  box27785_0_gram22_run0_eq

private def box27785_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram22_run0 0 0 4 8 (-71178335268468) false).map Grid.toRows)
private def box27785_0_gram22_left : Option (Grid 12) := box27785_0_gram22_leftRows.map Grid.ofRows
private theorem box27785_0_gram22_left_eq : splitChild? row27785Orientation.signs box27785_0_gram22_run0 0 0 4 8 (-71178335268468) false = box27785_0_gram22_left := by decide +kernel

private def box27785_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram22_run0 0 0 4 8 (-71178335268468) true).map Grid.toRows)
private def box27785_0_gram22_right : Option (Grid 12) := box27785_0_gram22_rightRows.map Grid.ofRows
private theorem box27785_0_gram22_right_eq : splitChild? row27785Orientation.signs box27785_0_gram22_run0 0 0 4 8 (-71178335268468) true = box27785_0_gram22_right := by decide +kernel

private def box27785_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram22_left.bind (run row27785Orientation.signs 14 0xb49064b7b072b490b7a8ba84ba74b0726072984075a470a4a784a084))).map Grid.toRows)
private def box27785_0_gram23_run0 : Option (Grid 12) := box27785_0_gram23_run0Rows.map Grid.ofRows
private theorem box27785_0_gram23_run0_eq : (box27785_0_gram22_left.bind (run row27785Orientation.signs 14 0xb49064b7b072b490b7a8ba84ba74b0726072984075a470a4a784a084)) = box27785_0_gram23_run0 := by decide +kernel

private theorem box27785_0_gram23_run : box27785_0_gram22_left.bind (run row27785Orientation.signs 14 0xb49064b7b072b490b7a8ba84ba74b0726072984075a470a4a784a084) = box27785_0_gram23_run0 :=
  box27785_0_gram23_run0_eq

private def box27785_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram23_run0 0 0 3 4 (112249548895736) false).map Grid.toRows)
private def box27785_0_gram23_left : Option (Grid 12) := box27785_0_gram23_leftRows.map Grid.ofRows
private theorem box27785_0_gram23_left_eq : splitChild? row27785Orientation.signs box27785_0_gram23_run0 0 0 3 4 (112249548895736) false = box27785_0_gram23_left := by decide +kernel

private def box27785_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram23_run0 0 0 3 4 (112249548895736) true).map Grid.toRows)
private def box27785_0_gram23_right : Option (Grid 12) := box27785_0_gram23_rightRows.map Grid.ofRows
private theorem box27785_0_gram23_right_eq : splitChild? row27785Orientation.signs box27785_0_gram23_run0 0 0 3 4 (112249548895736) true = box27785_0_gram23_right := by decide +kernel

private def box27785_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram23_left.bind (run row27785Orientation.signs 25 0xb176617575a471a4b18454a3a193b4906150a940762060b470a450a4a384b084a084819398439143a0439043804354314031))).map Grid.toRows)
private def box27785_0_gram24_run0 : Option (Grid 12) := box27785_0_gram24_run0Rows.map Grid.ofRows
private theorem box27785_0_gram24_run0_eq : (box27785_0_gram23_left.bind (run row27785Orientation.signs 25 0xb176617575a471a4b18454a3a193b4906150a940762060b470a450a4a384b084a084819398439143a0439043804354314031)) = box27785_0_gram24_run0 := by decide +kernel

private theorem box27785_0_gram24_run : box27785_0_gram23_left.bind (run row27785Orientation.signs 25 0xb176617575a471a4b18454a3a193b4906150a940762060b470a450a4a384b084a084819398439143a0439043804354314031) = box27785_0_gram24_run0 :=
  box27785_0_gram24_run0_eq

def box27785_0_gram24 : Tree 12 := .close 25 0xb176617575a471a4b18454a3a193b4906150a940762060b470a450a4a384b084a084819398439143a0439043804354314031
private theorem box27785_0_gram24_checked : box27785_0_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram24_run (by decide +kernel)

private def box27785_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram23_right.bind (run row27785Orientation.signs 32 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620a3b8b7a864b752b697b460b4b394b384b0845273b0726072b571b4903270ba4064b761a571a470a47384b184a184b084a084b193a1939143a043904380434031))).map Grid.toRows)
private def box27785_0_gram25_run0 : Option (Grid 12) := box27785_0_gram25_run0Rows.map Grid.ofRows
private theorem box27785_0_gram25_run0_eq : (box27785_0_gram23_right.bind (run row27785Orientation.signs 32 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620a3b8b7a864b752b697b460b4b394b384b0845273b0726072b571b4903270ba4064b761a571a470a47384b184a184b084a084b193a1939143a043904380434031)) = box27785_0_gram25_run0 := by decide +kernel

private def box27785_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram25_run0.bind (run row27785Orientation.signs 18 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620))).map Grid.toRows)
private def box27785_0_gram25_run32 : Option (Grid 12) := box27785_0_gram25_run32Rows.map Grid.ofRows
private theorem box27785_0_gram25_run32_eq : (box27785_0_gram25_run0.bind (run row27785Orientation.signs 18 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620)) = box27785_0_gram25_run32 := by decide +kernel

private theorem box27785_0_gram25_run : box27785_0_gram23_right.bind (run row27785Orientation.signs 50 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620a3b8b7a864b752b697b460b4b394b384b0845273b0726072b571b4903270ba4064b761a571a470a47384b184a184b084a084b193a1939143a043904380434031) = box27785_0_gram25_run32 :=
  run_from_eq row27785Orientation.signs 32 18 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620a3b8b7a864b752b697b460b4b394b384b0845273b0726072b571b4903270ba4064b761a571a470a47384b184a184b084a084b193a1939143a043904380434031 box27785_0_gram25_run0_eq (box27785_0_gram25_run32_eq)

def box27785_0_gram25 : Tree 12 := .close 50 0x76517621216061b721b775b6b276b176617560b47194b08475a3b193b0727532b4907620a3b8b7a864b752b697b460b4b394b384b0845273b0726072b571b4903270ba4064b761a571a470a47384b184a184b084a084b193a1939143a043904380434031
private theorem box27785_0_gram25_checked : box27785_0_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram25_run (by decide +kernel)

def box27785_0_gram23 : Tree 12 := .split 14 0xb49064b7b072b490b7a8ba84ba74b0726072984075a470a4a784a084 3 4 (112249548895736) box27785_0_gram24 box27785_0_gram25
private theorem box27785_0_gram23_checked : box27785_0_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram23_run box27785_0_gram23_left_eq box27785_0_gram23_right_eq box27785_0_gram24_checked box27785_0_gram25_checked

private def box27785_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram22_right.bind (run row27785Orientation.signs 32 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193a193a27376b2b07260726481b571b2718271b490218082703270a940a28775a473a471a470a450a4a784b384a3847384b184a184b084a0848193984380439840))).map Grid.toRows)
private def box27785_0_gram26_run0 : Option (Grid 12) := box27785_0_gram26_run0Rows.map Grid.ofRows
private theorem box27785_0_gram26_run0_eq : (box27785_0_gram22_right.bind (run row27785Orientation.signs 32 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193a193a27376b2b07260726481b571b2718271b490218082703270a940a28775a473a471a470a450a4a784b384a3847384b184a184b084a0848193984380439840)) = box27785_0_gram26_run0 := by decide +kernel

private def box27785_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram26_run0.bind (run row27785Orientation.signs 32 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193))).map Grid.toRows)
private def box27785_0_gram26_run32 : Option (Grid 12) := box27785_0_gram26_run32Rows.map Grid.ofRows
private theorem box27785_0_gram26_run32_eq : (box27785_0_gram26_run0.bind (run row27785Orientation.signs 32 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193)) = box27785_0_gram26_run32 := by decide +kernel

private def box27785_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram26_run32.bind (run row27785Orientation.signs 27 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2))).map Grid.toRows)
private def box27785_0_gram26_run64 : Option (Grid 12) := box27785_0_gram26_run64Rows.map Grid.ofRows
private theorem box27785_0_gram26_run64_eq : (box27785_0_gram26_run32.bind (run row27785Orientation.signs 27 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2)) = box27785_0_gram26_run64 := by decide +kernel

private theorem box27785_0_gram26_run : box27785_0_gram22_right.bind (run row27785Orientation.signs 91 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193a193a27376b2b07260726481b571b2718271b490218082703270a940a28775a473a471a470a450a4a784b384a3847384b184a184b084a0848193984380439840) = box27785_0_gram26_run64 :=
  run_from_eq row27785Orientation.signs 32 59 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193a193a27376b2b07260726481b571b2718271b490218082703270a940a28775a473a471a470a450a4a784b384a3847384b184a184b084a0848193984380439840 box27785_0_gram26_run0_eq (run_from_eq row27785Orientation.signs 32 27 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193 box27785_0_gram26_run32_eq (box27785_0_gram26_run64_eq))

def box27785_0_gram26 : Tree 12 := .close 91 0x21b52185b175b26585b4b18475a352a3a273b56273527532b281b571b490214042a882a752b6b276b175b08452a3b193a273a25376b2b0627532b571b271b490327052b6b27660b470a4b384b184b08475a376b2b0727532b571b271a0515341b490218052b6b27685a471a4b08475a354a352a3b193a193a27376b2b07260726481b571b2718271b490218082703270a940a28775a473a471a470a450a4a784b384a3847384b184a184b084a0848193984380439840
private theorem box27785_0_gram26_checked : box27785_0_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram26_run (by decide +kernel)

def box27785_0_gram22 : Tree 12 := .split 17 0xb490b193b043b072b49070a4b384b08454a3b493b0839143a04390438043a0414031 4 8 (-71178335268468) box27785_0_gram23 box27785_0_gram26
private theorem box27785_0_gram22_checked : box27785_0_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram22_run box27785_0_gram22_left_eq box27785_0_gram22_right_eq box27785_0_gram23_checked box27785_0_gram26_checked

def box27785_0_gram20 : Tree 12 := .split 4 0xa184a187a784b184 3 4 (102037574434657) box27785_0_gram21 box27785_0_gram22
private theorem box27785_0_gram20_checked : box27785_0_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram20_run box27785_0_gram20_left_eq box27785_0_gram20_right_eq box27785_0_gram21_checked box27785_0_gram22_checked

def box27785_0_gram14 : Tree 12 := .split 3 0xb384a1939143 4 8 (-82692026707379) box27785_0_gram15 box27785_0_gram20
private theorem box27785_0_gram14_checked : box27785_0_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram14_run box27785_0_gram14_left_eq box27785_0_gram14_right_eq box27785_0_gram15_checked box27785_0_gram20_checked

def box27785_0_gram12 : Tree 12 := .split 0 0x0 3 4 (81613625512499) box27785_0_gram13 box27785_0_gram14
private theorem box27785_0_gram12_checked : box27785_0_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram12_run box27785_0_gram12_left_eq box27785_0_gram12_right_eq box27785_0_gram13_checked box27785_0_gram14_checked

private def box27785_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram11_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784))).map Grid.toRows)
private def box27785_0_gram27_run0 : Option (Grid 12) := box27785_0_gram27_run0Rows.map Grid.ofRows
private theorem box27785_0_gram27_run0_eq : (box27785_0_gram11_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784)) = box27785_0_gram27_run0 := by decide +kernel

private theorem box27785_0_gram27_run : box27785_0_gram11_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784) = box27785_0_gram27_run0 :=
  box27785_0_gram27_run0_eq

def box27785_0_gram27 : Tree 12 := .close 5 0xa78484a7a78484a7a784
private theorem box27785_0_gram27_checked : box27785_0_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram27_run (by decide +kernel)

def box27785_0_gram11 : Tree 12 := .split 1 0x5431 4 8 (-59664643829556) box27785_0_gram12 box27785_0_gram27
private theorem box27785_0_gram11_checked : box27785_0_gram11.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram11_run box27785_0_gram11_left_eq box27785_0_gram11_right_eq box27785_0_gram12_checked box27785_0_gram27_checked

private def box27785_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_0_gram28_run0 : Option (Grid 12) := box27785_0_gram28_run0Rows.map Grid.ofRows
private theorem box27785_0_gram28_run0_eq : (box27785_0_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_0_gram28_run0 := by decide +kernel

private theorem box27785_0_gram28_run : box27785_0_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_0_gram28_run0 :=
  box27785_0_gram28_run0_eq

private def box27785_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram28_run0 0 0 4 8 (-59664643829556) false).map Grid.toRows)
private def box27785_0_gram28_left : Option (Grid 12) := box27785_0_gram28_leftRows.map Grid.ofRows
private theorem box27785_0_gram28_left_eq : splitChild? row27785Orientation.signs box27785_0_gram28_run0 0 0 4 8 (-59664643829556) false = box27785_0_gram28_left := by decide +kernel

private def box27785_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram28_run0 0 0 4 8 (-59664643829556) true).map Grid.toRows)
private def box27785_0_gram28_right : Option (Grid 12) := box27785_0_gram28_rightRows.map Grid.ofRows
private theorem box27785_0_gram28_right_eq : splitChild? row27785Orientation.signs box27785_0_gram28_run0 0 0 4 8 (-59664643829556) true = box27785_0_gram28_right := by decide +kernel

private def box27785_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram28_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_0_gram29_run0 : Option (Grid 12) := box27785_0_gram29_run0Rows.map Grid.ofRows
private theorem box27785_0_gram29_run0_eq : (box27785_0_gram28_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_0_gram29_run0 := by decide +kernel

private theorem box27785_0_gram29_run : box27785_0_gram28_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_0_gram29_run0 :=
  box27785_0_gram29_run0_eq

private def box27785_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram29_run0 0 0 3 4 (149304368400387) false).map Grid.toRows)
private def box27785_0_gram29_left : Option (Grid 12) := box27785_0_gram29_leftRows.map Grid.ofRows
private theorem box27785_0_gram29_left_eq : splitChild? row27785Orientation.signs box27785_0_gram29_run0 0 0 3 4 (149304368400387) false = box27785_0_gram29_left := by decide +kernel

private def box27785_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram29_run0 0 0 3 4 (149304368400387) true).map Grid.toRows)
private def box27785_0_gram29_right : Option (Grid 12) := box27785_0_gram29_rightRows.map Grid.ofRows
private theorem box27785_0_gram29_right_eq : splitChild? row27785Orientation.signs box27785_0_gram29_run0 0 0 3 4 (149304368400387) true = box27785_0_gram29_right := by decide +kernel

private def box27785_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram29_left.bind (run row27785Orientation.signs 9 0xb490a19797b470b4b493b083914380434031))).map Grid.toRows)
private def box27785_0_gram30_run0 : Option (Grid 12) := box27785_0_gram30_run0Rows.map Grid.ofRows
private theorem box27785_0_gram30_run0_eq : (box27785_0_gram29_left.bind (run row27785Orientation.signs 9 0xb490a19797b470b4b493b083914380434031)) = box27785_0_gram30_run0 := by decide +kernel

private theorem box27785_0_gram30_run : box27785_0_gram29_left.bind (run row27785Orientation.signs 9 0xb490a19797b470b4b493b083914380434031) = box27785_0_gram30_run0 :=
  box27785_0_gram30_run0_eq

private def box27785_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram30_run0 0 0 4 8 (-82692026707379) false).map Grid.toRows)
private def box27785_0_gram30_left : Option (Grid 12) := box27785_0_gram30_leftRows.map Grid.ofRows
private theorem box27785_0_gram30_left_eq : splitChild? row27785Orientation.signs box27785_0_gram30_run0 0 0 4 8 (-82692026707379) false = box27785_0_gram30_left := by decide +kernel

private def box27785_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram30_run0 0 0 4 8 (-82692026707379) true).map Grid.toRows)
private def box27785_0_gram30_right : Option (Grid 12) := box27785_0_gram30_rightRows.map Grid.ofRows
private theorem box27785_0_gram30_right_eq : splitChild? row27785Orientation.signs box27785_0_gram30_run0 0 0 4 8 (-82692026707379) true = box27785_0_gram30_right := by decide +kernel

private def box27785_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram30_left.bind (run row27785Orientation.signs 32 0xb176617571a4b19475a3b493a193914376b27532b240324043b9a3b8b7a84287b394b083ba734031b4903270823043b961a575a4a784b3847384a184b0847084819398438043))).map Grid.toRows)
private def box27785_0_gram31_run0 : Option (Grid 12) := box27785_0_gram31_run0Rows.map Grid.ofRows
private theorem box27785_0_gram31_run0_eq : (box27785_0_gram30_left.bind (run row27785Orientation.signs 32 0xb176617571a4b19475a3b493a193914376b27532b240324043b9a3b8b7a84287b394b083ba734031b4903270823043b961a575a4a784b3847384a184b0847084819398438043)) = box27785_0_gram31_run0 := by decide +kernel

private def box27785_0_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram31_run0.bind (run row27785Orientation.signs 3 0xb176617571a4))).map Grid.toRows)
private def box27785_0_gram31_run32 : Option (Grid 12) := box27785_0_gram31_run32Rows.map Grid.ofRows
private theorem box27785_0_gram31_run32_eq : (box27785_0_gram31_run0.bind (run row27785Orientation.signs 3 0xb176617571a4)) = box27785_0_gram31_run32 := by decide +kernel

private theorem box27785_0_gram31_run : box27785_0_gram30_left.bind (run row27785Orientation.signs 35 0xb176617571a4b19475a3b493a193914376b27532b240324043b9a3b8b7a84287b394b083ba734031b4903270823043b961a575a4a784b3847384a184b0847084819398438043) = box27785_0_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 3 0xb176617571a4b19475a3b493a193914376b27532b240324043b9a3b8b7a84287b394b083ba734031b4903270823043b961a575a4a784b3847384a184b0847084819398438043 box27785_0_gram31_run0_eq (box27785_0_gram31_run32_eq)

def box27785_0_gram31 : Tree 12 := .close 35 0xb176617571a4b19475a3b493a193914376b27532b240324043b9a3b8b7a84287b394b083ba734031b4903270823043b961a575a4a784b3847384a184b0847084819398438043
private theorem box27785_0_gram31_checked : box27785_0_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram31_run (by decide +kernel)

private def box27785_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram30_right.bind (run row27785Orientation.signs 5 0xa041a184a18775a4a784))).map Grid.toRows)
private def box27785_0_gram32_run0 : Option (Grid 12) := box27785_0_gram32_run0Rows.map Grid.ofRows
private theorem box27785_0_gram32_run0_eq : (box27785_0_gram30_right.bind (run row27785Orientation.signs 5 0xa041a184a18775a4a784)) = box27785_0_gram32_run0 := by decide +kernel

private theorem box27785_0_gram32_run : box27785_0_gram30_right.bind (run row27785Orientation.signs 5 0xa041a184a18775a4a784) = box27785_0_gram32_run0 :=
  box27785_0_gram32_run0_eq

private def box27785_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram32_run0 0 0 3 4 (135882945878601) false).map Grid.toRows)
private def box27785_0_gram32_left : Option (Grid 12) := box27785_0_gram32_leftRows.map Grid.ofRows
private theorem box27785_0_gram32_left_eq : splitChild? row27785Orientation.signs box27785_0_gram32_run0 0 0 3 4 (135882945878601) false = box27785_0_gram32_left := by decide +kernel

private def box27785_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram32_run0 0 0 3 4 (135882945878601) true).map Grid.toRows)
private def box27785_0_gram32_right : Option (Grid 12) := box27785_0_gram32_rightRows.map Grid.ofRows
private theorem box27785_0_gram32_right_eq : splitChild? row27785Orientation.signs box27785_0_gram32_run0 0 0 3 4 (135882945878601) true = box27785_0_gram32_right := by decide +kernel

private def box27785_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram32_left.bind (run row27785Orientation.signs 32 0xa3b8b4903270ba40709475a3b193b0439741b3947194b490b043a3b897b4b39454a1ba90b490a94071a470a47384b184a084a193b0839143b043a043904380434031))).map Grid.toRows)
private def box27785_0_gram33_run0 : Option (Grid 12) := box27785_0_gram33_run0Rows.map Grid.ofRows
private theorem box27785_0_gram33_run0_eq : (box27785_0_gram32_left.bind (run row27785Orientation.signs 32 0xa3b8b4903270ba40709475a3b193b0439741b3947194b490b043a3b897b4b39454a1ba90b490a94071a470a47384b184a084a193b0839143b043a043904380434031)) = box27785_0_gram33_run0 := by decide +kernel

private def box27785_0_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram33_run0.bind (run row27785Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27785_0_gram33_run32 : Option (Grid 12) := box27785_0_gram33_run32Rows.map Grid.ofRows
private theorem box27785_0_gram33_run32_eq : (box27785_0_gram33_run0.bind (run row27785Orientation.signs 1 0xa3b8)) = box27785_0_gram33_run32 := by decide +kernel

private theorem box27785_0_gram33_run : box27785_0_gram32_left.bind (run row27785Orientation.signs 33 0xa3b8b4903270ba40709475a3b193b0439741b3947194b490b043a3b897b4b39454a1ba90b490a94071a470a47384b184a084a193b0839143b043a043904380434031) = box27785_0_gram33_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xa3b8b4903270ba40709475a3b193b0439741b3947194b490b043a3b897b4b39454a1ba90b490a94071a470a47384b184a084a193b0839143b043a043904380434031 box27785_0_gram33_run0_eq (box27785_0_gram33_run32_eq)

private def box27785_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram33_run32 0 0 4 8 (-71178335268468) false).map Grid.toRows)
private def box27785_0_gram33_left : Option (Grid 12) := box27785_0_gram33_leftRows.map Grid.ofRows
private theorem box27785_0_gram33_left_eq : splitChild? row27785Orientation.signs box27785_0_gram33_run32 0 0 4 8 (-71178335268468) false = box27785_0_gram33_left := by decide +kernel

private def box27785_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_0_gram33_run32 0 0 4 8 (-71178335268468) true).map Grid.toRows)
private def box27785_0_gram33_right : Option (Grid 12) := box27785_0_gram33_rightRows.map Grid.ofRows
private theorem box27785_0_gram33_right_eq : splitChild? row27785Orientation.signs box27785_0_gram33_run32 0 0 4 8 (-71178335268468) true = box27785_0_gram33_right := by decide +kernel

private def box27785_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram33_left.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394b194ba84b78475a352a3a27376b27532b571b271b4903270ba40a3b8b7a8a28752b671a470a4ba84a784b3847384b184b084a08475a3819398438043b5712130))).map Grid.toRows)
private def box27785_0_gram34_run0 : Option (Grid 12) := box27785_0_gram34_run0Rows.map Grid.ofRows
private theorem box27785_0_gram34_run0_eq : (box27785_0_gram33_left.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394b194ba84b78475a352a3a27376b27532b571b271b4903270ba40a3b8b7a8a28752b671a470a4ba84a784b3847384b184b084a08475a3819398438043b5712130)) = box27785_0_gram34_run0 := by decide +kernel

private def box27785_0_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram34_run0.bind (run row27785Orientation.signs 19 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394))).map Grid.toRows)
private def box27785_0_gram34_run32 : Option (Grid 12) := box27785_0_gram34_run32Rows.map Grid.ofRows
private theorem box27785_0_gram34_run32_eq : (box27785_0_gram34_run0.bind (run row27785Orientation.signs 19 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394)) = box27785_0_gram34_run32 := by decide +kernel

private theorem box27785_0_gram34_run : box27785_0_gram33_left.bind (run row27785Orientation.signs 51 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394b194ba84b78475a352a3a27376b27532b571b271b4903270ba40a3b8b7a8a28752b671a470a4ba84a784b3847384b184b084a08475a3819398438043b5712130) = box27785_0_gram34_run32 :=
  run_from_eq row27785Orientation.signs 32 19 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394b194ba84b78475a352a3a27376b27532b571b271b4903270ba40a3b8b7a8a28752b671a470a4ba84a784b3847384b184b084a08475a3819398438043b5712130 box27785_0_gram34_run0_eq (box27785_0_gram34_run32_eq)

def box27785_0_gram34 : Tree 12 := .close 51 0xb26552a3b273a273a2535372b5627352b571b27132a021303210a3b8b7a821b752b6b276b394b194ba84b78475a352a3a27376b27532b571b271b4903270ba40a3b8b7a8a28752b671a470a4ba84a784b3847384b184b084a08475a3819398438043b5712130
private theorem box27785_0_gram34_checked : box27785_0_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box27785_0_gram34_run (by decide +kernel)

private def box27785_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram33_right.bind (run row27785Orientation.signs 32 0xb26552a3a273b562b571b27132a02130321021b752b6b175b26552a3b193a2737532b57132a02130a3b852b6b39475a352a3a273b571b4903270a3b8b7a8a28775a470a4ba84a7847384b184b084a08454a3))).map Grid.toRows)
private def box27785_0_gram35_run0 : Option (Grid 12) := box27785_0_gram35_run0Rows.map Grid.ofRows
private theorem box27785_0_gram35_run0_eq : (box27785_0_gram33_right.bind (run row27785Orientation.signs 32 0xb26552a3a273b562b571b27132a02130321021b752b6b175b26552a3b193a2737532b57132a02130a3b852b6b39475a352a3a273b571b4903270a3b8b7a8a28775a470a4ba84a7847384b184b084a08454a3)) = box27785_0_gram35_run0 := by decide +kernel

private def box27785_0_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram35_run0.bind (run row27785Orientation.signs 9 0xb26552a3a273b562b571b27132a021303210))).map Grid.toRows)
private def box27785_0_gram35_run32 : Option (Grid 12) := box27785_0_gram35_run32Rows.map Grid.ofRows
private theorem box27785_0_gram35_run32_eq : (box27785_0_gram35_run0.bind (run row27785Orientation.signs 9 0xb26552a3a273b562b571b27132a021303210)) = box27785_0_gram35_run32 := by decide +kernel

private theorem box27785_0_gram35_run : box27785_0_gram33_right.bind (run row27785Orientation.signs 41 0xb26552a3a273b562b571b27132a02130321021b752b6b175b26552a3b193a2737532b57132a02130a3b852b6b39475a352a3a273b571b4903270a3b8b7a8a28775a470a4ba84a7847384b184b084a08454a3) = box27785_0_gram35_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0xb26552a3a273b562b571b27132a02130321021b752b6b175b26552a3b193a2737532b57132a02130a3b852b6b39475a352a3a273b571b4903270a3b8b7a8a28775a470a4ba84a7847384b184b084a08454a3 box27785_0_gram35_run0_eq (box27785_0_gram35_run32_eq)

def box27785_0_gram35 : Tree 12 := .close 41 0xb26552a3a273b562b571b27132a02130321021b752b6b175b26552a3b193a2737532b57132a02130a3b852b6b39475a352a3a273b571b4903270a3b8b7a8a28775a470a4ba84a7847384b184b084a08454a3
private theorem box27785_0_gram35_checked : box27785_0_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram35_run (by decide +kernel)

def box27785_0_gram33 : Tree 12 := .split 33 0xa3b8b4903270ba40709475a3b193b0439741b3947194b490b043a3b897b4b39454a1ba90b490a94071a470a47384b184a084a193b0839143b043a043904380434031 4 8 (-71178335268468) box27785_0_gram34 box27785_0_gram35
private theorem box27785_0_gram33_checked : box27785_0_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram32_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram33_run box27785_0_gram33_left_eq box27785_0_gram33_right_eq box27785_0_gram34_checked box27785_0_gram35_checked

private def box27785_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram32_right.bind (run row27785Orientation.signs 32 0x52b652a3b573a273a2537532b27132702130a3b852b6b394b1947094a2735273b57197415341ba90b490327071a470a470947384b184b084a08475a354a3b193a1939143a04390438043a341734153414031))).map Grid.toRows)
private def box27785_0_gram36_run0 : Option (Grid 12) := box27785_0_gram36_run0Rows.map Grid.ofRows
private theorem box27785_0_gram36_run0_eq : (box27785_0_gram32_right.bind (run row27785Orientation.signs 32 0x52b652a3b573a273a2537532b27132702130a3b852b6b394b1947094a2735273b57197415341ba90b490327071a470a470947384b184b084a08475a354a3b193a1939143a04390438043a341734153414031)) = box27785_0_gram36_run0 := by decide +kernel

private def box27785_0_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram36_run0.bind (run row27785Orientation.signs 9 0x52b652a3b573a273a2537532b27132702130))).map Grid.toRows)
private def box27785_0_gram36_run32 : Option (Grid 12) := box27785_0_gram36_run32Rows.map Grid.ofRows
private theorem box27785_0_gram36_run32_eq : (box27785_0_gram36_run0.bind (run row27785Orientation.signs 9 0x52b652a3b573a273a2537532b27132702130)) = box27785_0_gram36_run32 := by decide +kernel

private theorem box27785_0_gram36_run : box27785_0_gram32_right.bind (run row27785Orientation.signs 41 0x52b652a3b573a273a2537532b27132702130a3b852b6b394b1947094a2735273b57197415341ba90b490327071a470a470947384b184b084a08475a354a3b193a1939143a04390438043a341734153414031) = box27785_0_gram36_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0x52b652a3b573a273a2537532b27132702130a3b852b6b394b1947094a2735273b57197415341ba90b490327071a470a470947384b184b084a08475a354a3b193a1939143a04390438043a341734153414031 box27785_0_gram36_run0_eq (box27785_0_gram36_run32_eq)

def box27785_0_gram36 : Tree 12 := .close 41 0x52b652a3b573a273a2537532b27132702130a3b852b6b394b1947094a2735273b57197415341ba90b490327071a470a470947384b184b084a08475a354a3b193a1939143a04390438043a341734153414031
private theorem box27785_0_gram36_checked : box27785_0_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram36_run (by decide +kernel)

def box27785_0_gram32 : Tree 12 := .split 5 0xa041a184a18775a4a784 3 4 (135882945878601) box27785_0_gram33 box27785_0_gram36
private theorem box27785_0_gram32_checked : box27785_0_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram32_run box27785_0_gram32_left_eq box27785_0_gram32_right_eq box27785_0_gram33_checked box27785_0_gram36_checked

def box27785_0_gram30 : Tree 12 := .split 9 0xb490a19797b470b4b493b083914380434031 4 8 (-82692026707379) box27785_0_gram31 box27785_0_gram32
private theorem box27785_0_gram30_checked : box27785_0_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram29_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram30_run box27785_0_gram30_left_eq box27785_0_gram30_right_eq box27785_0_gram31_checked box27785_0_gram32_checked

private def box27785_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram29_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_0_gram37_run0 : Option (Grid 12) := box27785_0_gram37_run0Rows.map Grid.ofRows
private theorem box27785_0_gram37_run0_eq : (box27785_0_gram29_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_0_gram37_run0 := by decide +kernel

private theorem box27785_0_gram37_run : box27785_0_gram29_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_0_gram37_run0 :=
  box27785_0_gram37_run0_eq

def box27785_0_gram37 : Tree 12 := .close 1 0x8043
private theorem box27785_0_gram37_checked : box27785_0_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram37_run (by decide +kernel)

def box27785_0_gram29 : Tree 12 := .split 1 0xb384 3 4 (149304368400387) box27785_0_gram30 box27785_0_gram37
private theorem box27785_0_gram29_checked : box27785_0_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_0_gram29_run box27785_0_gram29_left_eq box27785_0_gram29_right_eq box27785_0_gram30_checked box27785_0_gram37_checked

private def box27785_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_0_gram28_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784))).map Grid.toRows)
private def box27785_0_gram38_run0 : Option (Grid 12) := box27785_0_gram38_run0Rows.map Grid.ofRows
private theorem box27785_0_gram38_run0_eq : (box27785_0_gram28_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784)) = box27785_0_gram38_run0 := by decide +kernel

private theorem box27785_0_gram38_run : box27785_0_gram28_right.bind (run row27785Orientation.signs 5 0xa78484a7a78484a7a784) = box27785_0_gram38_run0 :=
  box27785_0_gram38_run0_eq

def box27785_0_gram38 : Tree 12 := .close 5 0xa78484a7a78484a7a784
private theorem box27785_0_gram38_checked : box27785_0_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box27785_0_gram38_run (by decide +kernel)

def box27785_0_gram28 : Tree 12 := .split 1 0x54a3 4 8 (-59664643829556) box27785_0_gram29 box27785_0_gram38
private theorem box27785_0_gram28_checked : box27785_0_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram28_run box27785_0_gram28_left_eq box27785_0_gram28_right_eq box27785_0_gram29_checked box27785_0_gram38_checked

def box27785_0_gram10 : Tree 12 := .split 0 0x0 3 4 (122461523356815) box27785_0_gram11 box27785_0_gram28
theorem box27785_0_gram10_checked : box27785_0_gram10.checkToFrom row27785Orientation.signs (fun _ => false) box27785_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_0_gram10_run box27785_0_gram10_left_eq box27785_0_gram10_right_eq box27785_0_gram11_checked box27785_0_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
