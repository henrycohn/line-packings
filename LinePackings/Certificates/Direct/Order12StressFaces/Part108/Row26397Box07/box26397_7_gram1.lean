module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box07.Bounds

/-! # Gram checks for row 26397 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_7_gram1_run : box26397_7_gram0_left.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram0_left :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram0_left

private def box26397_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_left 0 0 2 4 (-107478743878980) false).map Grid.toRows)
private def box26397_7_gram1_left : Option (Grid 12) := box26397_7_gram1_leftRows.map Grid.ofRows
private theorem box26397_7_gram1_left_eq : splitChild? row26397Orientation.signs box26397_7_gram0_left 0 0 2 4 (-107478743878980) false = box26397_7_gram1_left := by decide +kernel

private def box26397_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram0_left 0 0 2 4 (-107478743878980) true).map Grid.toRows)
private def box26397_7_gram1_right : Option (Grid 12) := box26397_7_gram1_rightRows.map Grid.ofRows
private theorem box26397_7_gram1_right_eq : splitChild? row26397Orientation.signs box26397_7_gram0_left 0 0 2 4 (-107478743878980) true = box26397_7_gram1_right := by decide +kernel

private def box26397_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_7_gram2_run0 : Option (Grid 12) := box26397_7_gram2_run0Rows.map Grid.ofRows
private theorem box26397_7_gram2_run0_eq : (box26397_7_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_7_gram2_run0 := by decide +kernel

private theorem box26397_7_gram2_run : box26397_7_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_7_gram2_run0 :=
  box26397_7_gram2_run0_eq

private def box26397_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram2_run0 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box26397_7_gram2_left : Option (Grid 12) := box26397_7_gram2_leftRows.map Grid.ofRows
private theorem box26397_7_gram2_left_eq : splitChild? row26397Orientation.signs box26397_7_gram2_run0 0 0 4 7 (-160344178163677) false = box26397_7_gram2_left := by decide +kernel

private def box26397_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram2_run0 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box26397_7_gram2_right : Option (Grid 12) := box26397_7_gram2_rightRows.map Grid.ofRows
private theorem box26397_7_gram2_right_eq : splitChild? row26397Orientation.signs box26397_7_gram2_run0 0 0 4 7 (-160344178163677) true = box26397_7_gram2_right := by decide +kernel

private def box26397_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_7_gram3_run0 : Option (Grid 12) := box26397_7_gram3_run0Rows.map Grid.ofRows
private theorem box26397_7_gram3_run0_eq : (box26397_7_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_7_gram3_run0 := by decide +kernel

private theorem box26397_7_gram3_run : box26397_7_gram2_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_7_gram3_run0 :=
  box26397_7_gram3_run0_eq

def box26397_7_gram3 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_7_gram3_checked : box26397_7_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram3_run (by decide +kernel)

private theorem box26397_7_gram4_run : box26397_7_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram2_right

private def box26397_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram2_right 0 0 2 4 (-143759248153122) false).map Grid.toRows)
private def box26397_7_gram4_left : Option (Grid 12) := box26397_7_gram4_leftRows.map Grid.ofRows
private theorem box26397_7_gram4_left_eq : splitChild? row26397Orientation.signs box26397_7_gram2_right 0 0 2 4 (-143759248153122) false = box26397_7_gram4_left := by decide +kernel

private def box26397_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram2_right 0 0 2 4 (-143759248153122) true).map Grid.toRows)
private def box26397_7_gram4_right : Option (Grid 12) := box26397_7_gram4_rightRows.map Grid.ofRows
private theorem box26397_7_gram4_right_eq : splitChild? row26397Orientation.signs box26397_7_gram2_right 0 0 2 4 (-143759248153122) true = box26397_7_gram4_right := by decide +kernel

private def box26397_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_7_gram5_run0 : Option (Grid 12) := box26397_7_gram5_run0Rows.map Grid.ofRows
private theorem box26397_7_gram5_run0_eq : (box26397_7_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_7_gram5_run0 := by decide +kernel

private theorem box26397_7_gram5_run : box26397_7_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_7_gram5_run0 :=
  box26397_7_gram5_run0_eq

def box26397_7_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_7_gram5_checked : box26397_7_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram5_run (by decide +kernel)

private def box26397_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram4_right.bind (run row26397Orientation.signs 9 0x543252936340639460949674927484727642))).map Grid.toRows)
private def box26397_7_gram6_run0 : Option (Grid 12) := box26397_7_gram6_run0Rows.map Grid.ofRows
private theorem box26397_7_gram6_run0_eq : (box26397_7_gram4_right.bind (run row26397Orientation.signs 9 0x543252936340639460949674927484727642)) = box26397_7_gram6_run0 := by decide +kernel

private theorem box26397_7_gram6_run : box26397_7_gram4_right.bind (run row26397Orientation.signs 9 0x543252936340639460949674927484727642) = box26397_7_gram6_run0 :=
  box26397_7_gram6_run0_eq

private def box26397_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram6_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box26397_7_gram6_left : Option (Grid 12) := box26397_7_gram6_leftRows.map Grid.ofRows
private theorem box26397_7_gram6_left_eq : splitChild? row26397Orientation.signs box26397_7_gram6_run0 0 0 4 7 (-137144582048528) false = box26397_7_gram6_left := by decide +kernel

private def box26397_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram6_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box26397_7_gram6_right : Option (Grid 12) := box26397_7_gram6_rightRows.map Grid.ofRows
private theorem box26397_7_gram6_right_eq : splitChild? row26397Orientation.signs box26397_7_gram6_run0 0 0 4 7 (-137144582048528) true = box26397_7_gram6_right := by decide +kernel

private def box26397_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b2645273b4a873a8a497ba85b47584758574a79375939532753275943294a7847584927473647642))).map Grid.toRows)
private def box26397_7_gram7_run0 : Option (Grid 12) := box26397_7_gram7_run0Rows.map Grid.ofRows
private theorem box26397_7_gram7_run0_eq : (box26397_7_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b2645273b4a873a8a497ba85b47584758574a79375939532753275943294a7847584927473647642)) = box26397_7_gram7_run0 := by decide +kernel

private theorem box26397_7_gram7_run : box26397_7_gram6_left.bind (run row26397Orientation.signs 22 0x21b5b184b2645273b4a873a8a497ba85b47584758574a79375939532753275943294a7847584927473647642) = box26397_7_gram7_run0 :=
  box26397_7_gram7_run0_eq

def box26397_7_gram7 : Tree 12 := .close 22 0x21b5b184b2645273b4a873a8a497ba85b47584758574a79375939532753275943294a7847584927473647642
private theorem box26397_7_gram7_checked : box26397_7_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram7_run (by decide +kernel)

private def box26397_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram6_right.bind (run row26397Orientation.signs 14 0xb1657194709475847364529390429132634063946094967492747642))).map Grid.toRows)
private def box26397_7_gram8_run0 : Option (Grid 12) := box26397_7_gram8_run0Rows.map Grid.ofRows
private theorem box26397_7_gram8_run0_eq : (box26397_7_gram6_right.bind (run row26397Orientation.signs 14 0xb1657194709475847364529390429132634063946094967492747642)) = box26397_7_gram8_run0 := by decide +kernel

private theorem box26397_7_gram8_run : box26397_7_gram6_right.bind (run row26397Orientation.signs 14 0xb1657194709475847364529390429132634063946094967492747642) = box26397_7_gram8_run0 :=
  box26397_7_gram8_run0_eq

private def box26397_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram8_run0 0 0 2 4 (-125618996016051) false).map Grid.toRows)
private def box26397_7_gram8_left : Option (Grid 12) := box26397_7_gram8_leftRows.map Grid.ofRows
private theorem box26397_7_gram8_left_eq : splitChild? row26397Orientation.signs box26397_7_gram8_run0 0 0 2 4 (-125618996016051) false = box26397_7_gram8_left := by decide +kernel

private def box26397_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram8_run0 0 0 2 4 (-125618996016051) true).map Grid.toRows)
private def box26397_7_gram8_right : Option (Grid 12) := box26397_7_gram8_rightRows.map Grid.ofRows
private theorem box26397_7_gram8_right_eq : splitChild? row26397Orientation.signs box26397_7_gram8_run0 0 0 2 4 (-125618996016051) true = box26397_7_gram8_right := by decide +kernel

private def box26397_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram8_left.bind (run row26397Orientation.signs 32 0xb17661b5b175b7946593b962b4627532b261b951b2519540934091405410b176b17575947194219496749274917452937642904275325432713273215021924032402140))).map Grid.toRows)
private def box26397_7_gram9_run0 : Option (Grid 12) := box26397_7_gram9_run0Rows.map Grid.ofRows
private theorem box26397_7_gram9_run0_eq : (box26397_7_gram8_left.bind (run row26397Orientation.signs 32 0xb17661b5b175b7946593b962b4627532b261b951b2519540934091405410b176b17575947194219496749274917452937642904275325432713273215021924032402140)) = box26397_7_gram9_run0 := by decide +kernel

private def box26397_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram9_run0.bind (run row26397Orientation.signs 2 0xb17661b5))).map Grid.toRows)
private def box26397_7_gram9_run32 : Option (Grid 12) := box26397_7_gram9_run32Rows.map Grid.ofRows
private theorem box26397_7_gram9_run32_eq : (box26397_7_gram9_run0.bind (run row26397Orientation.signs 2 0xb17661b5)) = box26397_7_gram9_run32 := by decide +kernel

private theorem box26397_7_gram9_run : box26397_7_gram8_left.bind (run row26397Orientation.signs 34 0xb17661b5b175b7946593b962b4627532b261b951b2519540934091405410b176b17575947194219496749274917452937642904275325432713273215021924032402140) = box26397_7_gram9_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0xb17661b5b175b7946593b962b4627532b261b951b2519540934091405410b176b17575947194219496749274917452937642904275325432713273215021924032402140 box26397_7_gram9_run0_eq (box26397_7_gram9_run32_eq)

def box26397_7_gram9 : Tree 12 := .close 34 0xb17661b5b175b7946593b962b4627532b261b951b2519540934091405410b176b17575947194219496749274917452937642904275325432713273215021924032402140
private theorem box26397_7_gram9_checked : box26397_7_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram9_run (by decide +kernel)

private def box26397_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram8_right.bind (run row26397Orientation.signs 32 0x74b9b476b9a5ba73b4629532b261b2513290b9606140b175a79375935293b0838073b9629042604295327532b25171609640b38775943294927473646072764270425432))).map Grid.toRows)
private def box26397_7_gram10_run0 : Option (Grid 12) := box26397_7_gram10_run0Rows.map Grid.ofRows
private theorem box26397_7_gram10_run0_eq : (box26397_7_gram8_right.bind (run row26397Orientation.signs 32 0x74b9b476b9a5ba73b4629532b261b2513290b9606140b175a79375935293b0838073b9629042604295327532b25171609640b38775943294927473646072764270425432)) = box26397_7_gram10_run0 := by decide +kernel

private def box26397_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram10_run0.bind (run row26397Orientation.signs 2 0x74b9b476))).map Grid.toRows)
private def box26397_7_gram10_run32 : Option (Grid 12) := box26397_7_gram10_run32Rows.map Grid.ofRows
private theorem box26397_7_gram10_run32_eq : (box26397_7_gram10_run0.bind (run row26397Orientation.signs 2 0x74b9b476)) = box26397_7_gram10_run32 := by decide +kernel

private theorem box26397_7_gram10_run : box26397_7_gram8_right.bind (run row26397Orientation.signs 34 0x74b9b476b9a5ba73b4629532b261b2513290b9606140b175a79375935293b0838073b9629042604295327532b25171609640b38775943294927473646072764270425432) = box26397_7_gram10_run32 :=
  run_from_eq row26397Orientation.signs 32 2 0x74b9b476b9a5ba73b4629532b261b2513290b9606140b175a79375935293b0838073b9629042604295327532b25171609640b38775943294927473646072764270425432 box26397_7_gram10_run0_eq (box26397_7_gram10_run32_eq)

def box26397_7_gram10 : Tree 12 := .close 34 0x74b9b476b9a5ba73b4629532b261b2513290b9606140b175a79375935293b0838073b9629042604295327532b25171609640b38775943294927473646072764270425432
private theorem box26397_7_gram10_checked : box26397_7_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram10_run (by decide +kernel)

def box26397_7_gram8 : Tree 12 := .split 14 0xb1657194709475847364529390429132634063946094967492747642 2 4 (-125618996016051) box26397_7_gram9 box26397_7_gram10
private theorem box26397_7_gram8_checked : box26397_7_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram8_run box26397_7_gram8_left_eq box26397_7_gram8_right_eq box26397_7_gram9_checked box26397_7_gram10_checked

def box26397_7_gram6 : Tree 12 := .split 9 0x543252936340639460949674927484727642 4 7 (-137144582048528) box26397_7_gram7 box26397_7_gram8
private theorem box26397_7_gram6_checked : box26397_7_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram6_run box26397_7_gram6_left_eq box26397_7_gram6_right_eq box26397_7_gram7_checked box26397_7_gram8_checked

def box26397_7_gram4 : Tree 12 := .split 0 0x0 2 4 (-143759248153122) box26397_7_gram5 box26397_7_gram6
private theorem box26397_7_gram4_checked : box26397_7_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram4_run box26397_7_gram4_left_eq box26397_7_gram4_right_eq box26397_7_gram5_checked box26397_7_gram6_checked

def box26397_7_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-160344178163677) box26397_7_gram3 box26397_7_gram4
private theorem box26397_7_gram2_checked : box26397_7_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram2_run box26397_7_gram2_left_eq box26397_7_gram2_right_eq box26397_7_gram3_checked box26397_7_gram4_checked

private theorem box26397_7_gram11_run : box26397_7_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram1_right

private def box26397_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram1_right 0 0 4 7 (-160344178163677) false).map Grid.toRows)
private def box26397_7_gram11_left : Option (Grid 12) := box26397_7_gram11_leftRows.map Grid.ofRows
private theorem box26397_7_gram11_left_eq : splitChild? row26397Orientation.signs box26397_7_gram1_right 0 0 4 7 (-160344178163677) false = box26397_7_gram11_left := by decide +kernel

private def box26397_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram1_right 0 0 4 7 (-160344178163677) true).map Grid.toRows)
private def box26397_7_gram11_right : Option (Grid 12) := box26397_7_gram11_rightRows.map Grid.ofRows
private theorem box26397_7_gram11_right_eq : splitChild? row26397Orientation.signs box26397_7_gram1_right 0 0 4 7 (-160344178163677) true = box26397_7_gram11_right := by decide +kernel

private def box26397_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784))).map Grid.toRows)
private def box26397_7_gram12_run0 : Option (Grid 12) := box26397_7_gram12_run0Rows.map Grid.ofRows
private theorem box26397_7_gram12_run0_eq : (box26397_7_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784)) = box26397_7_gram12_run0 := by decide +kernel

private theorem box26397_7_gram12_run : box26397_7_gram11_left.bind (run row26397Orientation.signs 3 0x704373a9a784) = box26397_7_gram12_run0 :=
  box26397_7_gram12_run0_eq

def box26397_7_gram12 : Tree 12 := .close 3 0x704373a9a784
private theorem box26397_7_gram12_checked : box26397_7_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram12_run (by decide +kernel)

private theorem box26397_7_gram13_run : box26397_7_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_7_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_7_gram11_right

private def box26397_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram11_right 0 0 2 4 (-64312672675880) false).map Grid.toRows)
private def box26397_7_gram13_left : Option (Grid 12) := box26397_7_gram13_leftRows.map Grid.ofRows
private theorem box26397_7_gram13_left_eq : splitChild? row26397Orientation.signs box26397_7_gram11_right 0 0 2 4 (-64312672675880) false = box26397_7_gram13_left := by decide +kernel

private def box26397_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram11_right 0 0 2 4 (-64312672675880) true).map Grid.toRows)
private def box26397_7_gram13_right : Option (Grid 12) := box26397_7_gram13_rightRows.map Grid.ofRows
private theorem box26397_7_gram13_right_eq : splitChild? row26397Orientation.signs box26397_7_gram11_right 0 0 2 4 (-64312672675880) true = box26397_7_gram13_right := by decide +kernel

private def box26397_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram13_left.bind (run row26397Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26397_7_gram14_run0 : Option (Grid 12) := box26397_7_gram14_run0Rows.map Grid.ofRows
private theorem box26397_7_gram14_run0_eq : (box26397_7_gram13_left.bind (run row26397Orientation.signs 1 0x3240)) = box26397_7_gram14_run0 := by decide +kernel

private theorem box26397_7_gram14_run : box26397_7_gram13_left.bind (run row26397Orientation.signs 1 0x3240) = box26397_7_gram14_run0 :=
  box26397_7_gram14_run0_eq

private def box26397_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram14_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box26397_7_gram14_left : Option (Grid 12) := box26397_7_gram14_leftRows.map Grid.ofRows
private theorem box26397_7_gram14_left_eq : splitChild? row26397Orientation.signs box26397_7_gram14_run0 0 0 4 7 (-137144582048528) false = box26397_7_gram14_left := by decide +kernel

private def box26397_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram14_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box26397_7_gram14_right : Option (Grid 12) := box26397_7_gram14_rightRows.map Grid.ofRows
private theorem box26397_7_gram14_right_eq : splitChild? row26397Orientation.signs box26397_7_gram14_run0 0 0 4 7 (-137144582048528) true = box26397_7_gram14_right := by decide +kernel

private def box26397_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram14_left.bind (run row26397Orientation.signs 32 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5ba85b47584758574a79375939532753271847364326484716340631052936072704275947194709475849164a143904254a973a9a497a7849674927484727642))).map Grid.toRows)
private def box26397_7_gram15_run0 : Option (Grid 12) := box26397_7_gram15_run0Rows.map Grid.ofRows
private theorem box26397_7_gram15_run0_eq : (box26397_7_gram14_left.bind (run row26397Orientation.signs 32 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5ba85b47584758574a79375939532753271847364326484716340631052936072704275947194709475849164a143904254a973a9a497a7849674927484727642)) = box26397_7_gram15_run0 := by decide +kernel

private def box26397_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram15_run0.bind (run row26397Orientation.signs 15 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5))).map Grid.toRows)
private def box26397_7_gram15_run32 : Option (Grid 12) := box26397_7_gram15_run32Rows.map Grid.ofRows
private theorem box26397_7_gram15_run32_eq : (box26397_7_gram15_run0.bind (run row26397Orientation.signs 15 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5)) = box26397_7_gram15_run32 := by decide +kernel

private theorem box26397_7_gram15_run : box26397_7_gram14_left.bind (run row26397Orientation.signs 47 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5ba85b47584758574a79375939532753271847364326484716340631052936072704275947194709475849164a143904254a973a9a497a7849674927484727642) = box26397_7_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 15 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5ba85b47584758574a79375939532753271847364326484716340631052936072704275947194709475849164a143904254a973a9a497a7849674927484727642 box26397_7_gram15_run0_eq (box26397_7_gram15_run32_eq)

def box26397_7_gram15 : Tree 12 := .close 47 0xb1a7a1b5b1a5ba8585a4718454a35481a4b8b7a854b7a1b7a497a1b5b1a5ba85b47584758574a79375939532753271847364326484716340631052936072704275947194709475849164a143904254a973a9a497a7849674927484727642
private theorem box26397_7_gram15_checked : box26397_7_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram15_run (by decide +kernel)

private def box26397_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram14_right.bind (run row26397Orientation.signs 11 0x21607094916470645293609290426394967492747642))).map Grid.toRows)
private def box26397_7_gram16_run0 : Option (Grid 12) := box26397_7_gram16_run0Rows.map Grid.ofRows
private theorem box26397_7_gram16_run0_eq : (box26397_7_gram14_right.bind (run row26397Orientation.signs 11 0x21607094916470645293609290426394967492747642)) = box26397_7_gram16_run0 := by decide +kernel

private theorem box26397_7_gram16_run : box26397_7_gram14_right.bind (run row26397Orientation.signs 11 0x21607094916470645293609290426394967492747642) = box26397_7_gram16_run0 :=
  box26397_7_gram16_run0_eq

private def box26397_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram16_run0 0 0 2 4 (-85895708277430) false).map Grid.toRows)
private def box26397_7_gram16_left : Option (Grid 12) := box26397_7_gram16_leftRows.map Grid.ofRows
private theorem box26397_7_gram16_left_eq : splitChild? row26397Orientation.signs box26397_7_gram16_run0 0 0 2 4 (-85895708277430) false = box26397_7_gram16_left := by decide +kernel

private def box26397_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram16_run0 0 0 2 4 (-85895708277430) true).map Grid.toRows)
private def box26397_7_gram16_right : Option (Grid 12) := box26397_7_gram16_rightRows.map Grid.ofRows
private theorem box26397_7_gram16_right_eq : splitChild? row26397Orientation.signs box26397_7_gram16_run0 0 0 2 4 (-85895708277430) true = box26397_7_gram16_right := by decide +kernel

private def box26397_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram16_left.bind (run row26397Orientation.signs 32 0xb031b396b196b9a5ba73a75395327532b960964063403240b387b964736432649164529390426042b4713290716063407140614096749274b0746072764290427042))).map Grid.toRows)
private def box26397_7_gram17_run0 : Option (Grid 12) := box26397_7_gram17_run0Rows.map Grid.ofRows
private theorem box26397_7_gram17_run0_eq : (box26397_7_gram16_left.bind (run row26397Orientation.signs 32 0xb031b396b196b9a5ba73a75395327532b960964063403240b387b964736432649164529390426042b4713290716063407140614096749274b0746072764290427042)) = box26397_7_gram17_run0 := by decide +kernel

private def box26397_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram17_run0.bind (run row26397Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26397_7_gram17_run32 : Option (Grid 12) := box26397_7_gram17_run32Rows.map Grid.ofRows
private theorem box26397_7_gram17_run32_eq : (box26397_7_gram17_run0.bind (run row26397Orientation.signs 1 0xb031)) = box26397_7_gram17_run32 := by decide +kernel

private theorem box26397_7_gram17_run : box26397_7_gram16_left.bind (run row26397Orientation.signs 33 0xb031b396b196b9a5ba73a75395327532b960964063403240b387b964736432649164529390426042b4713290716063407140614096749274b0746072764290427042) = box26397_7_gram17_run32 :=
  run_from_eq row26397Orientation.signs 32 1 0xb031b396b196b9a5ba73a75395327532b960964063403240b387b964736432649164529390426042b4713290716063407140614096749274b0746072764290427042 box26397_7_gram17_run0_eq (box26397_7_gram17_run32_eq)

def box26397_7_gram17 : Tree 12 := .close 33 0xb031b396b196b9a5ba73a75395327532b960964063403240b387b964736432649164529390426042b4713290716063407140614096749274b0746072764290427042
private theorem box26397_7_gram17_checked : box26397_7_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram17_run (by decide +kernel)

private def box26397_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram16_right.bind (run row26397Orientation.signs 32 0x209790b6b9a5b084967495a3ba7392537642934273429042804270426042953284328471b0618231423153213240714061402140213073203210b387219492747364607276427042))).map Grid.toRows)
private def box26397_7_gram18_run0 : Option (Grid 12) := box26397_7_gram18_run0Rows.map Grid.ofRows
private theorem box26397_7_gram18_run0_eq : (box26397_7_gram16_right.bind (run row26397Orientation.signs 32 0x209790b6b9a5b084967495a3ba7392537642934273429042804270426042953284328471b0618231423153213240714061402140213073203210b387219492747364607276427042)) = box26397_7_gram18_run0 := by decide +kernel

private def box26397_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram18_run0.bind (run row26397Orientation.signs 4 0x209790b6b9a5b084))).map Grid.toRows)
private def box26397_7_gram18_run32 : Option (Grid 12) := box26397_7_gram18_run32Rows.map Grid.ofRows
private theorem box26397_7_gram18_run32_eq : (box26397_7_gram18_run0.bind (run row26397Orientation.signs 4 0x209790b6b9a5b084)) = box26397_7_gram18_run32 := by decide +kernel

private theorem box26397_7_gram18_run : box26397_7_gram16_right.bind (run row26397Orientation.signs 36 0x209790b6b9a5b084967495a3ba7392537642934273429042804270426042953284328471b0618231423153213240714061402140213073203210b387219492747364607276427042) = box26397_7_gram18_run32 :=
  run_from_eq row26397Orientation.signs 32 4 0x209790b6b9a5b084967495a3ba7392537642934273429042804270426042953284328471b0618231423153213240714061402140213073203210b387219492747364607276427042 box26397_7_gram18_run0_eq (box26397_7_gram18_run32_eq)

def box26397_7_gram18 : Tree 12 := .close 36 0x209790b6b9a5b084967495a3ba7392537642934273429042804270426042953284328471b0618231423153213240714061402140213073203210b387219492747364607276427042
private theorem box26397_7_gram18_checked : box26397_7_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram18_run (by decide +kernel)

def box26397_7_gram16 : Tree 12 := .split 11 0x21607094916470645293609290426394967492747642 2 4 (-85895708277430) box26397_7_gram17 box26397_7_gram18
private theorem box26397_7_gram16_checked : box26397_7_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram16_run box26397_7_gram16_left_eq box26397_7_gram16_right_eq box26397_7_gram17_checked box26397_7_gram18_checked

def box26397_7_gram14 : Tree 12 := .split 1 0x3240 4 7 (-137144582048528) box26397_7_gram15 box26397_7_gram16
private theorem box26397_7_gram14_checked : box26397_7_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram14_run box26397_7_gram14_left_eq box26397_7_gram14_right_eq box26397_7_gram15_checked box26397_7_gram16_checked

private def box26397_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642))).map Grid.toRows)
private def box26397_7_gram19_run0 : Option (Grid 12) := box26397_7_gram19_run0Rows.map Grid.ofRows
private theorem box26397_7_gram19_run0_eq : (box26397_7_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642)) = box26397_7_gram19_run0 := by decide +kernel

private theorem box26397_7_gram19_run : box26397_7_gram13_right.bind (run row26397Orientation.signs 4 0x9042927470627642) = box26397_7_gram19_run0 :=
  box26397_7_gram19_run0_eq

private def box26397_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram19_run0 0 0 4 7 (-137144582048528) false).map Grid.toRows)
private def box26397_7_gram19_left : Option (Grid 12) := box26397_7_gram19_leftRows.map Grid.ofRows
private theorem box26397_7_gram19_left_eq : splitChild? row26397Orientation.signs box26397_7_gram19_run0 0 0 4 7 (-137144582048528) false = box26397_7_gram19_left := by decide +kernel

private def box26397_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_7_gram19_run0 0 0 4 7 (-137144582048528) true).map Grid.toRows)
private def box26397_7_gram19_right : Option (Grid 12) := box26397_7_gram19_rightRows.map Grid.ofRows
private theorem box26397_7_gram19_right_eq : splitChild? row26397Orientation.signs box26397_7_gram19_run0 0 0 4 7 (-137144582048528) true = box26397_7_gram19_right := by decide +kernel

private def box26397_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram19_left.bind (run row26397Orientation.signs 13 0x9074906270627642704296407420709492749074907270627642))).map Grid.toRows)
private def box26397_7_gram20_run0 : Option (Grid 12) := box26397_7_gram20_run0Rows.map Grid.ofRows
private theorem box26397_7_gram20_run0_eq : (box26397_7_gram19_left.bind (run row26397Orientation.signs 13 0x9074906270627642704296407420709492749074907270627642)) = box26397_7_gram20_run0 := by decide +kernel

private theorem box26397_7_gram20_run : box26397_7_gram19_left.bind (run row26397Orientation.signs 13 0x9074906270627642704296407420709492749074907270627642) = box26397_7_gram20_run0 :=
  box26397_7_gram20_run0_eq

def box26397_7_gram20 : Tree 12 := .close 13 0x9074906270627642704296407420709492749074907270627642
private theorem box26397_7_gram20_checked : box26397_7_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_7_gram20_run (by decide +kernel)

private def box26397_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_7_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062904296749274))).map Grid.toRows)
private def box26397_7_gram21_run0 : Option (Grid 12) := box26397_7_gram21_run0Rows.map Grid.ofRows
private theorem box26397_7_gram21_run0_eq : (box26397_7_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062904296749274)) = box26397_7_gram21_run0 := by decide +kernel

private theorem box26397_7_gram21_run : box26397_7_gram19_right.bind (run row26397Orientation.signs 7 0x7240742070949062904296749274) = box26397_7_gram21_run0 :=
  box26397_7_gram21_run0_eq

def box26397_7_gram21 : Tree 12 := .close 7 0x7240742070949062904296749274
private theorem box26397_7_gram21_checked : box26397_7_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_7_gram21_run (by decide +kernel)

def box26397_7_gram19 : Tree 12 := .split 4 0x9042927470627642 4 7 (-137144582048528) box26397_7_gram20 box26397_7_gram21
private theorem box26397_7_gram19_checked : box26397_7_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram19_run box26397_7_gram19_left_eq box26397_7_gram19_right_eq box26397_7_gram20_checked box26397_7_gram21_checked

def box26397_7_gram13 : Tree 12 := .split 0 0x0 2 4 (-64312672675880) box26397_7_gram14 box26397_7_gram19
private theorem box26397_7_gram13_checked : box26397_7_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram13_run box26397_7_gram13_left_eq box26397_7_gram13_right_eq box26397_7_gram14_checked box26397_7_gram19_checked

def box26397_7_gram11 : Tree 12 := .split 0 0x0 4 7 (-160344178163677) box26397_7_gram12 box26397_7_gram13
private theorem box26397_7_gram11_checked : box26397_7_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_7_gram11_run box26397_7_gram11_left_eq box26397_7_gram11_right_eq box26397_7_gram12_checked box26397_7_gram13_checked

def box26397_7_gram1 : Tree 12 := .split 0 0x0 2 4 (-107478743878980) box26397_7_gram2 box26397_7_gram11
theorem box26397_7_gram1_checked : box26397_7_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_7_gram1_run box26397_7_gram1_left_eq box26397_7_gram1_right_eq box26397_7_gram2_checked box26397_7_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
