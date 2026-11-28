module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box10.Bounds

/-! # Gram checks for row 17156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642))).map Grid.toRows)
private def box17156_10_gram1_run0 : Option (Grid 12) := box17156_10_gram1_run0Rows.map Grid.ofRows
private theorem box17156_10_gram1_run0_eq : (box17156_10_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642)) = box17156_10_gram1_run0 := by decide +kernel

private theorem box17156_10_gram1_run : box17156_10_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642) = box17156_10_gram1_run0 :=
  box17156_10_gram1_run0_eq

private def box17156_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram1_run0 0 0 1 2 (77117521004556) false).map Grid.toRows)
private def box17156_10_gram1_left : Option (Grid 12) := box17156_10_gram1_leftRows.map Grid.ofRows
private theorem box17156_10_gram1_left_eq : splitChild? row17156Orientation.signs box17156_10_gram1_run0 0 0 1 2 (77117521004556) false = box17156_10_gram1_left := by decide +kernel

private def box17156_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram1_run0 0 0 1 2 (77117521004556) true).map Grid.toRows)
private def box17156_10_gram1_right : Option (Grid 12) := box17156_10_gram1_rightRows.map Grid.ofRows
private theorem box17156_10_gram1_right_eq : splitChild? row17156Orientation.signs box17156_10_gram1_run0 0 0 1 2 (77117521004556) true = box17156_10_gram1_right := by decide +kernel

private theorem box17156_10_gram2_run : box17156_10_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram1_left

private def box17156_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram1_left 0 0 1 6 (-163038303686166) false).map Grid.toRows)
private def box17156_10_gram2_left : Option (Grid 12) := box17156_10_gram2_leftRows.map Grid.ofRows
private theorem box17156_10_gram2_left_eq : splitChild? row17156Orientation.signs box17156_10_gram1_left 0 0 1 6 (-163038303686166) false = box17156_10_gram2_left := by decide +kernel

private def box17156_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram1_left 0 0 1 6 (-163038303686166) true).map Grid.toRows)
private def box17156_10_gram2_right : Option (Grid 12) := box17156_10_gram2_rightRows.map Grid.ofRows
private theorem box17156_10_gram2_right_eq : splitChild? row17156Orientation.signs box17156_10_gram1_left 0 0 1 6 (-163038303686166) true = box17156_10_gram2_right := by decide +kernel

private def box17156_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_10_gram3_run0 : Option (Grid 12) := box17156_10_gram3_run0Rows.map Grid.ofRows
private theorem box17156_10_gram3_run0_eq : (box17156_10_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_10_gram3_run0 := by decide +kernel

private theorem box17156_10_gram3_run : box17156_10_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_10_gram3_run0 :=
  box17156_10_gram3_run0_eq

private def box17156_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram3_run0 0 0 1 2 (47309305787937) false).map Grid.toRows)
private def box17156_10_gram3_left : Option (Grid 12) := box17156_10_gram3_leftRows.map Grid.ofRows
private theorem box17156_10_gram3_left_eq : splitChild? row17156Orientation.signs box17156_10_gram3_run0 0 0 1 2 (47309305787937) false = box17156_10_gram3_left := by decide +kernel

private def box17156_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram3_run0 0 0 1 2 (47309305787937) true).map Grid.toRows)
private def box17156_10_gram3_right : Option (Grid 12) := box17156_10_gram3_rightRows.map Grid.ofRows
private theorem box17156_10_gram3_right_eq : splitChild? row17156Orientation.signs box17156_10_gram3_run0 0 0 1 2 (47309305787937) true = box17156_10_gram3_right := by decide +kernel

private theorem box17156_10_gram4_run : box17156_10_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram3_left

private def box17156_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram3_left 0 0 1 6 (-185444990900470) false).map Grid.toRows)
private def box17156_10_gram4_left : Option (Grid 12) := box17156_10_gram4_leftRows.map Grid.ofRows
private theorem box17156_10_gram4_left_eq : splitChild? row17156Orientation.signs box17156_10_gram3_left 0 0 1 6 (-185444990900470) false = box17156_10_gram4_left := by decide +kernel

private def box17156_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram3_left 0 0 1 6 (-185444990900470) true).map Grid.toRows)
private def box17156_10_gram4_right : Option (Grid 12) := box17156_10_gram4_rightRows.map Grid.ofRows
private theorem box17156_10_gram4_right_eq : splitChild? row17156Orientation.signs box17156_10_gram3_left 0 0 1 6 (-185444990900470) true = box17156_10_gram4_right := by decide +kernel

private def box17156_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_10_gram5_run0 : Option (Grid 12) := box17156_10_gram5_run0Rows.map Grid.ofRows
private theorem box17156_10_gram5_run0_eq : (box17156_10_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_10_gram5_run0 := by decide +kernel

private theorem box17156_10_gram5_run : box17156_10_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_10_gram5_run0 :=
  box17156_10_gram5_run0_eq

def box17156_10_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_10_gram5_checked : box17156_10_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram5_run (by decide +kernel)

private theorem box17156_10_gram6_run : box17156_10_gram4_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram4_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram4_right

private def box17156_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram4_right 0 0 1 2 (35857512326093) false).map Grid.toRows)
private def box17156_10_gram6_left : Option (Grid 12) := box17156_10_gram6_leftRows.map Grid.ofRows
private theorem box17156_10_gram6_left_eq : splitChild? row17156Orientation.signs box17156_10_gram4_right 0 0 1 2 (35857512326093) false = box17156_10_gram6_left := by decide +kernel

private def box17156_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram4_right 0 0 1 2 (35857512326093) true).map Grid.toRows)
private def box17156_10_gram6_right : Option (Grid 12) := box17156_10_gram6_rightRows.map Grid.ofRows
private theorem box17156_10_gram6_right_eq : splitChild? row17156Orientation.signs box17156_10_gram4_right 0 0 1 2 (35857512326093) true = box17156_10_gram6_right := by decide +kernel

private def box17156_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram6_left.bind (run row17156Orientation.signs 10 0x7490946071627062403143216021402182103210))).map Grid.toRows)
private def box17156_10_gram7_run0 : Option (Grid 12) := box17156_10_gram7_run0Rows.map Grid.ofRows
private theorem box17156_10_gram7_run0_eq : (box17156_10_gram6_left.bind (run row17156Orientation.signs 10 0x7490946071627062403143216021402182103210)) = box17156_10_gram7_run0 := by decide +kernel

private theorem box17156_10_gram7_run : box17156_10_gram6_left.bind (run row17156Orientation.signs 10 0x7490946071627062403143216021402182103210) = box17156_10_gram7_run0 :=
  box17156_10_gram7_run0_eq

private def box17156_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram7_run0 0 0 1 6 (-174241647293318) false).map Grid.toRows)
private def box17156_10_gram7_left : Option (Grid 12) := box17156_10_gram7_leftRows.map Grid.ofRows
private theorem box17156_10_gram7_left_eq : splitChild? row17156Orientation.signs box17156_10_gram7_run0 0 0 1 6 (-174241647293318) false = box17156_10_gram7_left := by decide +kernel

private def box17156_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram7_run0 0 0 1 6 (-174241647293318) true).map Grid.toRows)
private def box17156_10_gram7_right : Option (Grid 12) := box17156_10_gram7_rightRows.map Grid.ofRows
private theorem box17156_10_gram7_right_eq : splitChild? row17156Orientation.signs box17156_10_gram7_run0 0 0 1 6 (-174241647293318) true = box17156_10_gram7_right := by decide +kernel

private def box17156_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram7_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_10_gram8_run0 : Option (Grid 12) := box17156_10_gram8_run0Rows.map Grid.ofRows
private theorem box17156_10_gram8_run0_eq : (box17156_10_gram7_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_10_gram8_run0 := by decide +kernel

private theorem box17156_10_gram8_run : box17156_10_gram7_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_10_gram8_run0 :=
  box17156_10_gram8_run0_eq

def box17156_10_gram8 : Tree 12 := .close 1 0x6210
private theorem box17156_10_gram8_checked : box17156_10_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram8_run (by decide +kernel)

private def box17156_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram7_right.bind (run row17156Orientation.signs 32 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187b2a47164a142ba3287a19871a2717421a321b3a8b2a47164ba43a142a2717421a32174a67164a672a142a2717490a2767164b2437062a6425142946142616021))).map Grid.toRows)
private def box17156_10_gram9_run0 : Option (Grid 12) := box17156_10_gram9_run0Rows.map Grid.ofRows
private theorem box17156_10_gram9_run0_eq : (box17156_10_gram7_right.bind (run row17156Orientation.signs 32 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187b2a47164a142ba3287a19871a2717421a321b3a8b2a47164ba43a142a2717421a32174a67164a672a142a2717490a2767164b2437062a6425142946142616021)) = box17156_10_gram9_run0 := by decide +kernel

private def box17156_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram9_run0.bind (run row17156Orientation.signs 19 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187))).map Grid.toRows)
private def box17156_10_gram9_run32 : Option (Grid 12) := box17156_10_gram9_run32Rows.map Grid.ofRows
private theorem box17156_10_gram9_run32_eq : (box17156_10_gram9_run0.bind (run row17156Orientation.signs 19 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187)) = box17156_10_gram9_run32 := by decide +kernel

private theorem box17156_10_gram9_run : box17156_10_gram7_right.bind (run row17156Orientation.signs 51 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187b2a47164a142ba3287a19871a2717421a321b3a8b2a47164ba43a142a2717421a32174a67164a672a142a2717490a2767164b2437062a6425142946142616021) = box17156_10_gram9_run32 :=
  run_from_eq row17156Orientation.signs 32 19 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187b2a47164a142ba3287a19871a2717421a321b3a8b2a47164ba43a142a2717421a32174a67164a672a142a2717490a2767164b2437062a6425142946142616021 box17156_10_gram9_run0_eq (box17156_10_gram9_run32_eq)

def box17156_10_gram9 : Tree 12 := .close 51 0x51b4b15454b351939183b152813282a132819871a271827154215321b3a882a7519791875187b2a47164a142ba3287a19871a2717421a321b3a8b2a47164ba43a142a2717421a32174a67164a672a142a2717490a2767164b2437062a6425142946142616021
private theorem box17156_10_gram9_checked : box17156_10_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram9_run (by decide +kernel)

def box17156_10_gram7 : Tree 12 := .split 10 0x7490946071627062403143216021402182103210 1 6 (-174241647293318) box17156_10_gram8 box17156_10_gram9
private theorem box17156_10_gram7_checked : box17156_10_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram7_run box17156_10_gram7_left_eq box17156_10_gram7_right_eq box17156_10_gram8_checked box17156_10_gram9_checked

private def box17156_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram6_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram10_run0 : Option (Grid 12) := box17156_10_gram10_run0Rows.map Grid.ofRows
private theorem box17156_10_gram10_run0_eq : (box17156_10_gram6_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram10_run0 := by decide +kernel

private theorem box17156_10_gram10_run : box17156_10_gram6_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram10_run0 :=
  box17156_10_gram10_run0_eq

def box17156_10_gram10 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram10_checked : box17156_10_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram10_run (by decide +kernel)

def box17156_10_gram6 : Tree 12 := .split 0 0x0 1 2 (35857512326093) box17156_10_gram7 box17156_10_gram10
private theorem box17156_10_gram6_checked : box17156_10_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram6_run box17156_10_gram6_left_eq box17156_10_gram6_right_eq box17156_10_gram7_checked box17156_10_gram10_checked

def box17156_10_gram4 : Tree 12 := .split 0 0x0 1 6 (-185444990900470) box17156_10_gram5 box17156_10_gram6
private theorem box17156_10_gram4_checked : box17156_10_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram4_run box17156_10_gram4_left_eq box17156_10_gram4_right_eq box17156_10_gram5_checked box17156_10_gram6_checked

private def box17156_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram11_run0 : Option (Grid 12) := box17156_10_gram11_run0Rows.map Grid.ofRows
private theorem box17156_10_gram11_run0_eq : (box17156_10_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram11_run0 := by decide +kernel

private theorem box17156_10_gram11_run : box17156_10_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram11_run0 :=
  box17156_10_gram11_run0_eq

def box17156_10_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram11_checked : box17156_10_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram11_run (by decide +kernel)

def box17156_10_gram3 : Tree 12 := .split 1 0x9160 1 2 (47309305787937) box17156_10_gram4 box17156_10_gram11
private theorem box17156_10_gram3_checked : box17156_10_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram3_run box17156_10_gram3_left_eq box17156_10_gram3_right_eq box17156_10_gram4_checked box17156_10_gram11_checked

private theorem box17156_10_gram12_run : box17156_10_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram2_right

private def box17156_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram2_right 0 0 1 2 (50761619934403) false).map Grid.toRows)
private def box17156_10_gram12_left : Option (Grid 12) := box17156_10_gram12_leftRows.map Grid.ofRows
private theorem box17156_10_gram12_left_eq : splitChild? row17156Orientation.signs box17156_10_gram2_right 0 0 1 2 (50761619934403) false = box17156_10_gram12_left := by decide +kernel

private def box17156_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram2_right 0 0 1 2 (50761619934403) true).map Grid.toRows)
private def box17156_10_gram12_right : Option (Grid 12) := box17156_10_gram12_rightRows.map Grid.ofRows
private theorem box17156_10_gram12_right_eq : splitChild? row17156Orientation.signs box17156_10_gram2_right 0 0 1 2 (50761619934403) true = box17156_10_gram12_right := by decide +kernel

private theorem box17156_10_gram13_run : box17156_10_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram12_left

private def box17156_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram12_left 0 0 1 6 (-140631616471862) false).map Grid.toRows)
private def box17156_10_gram13_left : Option (Grid 12) := box17156_10_gram13_leftRows.map Grid.ofRows
private theorem box17156_10_gram13_left_eq : splitChild? row17156Orientation.signs box17156_10_gram12_left 0 0 1 6 (-140631616471862) false = box17156_10_gram13_left := by decide +kernel

private def box17156_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram12_left 0 0 1 6 (-140631616471862) true).map Grid.toRows)
private def box17156_10_gram13_right : Option (Grid 12) := box17156_10_gram13_rightRows.map Grid.ofRows
private theorem box17156_10_gram13_right_eq : splitChild? row17156Orientation.signs box17156_10_gram12_left 0 0 1 6 (-140631616471862) true = box17156_10_gram13_right := by decide +kernel

private theorem box17156_10_gram14_run : box17156_10_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram13_left

private def box17156_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram13_left 0 0 1 2 (37583669399326) false).map Grid.toRows)
private def box17156_10_gram14_left : Option (Grid 12) := box17156_10_gram14_leftRows.map Grid.ofRows
private theorem box17156_10_gram14_left_eq : splitChild? row17156Orientation.signs box17156_10_gram13_left 0 0 1 2 (37583669399326) false = box17156_10_gram14_left := by decide +kernel

private def box17156_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram13_left 0 0 1 2 (37583669399326) true).map Grid.toRows)
private def box17156_10_gram14_right : Option (Grid 12) := box17156_10_gram14_rightRows.map Grid.ofRows
private theorem box17156_10_gram14_right_eq : splitChild? row17156Orientation.signs box17156_10_gram13_left 0 0 1 2 (37583669399326) true = box17156_10_gram14_right := by decide +kernel

private def box17156_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210))).map Grid.toRows)
private def box17156_10_gram15_run0 : Option (Grid 12) := box17156_10_gram15_run0Rows.map Grid.ofRows
private theorem box17156_10_gram15_run0_eq : (box17156_10_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210)) = box17156_10_gram15_run0 := by decide +kernel

private theorem box17156_10_gram15_run : box17156_10_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210) = box17156_10_gram15_run0 :=
  box17156_10_gram15_run0_eq

private def box17156_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram15_run0 0 0 1 6 (-151834960079014) false).map Grid.toRows)
private def box17156_10_gram15_left : Option (Grid 12) := box17156_10_gram15_leftRows.map Grid.ofRows
private theorem box17156_10_gram15_left_eq : splitChild? row17156Orientation.signs box17156_10_gram15_run0 0 0 1 6 (-151834960079014) false = box17156_10_gram15_left := by decide +kernel

private def box17156_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram15_run0 0 0 1 6 (-151834960079014) true).map Grid.toRows)
private def box17156_10_gram15_right : Option (Grid 12) := box17156_10_gram15_rightRows.map Grid.ofRows
private theorem box17156_10_gram15_right_eq : splitChild? row17156Orientation.signs box17156_10_gram15_run0 0 0 1 6 (-151834960079014) true = box17156_10_gram15_right := by decide +kernel

private def box17156_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162))).map Grid.toRows)
private def box17156_10_gram16_run0 : Option (Grid 12) := box17156_10_gram16_run0Rows.map Grid.ofRows
private theorem box17156_10_gram16_run0_eq : (box17156_10_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162)) = box17156_10_gram16_run0 := by decide +kernel

private theorem box17156_10_gram16_run : box17156_10_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162) = box17156_10_gram16_run0 :=
  box17156_10_gram16_run0_eq

private def box17156_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram16_run0 0 0 1 2 (30994694131788) false).map Grid.toRows)
private def box17156_10_gram16_left : Option (Grid 12) := box17156_10_gram16_leftRows.map Grid.ofRows
private theorem box17156_10_gram16_left_eq : splitChild? row17156Orientation.signs box17156_10_gram16_run0 0 0 1 2 (30994694131788) false = box17156_10_gram16_left := by decide +kernel

private def box17156_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram16_run0 0 0 1 2 (30994694131788) true).map Grid.toRows)
private def box17156_10_gram16_right : Option (Grid 12) := box17156_10_gram16_rightRows.map Grid.ofRows
private theorem box17156_10_gram16_right_eq : splitChild? row17156Orientation.signs box17156_10_gram16_run0 0 0 1 2 (30994694131788) true = box17156_10_gram16_right := by decide +kernel

private def box17156_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram16_left.bind (run row17156Orientation.signs 13 0xa281a27182a77162a14287a1a2717164742174a6a672a2718210))).map Grid.toRows)
private def box17156_10_gram17_run0 : Option (Grid 12) := box17156_10_gram17_run0Rows.map Grid.ofRows
private theorem box17156_10_gram17_run0_eq : (box17156_10_gram16_left.bind (run row17156Orientation.signs 13 0xa281a27182a77162a14287a1a2717164742174a6a672a2718210)) = box17156_10_gram17_run0 := by decide +kernel

private theorem box17156_10_gram17_run : box17156_10_gram16_left.bind (run row17156Orientation.signs 13 0xa281a27182a77162a14287a1a2717164742174a6a672a2718210) = box17156_10_gram17_run0 :=
  box17156_10_gram17_run0_eq

def box17156_10_gram17 : Tree 12 := .close 13 0xa281a27182a77162a14287a1a2717164742174a6a672a2718210
private theorem box17156_10_gram17_checked : box17156_10_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram17_run (by decide +kernel)

private def box17156_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram16_right.bind (run row17156Orientation.signs 32 0xa281a2718251852151b75187b1a6b783827381a2a142b732b13287a1a2717321b3a8519782b686a4b2a47164ba43b7439143a672a342a142a2717421732173647164b24371625142743263417321432182103210))).map Grid.toRows)
private def box17156_10_gram18_run0 : Option (Grid 12) := box17156_10_gram18_run0Rows.map Grid.ofRows
private theorem box17156_10_gram18_run0_eq : (box17156_10_gram16_right.bind (run row17156Orientation.signs 32 0xa281a2718251852151b75187b1a6b783827381a2a142b732b13287a1a2717321b3a8519782b686a4b2a47164ba43b7439143a672a342a142a2717421732173647164b24371625142743263417321432182103210)) = box17156_10_gram18_run0 := by decide +kernel

private def box17156_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram18_run0.bind (run row17156Orientation.signs 10 0xa281a2718251852151b75187b1a6b783827381a2))).map Grid.toRows)
private def box17156_10_gram18_run32 : Option (Grid 12) := box17156_10_gram18_run32Rows.map Grid.ofRows
private theorem box17156_10_gram18_run32_eq : (box17156_10_gram18_run0.bind (run row17156Orientation.signs 10 0xa281a2718251852151b75187b1a6b783827381a2)) = box17156_10_gram18_run32 := by decide +kernel

private theorem box17156_10_gram18_run : box17156_10_gram16_right.bind (run row17156Orientation.signs 42 0xa281a2718251852151b75187b1a6b783827381a2a142b732b13287a1a2717321b3a8519782b686a4b2a47164ba43b7439143a672a342a142a2717421732173647164b24371625142743263417321432182103210) = box17156_10_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 10 0xa281a2718251852151b75187b1a6b783827381a2a142b732b13287a1a2717321b3a8519782b686a4b2a47164ba43b7439143a672a342a142a2717421732173647164b24371625142743263417321432182103210 box17156_10_gram18_run0_eq (box17156_10_gram18_run32_eq)

def box17156_10_gram18 : Tree 12 := .close 42 0xa281a2718251852151b75187b1a6b783827381a2a142b732b13287a1a2717321b3a8519782b686a4b2a47164ba43b7439143a672a342a142a2717421732173647164b24371625142743263417321432182103210
private theorem box17156_10_gram18_checked : box17156_10_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram18_run (by decide +kernel)

def box17156_10_gram16 : Tree 12 := .split 5 0x71647496946191647162 1 2 (30994694131788) box17156_10_gram17 box17156_10_gram18
private theorem box17156_10_gram16_checked : box17156_10_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram16_run box17156_10_gram16_left_eq box17156_10_gram16_right_eq box17156_10_gram17_checked box17156_10_gram18_checked

private def box17156_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram15_right.bind (run row17156Orientation.signs 26 0x82b5b2a4ba84843282a18571a27182a7a14287a1a27151977162716474a6a672a642a2717164b2437496a276a642514294614261))).map Grid.toRows)
private def box17156_10_gram19_run0 : Option (Grid 12) := box17156_10_gram19_run0Rows.map Grid.ofRows
private theorem box17156_10_gram19_run0_eq : (box17156_10_gram15_right.bind (run row17156Orientation.signs 26 0x82b5b2a4ba84843282a18571a27182a7a14287a1a27151977162716474a6a672a642a2717164b2437496a276a642514294614261)) = box17156_10_gram19_run0 := by decide +kernel

private theorem box17156_10_gram19_run : box17156_10_gram15_right.bind (run row17156Orientation.signs 26 0x82b5b2a4ba84843282a18571a27182a7a14287a1a27151977162716474a6a672a642a2717164b2437496a276a642514294614261) = box17156_10_gram19_run0 :=
  box17156_10_gram19_run0_eq

def box17156_10_gram19 : Tree 12 := .close 26 0x82b5b2a4ba84843282a18571a27182a7a14287a1a27151977162716474a6a672a642a2717164b2437496a276a642514294614261
private theorem box17156_10_gram19_checked : box17156_10_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram19_run (by decide +kernel)

def box17156_10_gram15 : Tree 12 := .split 6 0x914394607162432140213210 1 6 (-151834960079014) box17156_10_gram16 box17156_10_gram19
private theorem box17156_10_gram15_checked : box17156_10_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram15_run box17156_10_gram15_left_eq box17156_10_gram15_right_eq box17156_10_gram16_checked box17156_10_gram19_checked

private def box17156_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram14_right.bind (run row17156Orientation.signs 7 0xb243716251425432513243213210))).map Grid.toRows)
private def box17156_10_gram20_run0 : Option (Grid 12) := box17156_10_gram20_run0Rows.map Grid.ofRows
private theorem box17156_10_gram20_run0_eq : (box17156_10_gram14_right.bind (run row17156Orientation.signs 7 0xb243716251425432513243213210)) = box17156_10_gram20_run0 := by decide +kernel

private theorem box17156_10_gram20_run : box17156_10_gram14_right.bind (run row17156Orientation.signs 7 0xb243716251425432513243213210) = box17156_10_gram20_run0 :=
  box17156_10_gram20_run0_eq

private def box17156_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram20_run0 0 0 1 6 (-151834960079014) false).map Grid.toRows)
private def box17156_10_gram20_left : Option (Grid 12) := box17156_10_gram20_leftRows.map Grid.ofRows
private theorem box17156_10_gram20_left_eq : splitChild? row17156Orientation.signs box17156_10_gram20_run0 0 0 1 6 (-151834960079014) false = box17156_10_gram20_left := by decide +kernel

private def box17156_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram20_run0 0 0 1 6 (-151834960079014) true).map Grid.toRows)
private def box17156_10_gram20_right : Option (Grid 12) := box17156_10_gram20_rightRows.map Grid.ofRows
private theorem box17156_10_gram20_right_eq : splitChild? row17156Orientation.signs box17156_10_gram20_run0 0 0 1 6 (-151834960079014) true = box17156_10_gram20_right := by decide +kernel

private def box17156_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram20_left.bind (run row17156Orientation.signs 22 0x21a882b5b2a4b25454b3ba328571a2715321b3a851877164ba43a342a14287a1a27174217164743273217162))).map Grid.toRows)
private def box17156_10_gram21_run0 : Option (Grid 12) := box17156_10_gram21_run0Rows.map Grid.ofRows
private theorem box17156_10_gram21_run0_eq : (box17156_10_gram20_left.bind (run row17156Orientation.signs 22 0x21a882b5b2a4b25454b3ba328571a2715321b3a851877164ba43a342a14287a1a27174217164743273217162)) = box17156_10_gram21_run0 := by decide +kernel

private theorem box17156_10_gram21_run : box17156_10_gram20_left.bind (run row17156Orientation.signs 22 0x21a882b5b2a4b25454b3ba328571a2715321b3a851877164ba43a342a14287a1a27174217164743273217162) = box17156_10_gram21_run0 :=
  box17156_10_gram21_run0_eq

def box17156_10_gram21 : Tree 12 := .close 22 0x21a882b5b2a4b25454b3ba328571a2715321b3a851877164ba43a342a14287a1a27174217164743273217162
private theorem box17156_10_gram21_checked : box17156_10_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram21_run (by decide +kernel)

private theorem box17156_10_gram22_run : box17156_10_gram20_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram20_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram20_right

private def box17156_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram20_right 0 0 1 2 (44172644666864) false).map Grid.toRows)
private def box17156_10_gram22_left : Option (Grid 12) := box17156_10_gram22_leftRows.map Grid.ofRows
private theorem box17156_10_gram22_left_eq : splitChild? row17156Orientation.signs box17156_10_gram20_right 0 0 1 2 (44172644666864) false = box17156_10_gram22_left := by decide +kernel

private def box17156_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram20_right 0 0 1 2 (44172644666864) true).map Grid.toRows)
private def box17156_10_gram22_right : Option (Grid 12) := box17156_10_gram22_rightRows.map Grid.ofRows
private theorem box17156_10_gram22_right_eq : splitChild? row17156Orientation.signs box17156_10_gram20_right 0 0 1 2 (44172644666864) true = box17156_10_gram22_right := by decide +kernel

private def box17156_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram22_left.bind (run row17156Orientation.signs 22 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271716473627162735274326341732143213210))).map Grid.toRows)
private def box17156_10_gram23_run0 : Option (Grid 12) := box17156_10_gram23_run0Rows.map Grid.ofRows
private theorem box17156_10_gram23_run0_eq : (box17156_10_gram22_left.bind (run row17156Orientation.signs 22 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271716473627162735274326341732143213210)) = box17156_10_gram23_run0 := by decide +kernel

private theorem box17156_10_gram23_run : box17156_10_gram22_left.bind (run row17156Orientation.signs 22 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271716473627162735274326341732143213210) = box17156_10_gram23_run0 :=
  box17156_10_gram23_run0_eq

def box17156_10_gram23 : Tree 12 := .close 22 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271716473627162735274326341732143213210
private theorem box17156_10_gram23_checked : box17156_10_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram23_run (by decide +kernel)

private def box17156_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram22_right.bind (run row17156Orientation.signs 28 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a27174217164736271627352743263417321632143213210))).map Grid.toRows)
private def box17156_10_gram24_run0 : Option (Grid 12) := box17156_10_gram24_run0Rows.map Grid.ofRows
private theorem box17156_10_gram24_run0_eq : (box17156_10_gram22_right.bind (run row17156Orientation.signs 28 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a27174217164736271627352743263417321632143213210)) = box17156_10_gram24_run0 := by decide +kernel

private theorem box17156_10_gram24_run : box17156_10_gram22_right.bind (run row17156Orientation.signs 28 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a27174217164736271627352743263417321632143213210) = box17156_10_gram24_run0 :=
  box17156_10_gram24_run0_eq

def box17156_10_gram24 : Tree 12 := .close 28 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a27174217164736271627352743263417321632143213210
private theorem box17156_10_gram24_checked : box17156_10_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram24_run (by decide +kernel)

def box17156_10_gram22 : Tree 12 := .split 0 0x0 1 2 (44172644666864) box17156_10_gram23 box17156_10_gram24
private theorem box17156_10_gram22_checked : box17156_10_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram22_run box17156_10_gram22_left_eq box17156_10_gram22_right_eq box17156_10_gram23_checked box17156_10_gram24_checked

def box17156_10_gram20 : Tree 12 := .split 7 0xb243716251425432513243213210 1 6 (-151834960079014) box17156_10_gram21 box17156_10_gram22
private theorem box17156_10_gram20_checked : box17156_10_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram20_run box17156_10_gram20_left_eq box17156_10_gram20_right_eq box17156_10_gram21_checked box17156_10_gram22_checked

def box17156_10_gram14 : Tree 12 := .split 0 0x0 1 2 (37583669399326) box17156_10_gram15 box17156_10_gram20
private theorem box17156_10_gram14_checked : box17156_10_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram14_run box17156_10_gram14_left_eq box17156_10_gram14_right_eq box17156_10_gram15_checked box17156_10_gram20_checked

private theorem box17156_10_gram25_run : box17156_10_gram13_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram13_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram13_right

private def box17156_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram13_right 0 0 1 2 (37583669399326) false).map Grid.toRows)
private def box17156_10_gram25_left : Option (Grid 12) := box17156_10_gram25_leftRows.map Grid.ofRows
private theorem box17156_10_gram25_left_eq : splitChild? row17156Orientation.signs box17156_10_gram13_right 0 0 1 2 (37583669399326) false = box17156_10_gram25_left := by decide +kernel

private def box17156_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram13_right 0 0 1 2 (37583669399326) true).map Grid.toRows)
private def box17156_10_gram25_right : Option (Grid 12) := box17156_10_gram25_rightRows.map Grid.ofRows
private theorem box17156_10_gram25_right_eq : splitChild? row17156Orientation.signs box17156_10_gram13_right 0 0 1 2 (37583669399326) true = box17156_10_gram25_right := by decide +kernel

private def box17156_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram25_left.bind (run row17156Orientation.signs 3 0x432142613210))).map Grid.toRows)
private def box17156_10_gram26_run0 : Option (Grid 12) := box17156_10_gram26_run0Rows.map Grid.ofRows
private theorem box17156_10_gram26_run0_eq : (box17156_10_gram25_left.bind (run row17156Orientation.signs 3 0x432142613210)) = box17156_10_gram26_run0 := by decide +kernel

private theorem box17156_10_gram26_run : box17156_10_gram25_left.bind (run row17156Orientation.signs 3 0x432142613210) = box17156_10_gram26_run0 :=
  box17156_10_gram26_run0_eq

private def box17156_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram26_run0 0 0 1 6 (-129428272864710) false).map Grid.toRows)
private def box17156_10_gram26_left : Option (Grid 12) := box17156_10_gram26_leftRows.map Grid.ofRows
private theorem box17156_10_gram26_left_eq : splitChild? row17156Orientation.signs box17156_10_gram26_run0 0 0 1 6 (-129428272864710) false = box17156_10_gram26_left := by decide +kernel

private def box17156_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram26_run0 0 0 1 6 (-129428272864710) true).map Grid.toRows)
private def box17156_10_gram26_right : Option (Grid 12) := box17156_10_gram26_rightRows.map Grid.ofRows
private theorem box17156_10_gram26_right_eq : splitChild? row17156Orientation.signs box17156_10_gram26_run0 0 0 1 6 (-129428272864710) true = box17156_10_gram26_right := by decide +kernel

private def box17156_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram26_left.bind (run row17156Orientation.signs 11 0x62a7a621a276a672a642a276a672a642a276a6424261))).map Grid.toRows)
private def box17156_10_gram27_run0 : Option (Grid 12) := box17156_10_gram27_run0Rows.map Grid.ofRows
private theorem box17156_10_gram27_run0_eq : (box17156_10_gram26_left.bind (run row17156Orientation.signs 11 0x62a7a621a276a672a642a276a672a642a276a6424261)) = box17156_10_gram27_run0 := by decide +kernel

private theorem box17156_10_gram27_run : box17156_10_gram26_left.bind (run row17156Orientation.signs 11 0x62a7a621a276a672a642a276a672a642a276a6424261) = box17156_10_gram27_run0 :=
  box17156_10_gram27_run0_eq

def box17156_10_gram27 : Tree 12 := .close 11 0x62a7a621a276a672a642a276a672a642a276a6424261
private theorem box17156_10_gram27_checked : box17156_10_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram27_run (by decide +kernel)

private def box17156_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram26_right.bind (run row17156Orientation.signs 5 0x64324261326163416321))).map Grid.toRows)
private def box17156_10_gram28_run0 : Option (Grid 12) := box17156_10_gram28_run0Rows.map Grid.ofRows
private theorem box17156_10_gram28_run0_eq : (box17156_10_gram26_right.bind (run row17156Orientation.signs 5 0x64324261326163416321)) = box17156_10_gram28_run0 := by decide +kernel

private theorem box17156_10_gram28_run : box17156_10_gram26_right.bind (run row17156Orientation.signs 5 0x64324261326163416321) = box17156_10_gram28_run0 :=
  box17156_10_gram28_run0_eq

def box17156_10_gram28 : Tree 12 := .close 5 0x64324261326163416321
private theorem box17156_10_gram28_checked : box17156_10_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram28_run (by decide +kernel)

def box17156_10_gram26 : Tree 12 := .split 3 0x432142613210 1 6 (-129428272864710) box17156_10_gram27 box17156_10_gram28
private theorem box17156_10_gram26_checked : box17156_10_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram26_run box17156_10_gram26_left_eq box17156_10_gram26_right_eq box17156_10_gram27_checked box17156_10_gram28_checked

private def box17156_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram25_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210))).map Grid.toRows)
private def box17156_10_gram29_run0 : Option (Grid 12) := box17156_10_gram29_run0Rows.map Grid.ofRows
private theorem box17156_10_gram29_run0_eq : (box17156_10_gram25_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210)) = box17156_10_gram29_run0 := by decide +kernel

private theorem box17156_10_gram29_run : box17156_10_gram25_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210) = box17156_10_gram29_run0 :=
  box17156_10_gram29_run0_eq

private def box17156_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram29_run0 0 0 1 6 (-129428272864710) false).map Grid.toRows)
private def box17156_10_gram29_left : Option (Grid 12) := box17156_10_gram29_leftRows.map Grid.ofRows
private theorem box17156_10_gram29_left_eq : splitChild? row17156Orientation.signs box17156_10_gram29_run0 0 0 1 6 (-129428272864710) false = box17156_10_gram29_left := by decide +kernel

private def box17156_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram29_run0 0 0 1 6 (-129428272864710) true).map Grid.toRows)
private def box17156_10_gram29_right : Option (Grid 12) := box17156_10_gram29_rightRows.map Grid.ofRows
private theorem box17156_10_gram29_right_eq : splitChild? row17156Orientation.signs box17156_10_gram29_run0 0 0 1 6 (-129428272864710) true = box17156_10_gram29_right := by decide +kernel

private def box17156_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram29_left.bind (run row17156Orientation.signs 30 0x21a8a27682b5b2a4a164a6728571a271ba61a62171205197b1a6a164a672a142703287a1a671a2717321b24391437362716273647164514274324261))).map Grid.toRows)
private def box17156_10_gram30_run0 : Option (Grid 12) := box17156_10_gram30_run0Rows.map Grid.ofRows
private theorem box17156_10_gram30_run0_eq : (box17156_10_gram29_left.bind (run row17156Orientation.signs 30 0x21a8a27682b5b2a4a164a6728571a271ba61a62171205197b1a6a164a672a142703287a1a671a2717321b24391437362716273647164514274324261)) = box17156_10_gram30_run0 := by decide +kernel

private theorem box17156_10_gram30_run : box17156_10_gram29_left.bind (run row17156Orientation.signs 30 0x21a8a27682b5b2a4a164a6728571a271ba61a62171205197b1a6a164a672a142703287a1a671a2717321b24391437362716273647164514274324261) = box17156_10_gram30_run0 :=
  box17156_10_gram30_run0_eq

def box17156_10_gram30 : Tree 12 := .close 30 0x21a8a27682b5b2a4a164a6728571a271ba61a62171205197b1a6a164a672a142703287a1a671a2717321b24391437362716273647164514274324261
private theorem box17156_10_gram30_checked : box17156_10_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram30_run (by decide +kernel)

private def box17156_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram29_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a164b2634263ba43a672a372a6718571a271613071206310519791637063736271625142326160316321))).map Grid.toRows)
private def box17156_10_gram31_run0 : Option (Grid 12) := box17156_10_gram31_run0Rows.map Grid.ofRows
private theorem box17156_10_gram31_run0_eq : (box17156_10_gram29_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a164b2634263ba43a672a372a6718571a271613071206310519791637063736271625142326160316321)) = box17156_10_gram31_run0 := by decide +kernel

private theorem box17156_10_gram31_run : box17156_10_gram29_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4a164b2634263ba43a672a372a6718571a271613071206310519791637063736271625142326160316321) = box17156_10_gram31_run0 :=
  box17156_10_gram31_run0_eq

def box17156_10_gram31 : Tree 12 := .close 25 0x21a8a27682b5b2a4a164b2634263ba43a672a372a6718571a271613071206310519791637063736271625142326160316321
private theorem box17156_10_gram31_checked : box17156_10_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram31_run (by decide +kernel)

def box17156_10_gram29 : Tree 12 := .split 6 0x716474327362634143213210 1 6 (-129428272864710) box17156_10_gram30 box17156_10_gram31
private theorem box17156_10_gram29_checked : box17156_10_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram29_run box17156_10_gram29_left_eq box17156_10_gram29_right_eq box17156_10_gram30_checked box17156_10_gram31_checked

def box17156_10_gram25 : Tree 12 := .split 0 0x0 1 2 (37583669399326) box17156_10_gram26 box17156_10_gram29
private theorem box17156_10_gram25_checked : box17156_10_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram25_run box17156_10_gram25_left_eq box17156_10_gram25_right_eq box17156_10_gram26_checked box17156_10_gram29_checked

def box17156_10_gram13 : Tree 12 := .split 0 0x0 1 6 (-140631616471862) box17156_10_gram14 box17156_10_gram25
private theorem box17156_10_gram13_checked : box17156_10_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram13_run box17156_10_gram13_left_eq box17156_10_gram13_right_eq box17156_10_gram14_checked box17156_10_gram25_checked

private def box17156_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram12_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_10_gram32_run0 : Option (Grid 12) := box17156_10_gram32_run0Rows.map Grid.ofRows
private theorem box17156_10_gram32_run0_eq : (box17156_10_gram12_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_10_gram32_run0 := by decide +kernel

private theorem box17156_10_gram32_run : box17156_10_gram12_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_10_gram32_run0 :=
  box17156_10_gram32_run0_eq

private def box17156_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram32_run0 0 0 1 6 (-140631616471862) false).map Grid.toRows)
private def box17156_10_gram32_left : Option (Grid 12) := box17156_10_gram32_leftRows.map Grid.ofRows
private theorem box17156_10_gram32_left_eq : splitChild? row17156Orientation.signs box17156_10_gram32_run0 0 0 1 6 (-140631616471862) false = box17156_10_gram32_left := by decide +kernel

private def box17156_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram32_run0 0 0 1 6 (-140631616471862) true).map Grid.toRows)
private def box17156_10_gram32_right : Option (Grid 12) := box17156_10_gram32_rightRows.map Grid.ofRows
private theorem box17156_10_gram32_right_eq : splitChild? row17156Orientation.signs box17156_10_gram32_run0 0 0 1 6 (-140631616471862) true = box17156_10_gram32_right := by decide +kernel

private def box17156_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram32_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_10_gram33_run0 : Option (Grid 12) := box17156_10_gram33_run0Rows.map Grid.ofRows
private theorem box17156_10_gram33_run0_eq : (box17156_10_gram32_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_10_gram33_run0 := by decide +kernel

private theorem box17156_10_gram33_run : box17156_10_gram32_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_10_gram33_run0 :=
  box17156_10_gram33_run0_eq

private def box17156_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram33_run0 0 0 1 2 (63939570469479) false).map Grid.toRows)
private def box17156_10_gram33_left : Option (Grid 12) := box17156_10_gram33_leftRows.map Grid.ofRows
private theorem box17156_10_gram33_left_eq : splitChild? row17156Orientation.signs box17156_10_gram33_run0 0 0 1 2 (63939570469479) false = box17156_10_gram33_left := by decide +kernel

private def box17156_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram33_run0 0 0 1 2 (63939570469479) true).map Grid.toRows)
private def box17156_10_gram33_right : Option (Grid 12) := box17156_10_gram33_rightRows.map Grid.ofRows
private theorem box17156_10_gram33_right_eq : splitChild? row17156Orientation.signs box17156_10_gram33_run0 0 0 1 2 (63939570469479) true = box17156_10_gram33_right := by decide +kernel

private def box17156_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram33_left.bind (run row17156Orientation.signs 32 0xa096a964a983948384a2a382a672a6428432a2819871a02182b5b2a4ba32a0328571a2718271a321b3a882a77164ba43a34287a1a271742194607164b2437162743251327321432140213210))).map Grid.toRows)
private def box17156_10_gram34_run0 : Option (Grid 12) := box17156_10_gram34_run0Rows.map Grid.ofRows
private theorem box17156_10_gram34_run0_eq : (box17156_10_gram33_left.bind (run row17156Orientation.signs 32 0xa096a964a983948384a2a382a672a6428432a2819871a02182b5b2a4ba32a0328571a2718271a321b3a882a77164ba43a34287a1a271742194607164b2437162743251327321432140213210)) = box17156_10_gram34_run0 := by decide +kernel

private def box17156_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram34_run0.bind (run row17156Orientation.signs 6 0xa096a964a983948384a2a382))).map Grid.toRows)
private def box17156_10_gram34_run32 : Option (Grid 12) := box17156_10_gram34_run32Rows.map Grid.ofRows
private theorem box17156_10_gram34_run32_eq : (box17156_10_gram34_run0.bind (run row17156Orientation.signs 6 0xa096a964a983948384a2a382)) = box17156_10_gram34_run32 := by decide +kernel

private theorem box17156_10_gram34_run : box17156_10_gram33_left.bind (run row17156Orientation.signs 38 0xa096a964a983948384a2a382a672a6428432a2819871a02182b5b2a4ba32a0328571a2718271a321b3a882a77164ba43a34287a1a271742194607164b2437162743251327321432140213210) = box17156_10_gram34_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0xa096a964a983948384a2a382a672a6428432a2819871a02182b5b2a4ba32a0328571a2718271a321b3a882a77164ba43a34287a1a271742194607164b2437162743251327321432140213210 box17156_10_gram34_run0_eq (box17156_10_gram34_run32_eq)

def box17156_10_gram34 : Tree 12 := .close 38 0xa096a964a983948384a2a382a672a6428432a2819871a02182b5b2a4ba32a0328571a2718271a321b3a882a77164ba43a34287a1a271742194607164b2437162743251327321432140213210
private theorem box17156_10_gram34_checked : box17156_10_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram34_run (by decide +kernel)

private def box17156_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram33_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram35_run0 : Option (Grid 12) := box17156_10_gram35_run0Rows.map Grid.ofRows
private theorem box17156_10_gram35_run0_eq : (box17156_10_gram33_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram35_run0 := by decide +kernel

private theorem box17156_10_gram35_run : box17156_10_gram33_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram35_run0 :=
  box17156_10_gram35_run0_eq

def box17156_10_gram35 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram35_checked : box17156_10_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram35_run (by decide +kernel)

def box17156_10_gram33 : Tree 12 := .split 1 0x7162 1 2 (63939570469479) box17156_10_gram34 box17156_10_gram35
private theorem box17156_10_gram33_checked : box17156_10_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram33_run box17156_10_gram33_left_eq box17156_10_gram33_right_eq box17156_10_gram34_checked box17156_10_gram35_checked

private def box17156_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram32_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_10_gram36_run0 : Option (Grid 12) := box17156_10_gram36_run0Rows.map Grid.ofRows
private theorem box17156_10_gram36_run0_eq : (box17156_10_gram32_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_10_gram36_run0 := by decide +kernel

private theorem box17156_10_gram36_run : box17156_10_gram32_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_10_gram36_run0 :=
  box17156_10_gram36_run0_eq

private def box17156_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram36_run0 0 0 1 2 (63939570469479) false).map Grid.toRows)
private def box17156_10_gram36_left : Option (Grid 12) := box17156_10_gram36_leftRows.map Grid.ofRows
private theorem box17156_10_gram36_left_eq : splitChild? row17156Orientation.signs box17156_10_gram36_run0 0 0 1 2 (63939570469479) false = box17156_10_gram36_left := by decide +kernel

private def box17156_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram36_run0 0 0 1 2 (63939570469479) true).map Grid.toRows)
private def box17156_10_gram36_right : Option (Grid 12) := box17156_10_gram36_rightRows.map Grid.ofRows
private theorem box17156_10_gram36_right_eq : splitChild? row17156Orientation.signs box17156_10_gram36_run0 0 0 1 2 (63939570469479) true = box17156_10_gram36_right := by decide +kernel

private def box17156_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram36_left.bind (run row17156Orientation.signs 9 0x9460b2437432513263414321402173203210))).map Grid.toRows)
private def box17156_10_gram37_run0 : Option (Grid 12) := box17156_10_gram37_run0Rows.map Grid.ofRows
private theorem box17156_10_gram37_run0_eq : (box17156_10_gram36_left.bind (run row17156Orientation.signs 9 0x9460b2437432513263414321402173203210)) = box17156_10_gram37_run0 := by decide +kernel

private theorem box17156_10_gram37_run : box17156_10_gram36_left.bind (run row17156Orientation.signs 9 0x9460b2437432513263414321402173203210) = box17156_10_gram37_run0 :=
  box17156_10_gram37_run0_eq

private def box17156_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram37_run0 0 0 1 6 (-129428272864710) false).map Grid.toRows)
private def box17156_10_gram37_left : Option (Grid 12) := box17156_10_gram37_leftRows.map Grid.ofRows
private theorem box17156_10_gram37_left_eq : splitChild? row17156Orientation.signs box17156_10_gram37_run0 0 0 1 6 (-129428272864710) false = box17156_10_gram37_left := by decide +kernel

private def box17156_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram37_run0 0 0 1 6 (-129428272864710) true).map Grid.toRows)
private def box17156_10_gram37_right : Option (Grid 12) := box17156_10_gram37_rightRows.map Grid.ofRows
private theorem box17156_10_gram37_right_eq : splitChild? row17156Orientation.signs box17156_10_gram37_run0 0 0 1 6 (-129428272864710) true = box17156_10_gram37_right := by decide +kernel

private def box17156_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram37_left.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a672703287a1a271ba617421732173647164742174a682b3a672a271b3a8b2a47164ba61a32174a6b1a6a672a642a032a271a9647164a672a3427432a271732171647162))).map Grid.toRows)
private def box17156_10_gram38_run0 : Option (Grid 12) := box17156_10_gram38_run0Rows.map Grid.ofRows
private theorem box17156_10_gram38_run0_eq : (box17156_10_gram37_left.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a672703287a1a271ba617421732173647164742174a682b3a672a271b3a8b2a47164ba61a32174a6b1a6a672a642a032a271a9647164a672a3427432a271732171647162)) = box17156_10_gram38_run0 := by decide +kernel

private def box17156_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram38_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a6727032))).map Grid.toRows)
private def box17156_10_gram38_run32 : Option (Grid 12) := box17156_10_gram38_run32Rows.map Grid.ofRows
private theorem box17156_10_gram38_run32_eq : (box17156_10_gram38_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a6727032)) = box17156_10_gram38_run32 := by decide +kernel

private def box17156_10_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram38_run32.bind (run row17156Orientation.signs 13 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b243))).map Grid.toRows)
private def box17156_10_gram38_run64 : Option (Grid 12) := box17156_10_gram38_run64Rows.map Grid.ofRows
private theorem box17156_10_gram38_run64_eq : (box17156_10_gram38_run32.bind (run row17156Orientation.signs 13 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b243)) = box17156_10_gram38_run64 := by decide +kernel

private theorem box17156_10_gram38_run : box17156_10_gram37_left.bind (run row17156Orientation.signs 77 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a672703287a1a271ba617421732173647164742174a682b3a672a271b3a8b2a47164ba61a32174a6b1a6a672a642a032a271a9647164a672a3427432a271732171647162) = box17156_10_gram38_run64 :=
  run_from_eq row17156Orientation.signs 32 45 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a672703287a1a271ba617421732173647164742174a682b3a672a271b3a8b2a47164ba61a32174a6b1a6a672a642a032a271a9647164a672a3427432a271732171647162 box17156_10_gram38_run0_eq (run_from_eq row17156Orientation.signs 32 13 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a6727032 box17156_10_gram38_run32_eq (box17156_10_gram38_run64_eq))

def box17156_10_gram38 : Tree 12 := .close 77 0xa96363a2a382a672a281a690a960a09782b5b2a4a983a283b24343a2a382a672ba3281329871a2718521a321a021a96082b5b2a4a1647164a672a642ba3287a182a18571a271a9617421a321a0217120b3a8a1647164a672703287a1a271ba617421732173647164742174a682b3a672a271b3a8b2a47164ba61a32174a6b1a6a672a642a032a271a9647164a672a3427432a271732171647162
private theorem box17156_10_gram38_checked : box17156_10_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram38_run (by decide +kernel)

private def box17156_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram37_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a3428571a271ba617120a672703287a1a2717362716273647164743242616341))).map Grid.toRows)
private def box17156_10_gram39_run0 : Option (Grid 12) := box17156_10_gram39_run0Rows.map Grid.ofRows
private theorem box17156_10_gram39_run0_eq : (box17156_10_gram37_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a3428571a271ba617120a672703287a1a2717362716273647164743242616341)) = box17156_10_gram39_run0 := by decide +kernel

private theorem box17156_10_gram39_run : box17156_10_gram37_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a3428571a271ba617120a672703287a1a2717362716273647164743242616341) = box17156_10_gram39_run0 :=
  box17156_10_gram39_run0_eq

def box17156_10_gram39 : Tree 12 := .close 19 0x32a882b5b2a4a3428571a271ba617120a672703287a1a2717362716273647164743242616341
private theorem box17156_10_gram39_checked : box17156_10_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram39_run (by decide +kernel)

def box17156_10_gram37 : Tree 12 := .split 9 0x9460b2437432513263414321402173203210 1 6 (-129428272864710) box17156_10_gram38 box17156_10_gram39
private theorem box17156_10_gram37_checked : box17156_10_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram37_run box17156_10_gram37_left_eq box17156_10_gram37_right_eq box17156_10_gram38_checked box17156_10_gram39_checked

private def box17156_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram36_right.bind (run row17156Orientation.signs 32 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273a672703287a1a271ba61742173217120b1a6a16471647064a672a64273a17421a3217432a2717321712071647064b24370527432513250324321402173203210))).map Grid.toRows)
private def box17156_10_gram40_run0 : Option (Grid 12) := box17156_10_gram40_run0Rows.map Grid.ofRows
private theorem box17156_10_gram40_run0_eq : (box17156_10_gram36_right.bind (run row17156Orientation.signs 32 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273a672703287a1a271ba61742173217120b1a6a16471647064a672a64273a17421a3217432a2717321712071647064b24370527432513250324321402173203210)) = box17156_10_gram40_run0 := by decide +kernel

private def box17156_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram40_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273))).map Grid.toRows)
private def box17156_10_gram40_run32 : Option (Grid 12) := box17156_10_gram40_run32Rows.map Grid.ofRows
private theorem box17156_10_gram40_run32_eq : (box17156_10_gram40_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273)) = box17156_10_gram40_run32 := by decide +kernel

private def box17156_10_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram40_run32.bind (run row17156Orientation.signs 11 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164))).map Grid.toRows)
private def box17156_10_gram40_run64 : Option (Grid 12) := box17156_10_gram40_run64Rows.map Grid.ofRows
private theorem box17156_10_gram40_run64_eq : (box17156_10_gram40_run32.bind (run row17156Orientation.signs 11 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164)) = box17156_10_gram40_run64 := by decide +kernel

private theorem box17156_10_gram40_run : box17156_10_gram36_right.bind (run row17156Orientation.signs 75 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273a672703287a1a271ba61742173217120b1a6a16471647064a672a64273a17421a3217432a2717321712071647064b24370527432513250324321402173203210) = box17156_10_gram40_run64 :=
  run_from_eq row17156Orientation.signs 32 43 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273a672703287a1a271ba61742173217120b1a6a16471647064a672a64273a17421a3217432a2717321712071647064b24370527432513250324321402173203210 box17156_10_gram40_run0_eq (run_from_eq row17156Orientation.signs 32 11 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273 box17156_10_gram40_run32_eq (box17156_10_gram40_run64_eq))

def box17156_10_gram40 : Tree 12 := .close 75 0xb6a363a2a382a6726372a281a27182b5b2a4ba847164a283b24384a243a2a382813282a1a271852184217421a3217321518782b5b2a4a1647164a672ba3287a182a18571a2717421a3217120b3a8b2a4a16471648273a672703287a1a271ba61742173217120b1a6a16471647064a672a64273a17421a3217432a2717321712071647064b24370527432513250324321402173203210
private theorem box17156_10_gram40_checked : box17156_10_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram40_run (by decide +kernel)

def box17156_10_gram36 : Tree 12 := .split 2 0xa276a641 1 2 (63939570469479) box17156_10_gram37 box17156_10_gram40
private theorem box17156_10_gram36_checked : box17156_10_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram36_run box17156_10_gram36_left_eq box17156_10_gram36_right_eq box17156_10_gram37_checked box17156_10_gram40_checked

def box17156_10_gram32 : Tree 12 := .split 1 0x5142 1 6 (-140631616471862) box17156_10_gram33 box17156_10_gram36
private theorem box17156_10_gram32_checked : box17156_10_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram32_run box17156_10_gram32_left_eq box17156_10_gram32_right_eq box17156_10_gram33_checked box17156_10_gram36_checked

def box17156_10_gram12 : Tree 12 := .split 0 0x0 1 2 (50761619934403) box17156_10_gram13 box17156_10_gram32
private theorem box17156_10_gram12_checked : box17156_10_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram12_run box17156_10_gram12_left_eq box17156_10_gram12_right_eq box17156_10_gram13_checked box17156_10_gram32_checked

def box17156_10_gram2 : Tree 12 := .split 0 0x0 1 6 (-163038303686166) box17156_10_gram3 box17156_10_gram12
private theorem box17156_10_gram2_checked : box17156_10_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram2_run box17156_10_gram2_left_eq box17156_10_gram2_right_eq box17156_10_gram3_checked box17156_10_gram12_checked

private def box17156_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram1_right.bind (run row17156Orientation.signs 12 0x736263213210213032102130321021303210514221303210))).map Grid.toRows)
private def box17156_10_gram41_run0 : Option (Grid 12) := box17156_10_gram41_run0Rows.map Grid.ofRows
private theorem box17156_10_gram41_run0_eq : (box17156_10_gram1_right.bind (run row17156Orientation.signs 12 0x736263213210213032102130321021303210514221303210)) = box17156_10_gram41_run0 := by decide +kernel

private theorem box17156_10_gram41_run : box17156_10_gram1_right.bind (run row17156Orientation.signs 12 0x736263213210213032102130321021303210514221303210) = box17156_10_gram41_run0 :=
  box17156_10_gram41_run0_eq

private def box17156_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram41_run0 0 0 1 6 (-149592211934730) false).map Grid.toRows)
private def box17156_10_gram41_left : Option (Grid 12) := box17156_10_gram41_leftRows.map Grid.ofRows
private theorem box17156_10_gram41_left_eq : splitChild? row17156Orientation.signs box17156_10_gram41_run0 0 0 1 6 (-149592211934730) false = box17156_10_gram41_left := by decide +kernel

private def box17156_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram41_run0 0 0 1 6 (-149592211934730) true).map Grid.toRows)
private def box17156_10_gram41_right : Option (Grid 12) := box17156_10_gram41_rightRows.map Grid.ofRows
private theorem box17156_10_gram41_right_eq : splitChild? row17156Orientation.signs box17156_10_gram41_run0 0 0 1 6 (-149592211934730) true = box17156_10_gram41_right := by decide +kernel

private def box17156_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram41_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram42_run0 : Option (Grid 12) := box17156_10_gram42_run0Rows.map Grid.ofRows
private theorem box17156_10_gram42_run0_eq : (box17156_10_gram41_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram42_run0 := by decide +kernel

private theorem box17156_10_gram42_run : box17156_10_gram41_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram42_run0 :=
  box17156_10_gram42_run0_eq

def box17156_10_gram42 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram42_checked : box17156_10_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram42_run (by decide +kernel)

private theorem box17156_10_gram43_run : box17156_10_gram41_right.bind (run row17156Orientation.signs 0 0x0) = box17156_10_gram41_right :=
  run_from_zero row17156Orientation.signs 0 box17156_10_gram41_right

private def box17156_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram41_right 0 0 1 6 (-133908570596144) false).map Grid.toRows)
private def box17156_10_gram43_left : Option (Grid 12) := box17156_10_gram43_leftRows.map Grid.ofRows
private theorem box17156_10_gram43_left_eq : splitChild? row17156Orientation.signs box17156_10_gram41_right 0 0 1 6 (-133908570596144) false = box17156_10_gram43_left := by decide +kernel

private def box17156_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram41_right 0 0 1 6 (-133908570596144) true).map Grid.toRows)
private def box17156_10_gram43_right : Option (Grid 12) := box17156_10_gram43_rightRows.map Grid.ofRows
private theorem box17156_10_gram43_right_eq : splitChild? row17156Orientation.signs box17156_10_gram41_right 0 0 1 6 (-133908570596144) true = box17156_10_gram43_right := by decide +kernel

private def box17156_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram43_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram44_run0 : Option (Grid 12) := box17156_10_gram44_run0Rows.map Grid.ofRows
private theorem box17156_10_gram44_run0_eq : (box17156_10_gram43_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram44_run0 := by decide +kernel

private theorem box17156_10_gram44_run : box17156_10_gram43_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram44_run0 :=
  box17156_10_gram44_run0_eq

def box17156_10_gram44 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram44_checked : box17156_10_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram44_run (by decide +kernel)

private def box17156_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram43_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_10_gram45_run0 : Option (Grid 12) := box17156_10_gram45_run0Rows.map Grid.ofRows
private theorem box17156_10_gram45_run0_eq : (box17156_10_gram43_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_10_gram45_run0 := by decide +kernel

private theorem box17156_10_gram45_run : box17156_10_gram43_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_10_gram45_run0 :=
  box17156_10_gram45_run0_eq

private def box17156_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram45_run0 0 0 1 2 (91935668928029) false).map Grid.toRows)
private def box17156_10_gram45_left : Option (Grid 12) := box17156_10_gram45_leftRows.map Grid.ofRows
private theorem box17156_10_gram45_left_eq : splitChild? row17156Orientation.signs box17156_10_gram45_run0 0 0 1 2 (91935668928029) false = box17156_10_gram45_left := by decide +kernel

private def box17156_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_10_gram45_run0 0 0 1 2 (91935668928029) true).map Grid.toRows)
private def box17156_10_gram45_right : Option (Grid 12) := box17156_10_gram45_rightRows.map Grid.ofRows
private theorem box17156_10_gram45_right_eq : splitChild? row17156Orientation.signs box17156_10_gram45_run0 0 0 1 2 (91935668928029) true = box17156_10_gram45_right := by decide +kernel

private def box17156_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram45_left.bind (run row17156Orientation.signs 32 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a672703287a18571a271ba6186217421732173207120b1a6a16471647064a672a642743287a182a1a271732071647064b243736271627432513282316321432140213210))).map Grid.toRows)
private def box17156_10_gram46_run0 : Option (Grid 12) := box17156_10_gram46_run0Rows.map Grid.ofRows
private theorem box17156_10_gram46_run0_eq : (box17156_10_gram45_left.bind (run row17156Orientation.signs 32 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a672703287a18571a271ba6186217421732173207120b1a6a16471647064a672a642743287a182a1a271732071647064b243736271627432513282316321432140213210)) = box17156_10_gram46_run0 := by decide +kernel

private def box17156_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram46_run0.bind (run row17156Orientation.signs 32 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a6727032))).map Grid.toRows)
private def box17156_10_gram46_run32 : Option (Grid 12) := box17156_10_gram46_run32Rows.map Grid.ofRows
private theorem box17156_10_gram46_run32_eq : (box17156_10_gram46_run0.bind (run row17156Orientation.signs 32 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a6727032)) = box17156_10_gram46_run32 := by decide +kernel

private def box17156_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram46_run32.bind (run row17156Orientation.signs 25 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a271))).map Grid.toRows)
private def box17156_10_gram46_run64 : Option (Grid 12) := box17156_10_gram46_run64Rows.map Grid.ofRows
private theorem box17156_10_gram46_run64_eq : (box17156_10_gram46_run32.bind (run row17156Orientation.signs 25 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a271)) = box17156_10_gram46_run64 := by decide +kernel

private theorem box17156_10_gram46_run : box17156_10_gram45_left.bind (run row17156Orientation.signs 89 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a672703287a18571a271ba6186217421732173207120b1a6a16471647064a672a642743287a182a1a271732071647064b243736271627432513282316321432140213210) = box17156_10_gram46_run64 :=
  run_from_eq row17156Orientation.signs 32 57 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a672703287a18571a271ba6186217421732173207120b1a6a16471647064a672a642743287a182a1a271732071647064b243736271627432513282316321432140213210 box17156_10_gram46_run0_eq (run_from_eq row17156Orientation.signs 32 25 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a6727032 box17156_10_gram46_run32_eq (box17156_10_gram46_run64_eq))

def box17156_10_gram46 : Tree 12 := .close 89 0x71a5718551a2513287a1a271a521a5b8519791875187a164716453a2a382a6728762813287a186a182a19871a5718571a2717461a5217421a321a5b89187518782b5b2a4ba84a16471648693916384a2a67263728432813287a182a198718571a2717421712082b5b2a4a1647164a672703287a18571a271ba6186217421732173207120b1a6a16471647064a672a642743287a182a1a271732071647064b243736271627432513282316321432140213210
private theorem box17156_10_gram46_checked : box17156_10_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box17156_10_gram46_run (by decide +kernel)

private def box17156_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_10_gram45_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_10_gram47_run0 : Option (Grid 12) := box17156_10_gram47_run0Rows.map Grid.ofRows
private theorem box17156_10_gram47_run0_eq : (box17156_10_gram45_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_10_gram47_run0 := by decide +kernel

private theorem box17156_10_gram47_run : box17156_10_gram45_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_10_gram47_run0 :=
  box17156_10_gram47_run0_eq

def box17156_10_gram47 : Tree 12 := .close 1 0x6021
private theorem box17156_10_gram47_checked : box17156_10_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box17156_10_gram47_run (by decide +kernel)

def box17156_10_gram45 : Tree 12 := .split 2 0xa276a641 1 2 (91935668928029) box17156_10_gram46 box17156_10_gram47
private theorem box17156_10_gram45_checked : box17156_10_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram45_run box17156_10_gram45_left_eq box17156_10_gram45_right_eq box17156_10_gram46_checked box17156_10_gram47_checked

def box17156_10_gram43 : Tree 12 := .split 0 0x0 1 6 (-133908570596144) box17156_10_gram44 box17156_10_gram45
private theorem box17156_10_gram43_checked : box17156_10_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram43_run box17156_10_gram43_left_eq box17156_10_gram43_right_eq box17156_10_gram44_checked box17156_10_gram45_checked

def box17156_10_gram41 : Tree 12 := .split 12 0x736263213210213032102130321021303210514221303210 1 6 (-149592211934730) box17156_10_gram42 box17156_10_gram43
private theorem box17156_10_gram41_checked : box17156_10_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_10_gram41_run box17156_10_gram41_left_eq box17156_10_gram41_right_eq box17156_10_gram42_checked box17156_10_gram43_checked

def box17156_10_gram1 : Tree 12 := .split 2 0xa276a642 1 2 (77117521004556) box17156_10_gram2 box17156_10_gram41
theorem box17156_10_gram1_checked : box17156_10_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_10_gram1_run box17156_10_gram1_left_eq box17156_10_gram1_right_eq box17156_10_gram2_checked box17156_10_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
