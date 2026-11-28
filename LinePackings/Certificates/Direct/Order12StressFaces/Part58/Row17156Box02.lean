module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17156_2_start : Option (Grid 12) := box17156_2_startRows.map Grid.ofRows
private theorem box17156_2_start_eq : (some (angleStart row17156Pattern row17156Cuts (204526754952379, 204896190859312))) = box17156_2_start := by decide +kernel

private def box17156_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_start.bind (run row17156Orientation.signs 2 0x51422140))).map Grid.toRows)
private def box17156_2_gram0_run0 : Option (Grid 12) := box17156_2_gram0_run0Rows.map Grid.ofRows
private theorem box17156_2_gram0_run0_eq : (box17156_2_start.bind (run row17156Orientation.signs 2 0x51422140)) = box17156_2_gram0_run0 := by decide +kernel

private theorem box17156_2_gram0_run : box17156_2_start.bind (run row17156Orientation.signs 2 0x51422140) = box17156_2_gram0_run0 :=
  box17156_2_gram0_run0_eq

private def box17156_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram0_run0 0 0 1 6 (-112690954108126) false).map Grid.toRows)
private def box17156_2_gram0_left : Option (Grid 12) := box17156_2_gram0_leftRows.map Grid.ofRows
private theorem box17156_2_gram0_left_eq : splitChild? row17156Orientation.signs box17156_2_gram0_run0 0 0 1 6 (-112690954108126) false = box17156_2_gram0_left := by decide +kernel

private def box17156_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram0_run0 0 0 1 6 (-112690954108126) true).map Grid.toRows)
private def box17156_2_gram0_right : Option (Grid 12) := box17156_2_gram0_rightRows.map Grid.ofRows
private theorem box17156_2_gram0_right_eq : splitChild? row17156Orientation.signs box17156_2_gram0_run0 0 0 1 6 (-112690954108126) true = box17156_2_gram0_right := by decide +kernel

private def box17156_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160))).map Grid.toRows)
private def box17156_2_gram1_run0 : Option (Grid 12) := box17156_2_gram1_run0Rows.map Grid.ofRows
private theorem box17156_2_gram1_run0_eq : (box17156_2_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160)) = box17156_2_gram1_run0 := by decide +kernel

private theorem box17156_2_gram1_run : box17156_2_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160) = box17156_2_gram1_run0 :=
  box17156_2_gram1_run0_eq

private def box17156_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram1_run0 0 0 1 2 (76694471056635) false).map Grid.toRows)
private def box17156_2_gram1_left : Option (Grid 12) := box17156_2_gram1_leftRows.map Grid.ofRows
private theorem box17156_2_gram1_left_eq : splitChild? row17156Orientation.signs box17156_2_gram1_run0 0 0 1 2 (76694471056635) false = box17156_2_gram1_left := by decide +kernel

private def box17156_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram1_run0 0 0 1 2 (76694471056635) true).map Grid.toRows)
private def box17156_2_gram1_right : Option (Grid 12) := box17156_2_gram1_rightRows.map Grid.ofRows
private theorem box17156_2_gram1_right_eq : splitChild? row17156Orientation.signs box17156_2_gram1_run0 0 0 1 2 (76694471056635) true = box17156_2_gram1_right := by decide +kernel

private theorem box17156_2_gram2_run : box17156_2_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram1_left

private def box17156_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram1_left 0 0 1 6 (-158793572483719) false).map Grid.toRows)
private def box17156_2_gram2_left : Option (Grid 12) := box17156_2_gram2_leftRows.map Grid.ofRows
private theorem box17156_2_gram2_left_eq : splitChild? row17156Orientation.signs box17156_2_gram1_left 0 0 1 6 (-158793572483719) false = box17156_2_gram2_left := by decide +kernel

private def box17156_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram1_left 0 0 1 6 (-158793572483719) true).map Grid.toRows)
private def box17156_2_gram2_right : Option (Grid 12) := box17156_2_gram2_rightRows.map Grid.ofRows
private theorem box17156_2_gram2_right_eq : splitChild? row17156Orientation.signs box17156_2_gram1_left 0 0 1 6 (-158793572483719) true = box17156_2_gram2_right := by decide +kernel

private theorem box17156_2_gram3_run : box17156_2_gram2_left.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram2_left :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram2_left

private def box17156_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram2_left 0 0 1 2 (46224000490260) false).map Grid.toRows)
private def box17156_2_gram3_left : Option (Grid 12) := box17156_2_gram3_leftRows.map Grid.ofRows
private theorem box17156_2_gram3_left_eq : splitChild? row17156Orientation.signs box17156_2_gram2_left 0 0 1 2 (46224000490260) false = box17156_2_gram3_left := by decide +kernel

private def box17156_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram2_left 0 0 1 2 (46224000490260) true).map Grid.toRows)
private def box17156_2_gram3_right : Option (Grid 12) := box17156_2_gram3_rightRows.map Grid.ofRows
private theorem box17156_2_gram3_right_eq : splitChild? row17156Orientation.signs box17156_2_gram2_left 0 0 1 2 (46224000490260) true = box17156_2_gram3_right := by decide +kernel

private theorem box17156_2_gram4_run : box17156_2_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram3_left

private def box17156_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram3_left 0 0 1 6 (-181844881671516) false).map Grid.toRows)
private def box17156_2_gram4_left : Option (Grid 12) := box17156_2_gram4_leftRows.map Grid.ofRows
private theorem box17156_2_gram4_left_eq : splitChild? row17156Orientation.signs box17156_2_gram3_left 0 0 1 6 (-181844881671516) false = box17156_2_gram4_left := by decide +kernel

private def box17156_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram3_left 0 0 1 6 (-181844881671516) true).map Grid.toRows)
private def box17156_2_gram4_right : Option (Grid 12) := box17156_2_gram4_rightRows.map Grid.ofRows
private theorem box17156_2_gram4_right_eq : splitChild? row17156Orientation.signs box17156_2_gram3_left 0 0 1 6 (-181844881671516) true = box17156_2_gram4_right := by decide +kernel

private def box17156_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_2_gram5_run0 : Option (Grid 12) := box17156_2_gram5_run0Rows.map Grid.ofRows
private theorem box17156_2_gram5_run0_eq : (box17156_2_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_2_gram5_run0 := by decide +kernel

private theorem box17156_2_gram5_run : box17156_2_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_2_gram5_run0 :=
  box17156_2_gram5_run0_eq

def box17156_2_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_2_gram5_checked : box17156_2_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_2_gram5_run (by decide +kernel)

private theorem box17156_2_gram6_run : box17156_2_gram4_right.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram4_right :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram4_right

private def box17156_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram4_right 0 0 1 2 (30988765207073) false).map Grid.toRows)
private def box17156_2_gram6_left : Option (Grid 12) := box17156_2_gram6_leftRows.map Grid.ofRows
private theorem box17156_2_gram6_left_eq : splitChild? row17156Orientation.signs box17156_2_gram4_right 0 0 1 2 (30988765207073) false = box17156_2_gram6_left := by decide +kernel

private def box17156_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram4_right 0 0 1 2 (30988765207073) true).map Grid.toRows)
private def box17156_2_gram6_right : Option (Grid 12) := box17156_2_gram6_rightRows.map Grid.ofRows
private theorem box17156_2_gram6_right_eq : splitChild? row17156Orientation.signs box17156_2_gram4_right 0 0 1 2 (30988765207073) true = box17156_2_gram6_right := by decide +kernel

private def box17156_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram6_left.bind (run row17156Orientation.signs 32 0x74a6a672a142a271716474a6a672a642a142a271716474a6a672a271716474a6a672a642a271a142a271a142a271716474969460716240314321602182103210))).map Grid.toRows)
private def box17156_2_gram7_run0 : Option (Grid 12) := box17156_2_gram7_run0Rows.map Grid.ofRows
private theorem box17156_2_gram7_run0_eq : (box17156_2_gram6_left.bind (run row17156Orientation.signs 32 0x74a6a672a142a271716474a6a672a642a142a271716474a6a672a271716474a6a672a642a271a142a271a142a271716474969460716240314321602182103210)) = box17156_2_gram7_run0 := by decide +kernel

private theorem box17156_2_gram7_run : box17156_2_gram6_left.bind (run row17156Orientation.signs 32 0x74a6a672a142a271716474a6a672a642a142a271716474a6a672a271716474a6a672a642a271a142a271a142a271716474969460716240314321602182103210) = box17156_2_gram7_run0 :=
  box17156_2_gram7_run0_eq

private def box17156_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram7_run0 0 0 1 6 (-170319227077618) false).map Grid.toRows)
private def box17156_2_gram7_left : Option (Grid 12) := box17156_2_gram7_leftRows.map Grid.ofRows
private theorem box17156_2_gram7_left_eq : splitChild? row17156Orientation.signs box17156_2_gram7_run0 0 0 1 6 (-170319227077618) false = box17156_2_gram7_left := by decide +kernel

private def box17156_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram7_run0 0 0 1 6 (-170319227077618) true).map Grid.toRows)
private def box17156_2_gram7_right : Option (Grid 12) := box17156_2_gram7_rightRows.map Grid.ofRows
private theorem box17156_2_gram7_right_eq : splitChild? row17156Orientation.signs box17156_2_gram7_run0 0 0 1 6 (-170319227077618) true = box17156_2_gram7_right := by decide +kernel

private def box17156_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram7_left.bind (run row17156Orientation.signs 19 0xa281a2718251852182a7519791875187716487a1a27174217490716471627062a142a2716021))).map Grid.toRows)
private def box17156_2_gram8_run0 : Option (Grid 12) := box17156_2_gram8_run0Rows.map Grid.ofRows
private theorem box17156_2_gram8_run0_eq : (box17156_2_gram7_left.bind (run row17156Orientation.signs 19 0xa281a2718251852182a7519791875187716487a1a27174217490716471627062a142a2716021)) = box17156_2_gram8_run0 := by decide +kernel

private theorem box17156_2_gram8_run : box17156_2_gram7_left.bind (run row17156Orientation.signs 19 0xa281a2718251852182a7519791875187716487a1a27174217490716471627062a142a2716021) = box17156_2_gram8_run0 :=
  box17156_2_gram8_run0_eq

def box17156_2_gram8 : Tree 12 := .close 19 0xa281a2718251852182a7519791875187716487a1a27174217490716471627062a142a2716021
private theorem box17156_2_gram8_checked : box17156_2_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_2_gram8_run (by decide +kernel)

private def box17156_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram7_right.bind (run row17156Orientation.signs 17 0x918381a291529871a2719251923182a75197918751877164a14287a1a27174217164))).map Grid.toRows)
private def box17156_2_gram9_run0 : Option (Grid 12) := box17156_2_gram9_run0Rows.map Grid.ofRows
private theorem box17156_2_gram9_run0_eq : (box17156_2_gram7_right.bind (run row17156Orientation.signs 17 0x918381a291529871a2719251923182a75197918751877164a14287a1a27174217164)) = box17156_2_gram9_run0 := by decide +kernel

private theorem box17156_2_gram9_run : box17156_2_gram7_right.bind (run row17156Orientation.signs 17 0x918381a291529871a2719251923182a75197918751877164a14287a1a27174217164) = box17156_2_gram9_run0 :=
  box17156_2_gram9_run0_eq

def box17156_2_gram9 : Tree 12 := .close 17 0x918381a291529871a2719251923182a75197918751877164a14287a1a27174217164
private theorem box17156_2_gram9_checked : box17156_2_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram9_run (by decide +kernel)

def box17156_2_gram7 : Tree 12 := .split 32 0x74a6a672a142a271716474a6a672a642a142a271716474a6a672a271716474a6a672a642a271a142a271a142a271716474969460716240314321602182103210 1 6 (-170319227077618) box17156_2_gram8 box17156_2_gram9
private theorem box17156_2_gram7_checked : box17156_2_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram7_run box17156_2_gram7_left_eq box17156_2_gram7_right_eq box17156_2_gram8_checked box17156_2_gram9_checked

private def box17156_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram6_right.bind (run row17156Orientation.signs 29 0xb283b253b35282a1a271b2515321b3a8519791875187b2a471648273ba43a342a14287a1a2717421736471647432732171627352634243213210))).map Grid.toRows)
private def box17156_2_gram10_run0 : Option (Grid 12) := box17156_2_gram10_run0Rows.map Grid.ofRows
private theorem box17156_2_gram10_run0_eq : (box17156_2_gram6_right.bind (run row17156Orientation.signs 29 0xb283b253b35282a1a271b2515321b3a8519791875187b2a471648273ba43a342a14287a1a2717421736471647432732171627352634243213210)) = box17156_2_gram10_run0 := by decide +kernel

private theorem box17156_2_gram10_run : box17156_2_gram6_right.bind (run row17156Orientation.signs 29 0xb283b253b35282a1a271b2515321b3a8519791875187b2a471648273ba43a342a14287a1a2717421736471647432732171627352634243213210) = box17156_2_gram10_run0 :=
  box17156_2_gram10_run0_eq

def box17156_2_gram10 : Tree 12 := .close 29 0xb283b253b35282a1a271b2515321b3a8519791875187b2a471648273ba43a342a14287a1a2717421736471647432732171627352634243213210
private theorem box17156_2_gram10_checked : box17156_2_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram10_run (by decide +kernel)

def box17156_2_gram6 : Tree 12 := .split 0 0x0 1 2 (30988765207073) box17156_2_gram7 box17156_2_gram10
private theorem box17156_2_gram6_checked : box17156_2_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_2_gram6_run box17156_2_gram6_left_eq box17156_2_gram6_right_eq box17156_2_gram7_checked box17156_2_gram10_checked

def box17156_2_gram4 : Tree 12 := .split 0 0x0 1 6 (-181844881671516) box17156_2_gram5 box17156_2_gram6
private theorem box17156_2_gram4_checked : box17156_2_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram4_run box17156_2_gram4_left_eq box17156_2_gram4_right_eq box17156_2_gram5_checked box17156_2_gram6_checked

private def box17156_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_2_gram11_run0 : Option (Grid 12) := box17156_2_gram11_run0Rows.map Grid.ofRows
private theorem box17156_2_gram11_run0_eq : (box17156_2_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_2_gram11_run0 := by decide +kernel

private theorem box17156_2_gram11_run : box17156_2_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_2_gram11_run0 :=
  box17156_2_gram11_run0_eq

def box17156_2_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_2_gram11_checked : box17156_2_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram11_run (by decide +kernel)

def box17156_2_gram3 : Tree 12 := .split 0 0x0 1 2 (46224000490260) box17156_2_gram4 box17156_2_gram11
private theorem box17156_2_gram3_checked : box17156_2_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram3_run box17156_2_gram3_left_eq box17156_2_gram3_right_eq box17156_2_gram4_checked box17156_2_gram11_checked

private theorem box17156_2_gram12_run : box17156_2_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram2_right

private def box17156_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram2_right 0 0 1 2 (46224000490260) false).map Grid.toRows)
private def box17156_2_gram12_left : Option (Grid 12) := box17156_2_gram12_leftRows.map Grid.ofRows
private theorem box17156_2_gram12_left_eq : splitChild? row17156Orientation.signs box17156_2_gram2_right 0 0 1 2 (46224000490260) false = box17156_2_gram12_left := by decide +kernel

private def box17156_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram2_right 0 0 1 2 (46224000490260) true).map Grid.toRows)
private def box17156_2_gram12_right : Option (Grid 12) := box17156_2_gram12_rightRows.map Grid.ofRows
private theorem box17156_2_gram12_right_eq : splitChild? row17156Orientation.signs box17156_2_gram2_right 0 0 1 2 (46224000490260) true = box17156_2_gram12_right := by decide +kernel

private def box17156_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram12_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210))).map Grid.toRows)
private def box17156_2_gram13_run0 : Option (Grid 12) := box17156_2_gram13_run0Rows.map Grid.ofRows
private theorem box17156_2_gram13_run0_eq : (box17156_2_gram12_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210)) = box17156_2_gram13_run0 := by decide +kernel

private theorem box17156_2_gram13_run : box17156_2_gram12_left.bind (run row17156Orientation.signs 7 0x7164749694604031432171203210) = box17156_2_gram13_run0 :=
  box17156_2_gram13_run0_eq

private def box17156_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram13_run0 0 0 1 6 (-135742263295923) false).map Grid.toRows)
private def box17156_2_gram13_left : Option (Grid 12) := box17156_2_gram13_leftRows.map Grid.ofRows
private theorem box17156_2_gram13_left_eq : splitChild? row17156Orientation.signs box17156_2_gram13_run0 0 0 1 6 (-135742263295923) false = box17156_2_gram13_left := by decide +kernel

private def box17156_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram13_run0 0 0 1 6 (-135742263295923) true).map Grid.toRows)
private def box17156_2_gram13_right : Option (Grid 12) := box17156_2_gram13_rightRows.map Grid.ofRows
private theorem box17156_2_gram13_right_eq : splitChild? row17156Orientation.signs box17156_2_gram13_run0 0 0 1 6 (-135742263295923) true = box17156_2_gram13_right := by decide +kernel

private theorem box17156_2_gram14_run : box17156_2_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram13_left

private def box17156_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram13_left 0 0 1 2 (30988765207073) false).map Grid.toRows)
private def box17156_2_gram14_left : Option (Grid 12) := box17156_2_gram14_leftRows.map Grid.ofRows
private theorem box17156_2_gram14_left_eq : splitChild? row17156Orientation.signs box17156_2_gram13_left 0 0 1 2 (30988765207073) false = box17156_2_gram14_left := by decide +kernel

private def box17156_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram13_left 0 0 1 2 (30988765207073) true).map Grid.toRows)
private def box17156_2_gram14_right : Option (Grid 12) := box17156_2_gram14_rightRows.map Grid.ofRows
private theorem box17156_2_gram14_right_eq : splitChild? row17156Orientation.signs box17156_2_gram13_left 0 0 1 2 (30988765207073) true = box17156_2_gram14_right := by decide +kernel

private def box17156_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram14_left.bind (run row17156Orientation.signs 10 0xa672a281a62182a7a14287a1a671a27171628210))).map Grid.toRows)
private def box17156_2_gram15_run0 : Option (Grid 12) := box17156_2_gram15_run0Rows.map Grid.ofRows
private theorem box17156_2_gram15_run0_eq : (box17156_2_gram14_left.bind (run row17156Orientation.signs 10 0xa672a281a62182a7a14287a1a671a27171628210)) = box17156_2_gram15_run0 := by decide +kernel

private theorem box17156_2_gram15_run : box17156_2_gram14_left.bind (run row17156Orientation.signs 10 0xa672a281a62182a7a14287a1a671a27171628210) = box17156_2_gram15_run0 :=
  box17156_2_gram15_run0_eq

def box17156_2_gram15 : Tree 12 := .close 10 0xa672a281a62182a7a14287a1a671a27171628210
private theorem box17156_2_gram15_checked : box17156_2_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box17156_2_gram15_run (by decide +kernel)

private def box17156_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram14_right.bind (run row17156Orientation.signs 32 0x82b5b28382a18571a2717120b3a85197a142703287a1a271716482b3ba43b2437362a342a142a2717421b3a873a87164ba439143a342a2717490946071626341432140213210))).map Grid.toRows)
private def box17156_2_gram16_run0 : Option (Grid 12) := box17156_2_gram16_run0Rows.map Grid.ofRows
private theorem box17156_2_gram16_run0_eq : (box17156_2_gram14_right.bind (run row17156Orientation.signs 32 0x82b5b28382a18571a2717120b3a85197a142703287a1a271716482b3ba43b2437362a342a142a2717421b3a873a87164ba439143a342a2717490946071626341432140213210)) = box17156_2_gram16_run0 := by decide +kernel

private def box17156_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram16_run0.bind (run row17156Orientation.signs 3 0x82b5b28382a1))).map Grid.toRows)
private def box17156_2_gram16_run32 : Option (Grid 12) := box17156_2_gram16_run32Rows.map Grid.ofRows
private theorem box17156_2_gram16_run32_eq : (box17156_2_gram16_run0.bind (run row17156Orientation.signs 3 0x82b5b28382a1)) = box17156_2_gram16_run32 := by decide +kernel

private theorem box17156_2_gram16_run : box17156_2_gram14_right.bind (run row17156Orientation.signs 35 0x82b5b28382a18571a2717120b3a85197a142703287a1a271716482b3ba43b2437362a342a142a2717421b3a873a87164ba439143a342a2717490946071626341432140213210) = box17156_2_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x82b5b28382a18571a2717120b3a85197a142703287a1a271716482b3ba43b2437362a342a142a2717421b3a873a87164ba439143a342a2717490946071626341432140213210 box17156_2_gram16_run0_eq (box17156_2_gram16_run32_eq)

def box17156_2_gram16 : Tree 12 := .close 35 0x82b5b28382a18571a2717120b3a85197a142703287a1a271716482b3ba43b2437362a342a142a2717421b3a873a87164ba439143a342a2717490946071626341432140213210
private theorem box17156_2_gram16_checked : box17156_2_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram16_run (by decide +kernel)

def box17156_2_gram14 : Tree 12 := .split 0 0x0 1 2 (30988765207073) box17156_2_gram15 box17156_2_gram16
private theorem box17156_2_gram14_checked : box17156_2_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram14_run box17156_2_gram14_left_eq box17156_2_gram14_right_eq box17156_2_gram15_checked box17156_2_gram16_checked

private def box17156_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram13_right.bind (run row17156Orientation.signs 7 0x62a7a621a276a672a671a2717162))).map Grid.toRows)
private def box17156_2_gram17_run0 : Option (Grid 12) := box17156_2_gram17_run0Rows.map Grid.ofRows
private theorem box17156_2_gram17_run0_eq : (box17156_2_gram13_right.bind (run row17156Orientation.signs 7 0x62a7a621a276a672a671a2717162)) = box17156_2_gram17_run0 := by decide +kernel

private theorem box17156_2_gram17_run : box17156_2_gram13_right.bind (run row17156Orientation.signs 7 0x62a7a621a276a672a671a2717162) = box17156_2_gram17_run0 :=
  box17156_2_gram17_run0_eq

def box17156_2_gram17 : Tree 12 := .close 7 0x62a7a621a276a672a671a2717162
private theorem box17156_2_gram17_checked : box17156_2_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram17_run (by decide +kernel)

def box17156_2_gram13 : Tree 12 := .split 7 0x7164749694604031432171203210 1 6 (-135742263295923) box17156_2_gram14 box17156_2_gram17
private theorem box17156_2_gram13_checked : box17156_2_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram13_run box17156_2_gram13_left_eq box17156_2_gram13_right_eq box17156_2_gram14_checked box17156_2_gram17_checked

private def box17156_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram12_right.bind (run row17156Orientation.signs 15 0xa964a672a572a34287a1a27171207094716474909460b243432140213210))).map Grid.toRows)
private def box17156_2_gram18_run0 : Option (Grid 12) := box17156_2_gram18_run0Rows.map Grid.ofRows
private theorem box17156_2_gram18_run0_eq : (box17156_2_gram12_right.bind (run row17156Orientation.signs 15 0xa964a672a572a34287a1a27171207094716474909460b243432140213210)) = box17156_2_gram18_run0 := by decide +kernel

private theorem box17156_2_gram18_run : box17156_2_gram12_right.bind (run row17156Orientation.signs 15 0xa964a672a572a34287a1a27171207094716474909460b243432140213210) = box17156_2_gram18_run0 :=
  box17156_2_gram18_run0_eq

private def box17156_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram18_run0 0 0 1 6 (-135742263295923) false).map Grid.toRows)
private def box17156_2_gram18_left : Option (Grid 12) := box17156_2_gram18_leftRows.map Grid.ofRows
private theorem box17156_2_gram18_left_eq : splitChild? row17156Orientation.signs box17156_2_gram18_run0 0 0 1 6 (-135742263295923) false = box17156_2_gram18_left := by decide +kernel

private def box17156_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram18_run0 0 0 1 6 (-135742263295923) true).map Grid.toRows)
private def box17156_2_gram18_right : Option (Grid 12) := box17156_2_gram18_rightRows.map Grid.ofRows
private theorem box17156_2_gram18_right_eq : splitChild? row17156Orientation.signs box17156_2_gram18_run0 0 0 1 6 (-135742263295923) true = box17156_2_gram18_right := by decide +kernel

private def box17156_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram18_left.bind (run row17156Orientation.signs 7 0x82a7a042a032a271519791877164))).map Grid.toRows)
private def box17156_2_gram19_run0 : Option (Grid 12) := box17156_2_gram19_run0Rows.map Grid.ofRows
private theorem box17156_2_gram19_run0_eq : (box17156_2_gram18_left.bind (run row17156Orientation.signs 7 0x82a7a042a032a271519791877164)) = box17156_2_gram19_run0 := by decide +kernel

private theorem box17156_2_gram19_run : box17156_2_gram18_left.bind (run row17156Orientation.signs 7 0x82a7a042a032a271519791877164) = box17156_2_gram19_run0 :=
  box17156_2_gram19_run0_eq

private def box17156_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram19_run0 0 0 1 2 (61459235773447) false).map Grid.toRows)
private def box17156_2_gram19_left : Option (Grid 12) := box17156_2_gram19_leftRows.map Grid.ofRows
private theorem box17156_2_gram19_left_eq : splitChild? row17156Orientation.signs box17156_2_gram19_run0 0 0 1 2 (61459235773447) false = box17156_2_gram19_left := by decide +kernel

private def box17156_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram19_run0 0 0 1 2 (61459235773447) true).map Grid.toRows)
private def box17156_2_gram19_right : Option (Grid 12) := box17156_2_gram19_rightRows.map Grid.ofRows
private theorem box17156_2_gram19_right_eq : splitChild? row17156Orientation.signs box17156_2_gram19_run0 0 0 1 2 (61459235773447) true = box17156_2_gram19_right := by decide +kernel

private def box17156_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram19_left.bind (run row17156Orientation.signs 32 0x917591647164948384a243a251a2a3825182a14282a1a2819871a271a52184217421712070a9a5b851979187518782b5b2a471647064a983ba43b243a34287a182a198718571a2717421a3214321a021402171203210))).map Grid.toRows)
private def box17156_2_gram20_run0 : Option (Grid 12) := box17156_2_gram20_run0Rows.map Grid.ofRows
private theorem box17156_2_gram20_run0_eq : (box17156_2_gram19_left.bind (run row17156Orientation.signs 32 0x917591647164948384a243a251a2a3825182a14282a1a2819871a271a52184217421712070a9a5b851979187518782b5b2a471647064a983ba43b243a34287a182a198718571a2717421a3214321a021402171203210)) = box17156_2_gram20_run0 := by decide +kernel

private def box17156_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram20_run0.bind (run row17156Orientation.signs 11 0x917591647164948384a243a251a2a3825182a14282a1))).map Grid.toRows)
private def box17156_2_gram20_run32 : Option (Grid 12) := box17156_2_gram20_run32Rows.map Grid.ofRows
private theorem box17156_2_gram20_run32_eq : (box17156_2_gram20_run0.bind (run row17156Orientation.signs 11 0x917591647164948384a243a251a2a3825182a14282a1)) = box17156_2_gram20_run32 := by decide +kernel

private theorem box17156_2_gram20_run : box17156_2_gram19_left.bind (run row17156Orientation.signs 43 0x917591647164948384a243a251a2a3825182a14282a1a2819871a271a52184217421712070a9a5b851979187518782b5b2a471647064a983ba43b243a34287a182a198718571a2717421a3214321a021402171203210) = box17156_2_gram20_run32 :=
  run_from_eq row17156Orientation.signs 32 11 0x917591647164948384a243a251a2a3825182a14282a1a2819871a271a52184217421712070a9a5b851979187518782b5b2a471647064a983ba43b243a34287a182a198718571a2717421a3214321a021402171203210 box17156_2_gram20_run0_eq (box17156_2_gram20_run32_eq)

def box17156_2_gram20 : Tree 12 := .close 43 0x917591647164948384a243a251a2a3825182a14282a1a2819871a271a52184217421712070a9a5b851979187518782b5b2a471647064a983ba43b243a34287a182a198718571a2717421a3214321a021402171203210
private theorem box17156_2_gram20_checked : box17156_2_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_2_gram20_run (by decide +kernel)

private def box17156_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram19_right.bind (run row17156Orientation.signs 32 0x628782b58795b2959875b2a4869392438672ba3287a182a198718571a2719460b3a85197918782b5b2a47164ba43b2437162a342634274328571a271632143214021732071203210))).map Grid.toRows)
private def box17156_2_gram21_run0 : Option (Grid 12) := box17156_2_gram21_run0Rows.map Grid.ofRows
private theorem box17156_2_gram21_run0_eq : (box17156_2_gram19_right.bind (run row17156Orientation.signs 32 0x628782b58795b2959875b2a4869392438672ba3287a182a198718571a2719460b3a85197918782b5b2a47164ba43b2437162a342634274328571a271632143214021732071203210)) = box17156_2_gram21_run0 := by decide +kernel

private def box17156_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram21_run0.bind (run row17156Orientation.signs 4 0x628782b58795b295))).map Grid.toRows)
private def box17156_2_gram21_run32 : Option (Grid 12) := box17156_2_gram21_run32Rows.map Grid.ofRows
private theorem box17156_2_gram21_run32_eq : (box17156_2_gram21_run0.bind (run row17156Orientation.signs 4 0x628782b58795b295)) = box17156_2_gram21_run32 := by decide +kernel

private theorem box17156_2_gram21_run : box17156_2_gram19_right.bind (run row17156Orientation.signs 36 0x628782b58795b2959875b2a4869392438672ba3287a182a198718571a2719460b3a85197918782b5b2a47164ba43b2437162a342634274328571a271632143214021732071203210) = box17156_2_gram21_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x628782b58795b2959875b2a4869392438672ba3287a182a198718571a2719460b3a85197918782b5b2a47164ba43b2437162a342634274328571a271632143214021732071203210 box17156_2_gram21_run0_eq (box17156_2_gram21_run32_eq)

def box17156_2_gram21 : Tree 12 := .close 36 0x628782b58795b2959875b2a4869392438672ba3287a182a198718571a2719460b3a85197918782b5b2a47164ba43b2437162a342634274328571a271632143214021732071203210
private theorem box17156_2_gram21_checked : box17156_2_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram21_run (by decide +kernel)

def box17156_2_gram19 : Tree 12 := .split 7 0x82a7a042a032a271519791877164 1 2 (61459235773447) box17156_2_gram20 box17156_2_gram21
private theorem box17156_2_gram19_checked : box17156_2_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram19_run box17156_2_gram19_left_eq box17156_2_gram19_right_eq box17156_2_gram20_checked box17156_2_gram21_checked

private def box17156_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram18_right.bind (run row17156Orientation.signs 32 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281a97198718571a2718271ba6187217421a0217120a5b882a75197b1a682b5b2a4a16471647064a672a042a0328571a271ba61a961a521742151979187b1647164))).map Grid.toRows)
private def box17156_2_gram22_run0 : Option (Grid 12) := box17156_2_gram22_run0Rows.map Grid.ofRows
private theorem box17156_2_gram22_run0_eq : (box17156_2_gram18_right.bind (run row17156Orientation.signs 32 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281a97198718571a2718271ba6187217421a0217120a5b882a75197b1a682b5b2a4a16471647064a672a042a0328571a271ba61a961a521742151979187b1647164)) = box17156_2_gram22_run0 := by decide +kernel

private def box17156_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram22_run0.bind (run row17156Orientation.signs 25 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281))).map Grid.toRows)
private def box17156_2_gram22_run32 : Option (Grid 12) := box17156_2_gram22_run32Rows.map Grid.ofRows
private theorem box17156_2_gram22_run32_eq : (box17156_2_gram22_run0.bind (run row17156Orientation.signs 25 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281)) = box17156_2_gram22_run32 := by decide +kernel

private theorem box17156_2_gram22_run : box17156_2_gram18_right.bind (run row17156Orientation.signs 57 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281a97198718571a2718271ba6187217421a0217120a5b882a75197b1a682b5b2a4a16471647064a672a042a0328571a271ba61a961a521742151979187b1647164) = box17156_2_gram22_run32 :=
  run_from_eq row17156Orientation.signs 32 25 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281a97198718571a2718271ba6187217421a0217120a5b882a75197b1a682b5b2a4a16471647064a672a042a0328571a271ba61a961a521742151979187b1647164 box17156_2_gram22_run0_eq (box17156_2_gram22_run32_eq)

def box17156_2_gram22 : Tree 12 := .close 57 0x53a2a382a352a532a271a251a5215321712070a9a5b851a751979187518782b5b2a4a1647164a064a983a382a672a342a281a97198718571a2718271ba6187217421a0217120a5b882a75197b1a682b5b2a4a16471647064a672a042a0328571a271ba61a961a521742151979187b1647164
private theorem box17156_2_gram22_checked : box17156_2_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram22_run (by decide +kernel)

def box17156_2_gram18 : Tree 12 := .split 15 0xa964a672a572a34287a1a27171207094716474909460b243432140213210 1 6 (-135742263295923) box17156_2_gram19 box17156_2_gram22
private theorem box17156_2_gram18_checked : box17156_2_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_2_gram18_run box17156_2_gram18_left_eq box17156_2_gram18_right_eq box17156_2_gram19_checked box17156_2_gram22_checked

def box17156_2_gram12 : Tree 12 := .split 0 0x0 1 2 (46224000490260) box17156_2_gram13 box17156_2_gram18
private theorem box17156_2_gram12_checked : box17156_2_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_2_gram12_run box17156_2_gram12_left_eq box17156_2_gram12_right_eq box17156_2_gram13_checked box17156_2_gram18_checked

def box17156_2_gram2 : Tree 12 := .split 0 0x0 1 6 (-158793572483719) box17156_2_gram3 box17156_2_gram12
private theorem box17156_2_gram2_checked : box17156_2_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram2_run box17156_2_gram2_left_eq box17156_2_gram2_right_eq box17156_2_gram3_checked box17156_2_gram12_checked

private def box17156_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram1_right.bind (run row17156Orientation.signs 32 0x815281328271825171a8519791875187879582959875716481936172915287a1987185717120519791875187716470649243617287a143219460213074207120321071647064614240217490946021303210402121303210))).map Grid.toRows)
private def box17156_2_gram23_run0 : Option (Grid 12) := box17156_2_gram23_run0Rows.map Grid.ofRows
private theorem box17156_2_gram23_run0_eq : (box17156_2_gram1_right.bind (run row17156Orientation.signs 32 0x815281328271825171a8519791875187879582959875716481936172915287a1987185717120519791875187716470649243617287a143219460213074207120321071647064614240217490946021303210402121303210)) = box17156_2_gram23_run0 := by decide +kernel

private def box17156_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram23_run0.bind (run row17156Orientation.signs 12 0x815281328271825171a85197918751878795829598757164))).map Grid.toRows)
private def box17156_2_gram23_run32 : Option (Grid 12) := box17156_2_gram23_run32Rows.map Grid.ofRows
private theorem box17156_2_gram23_run32_eq : (box17156_2_gram23_run0.bind (run row17156Orientation.signs 12 0x815281328271825171a85197918751878795829598757164)) = box17156_2_gram23_run32 := by decide +kernel

private theorem box17156_2_gram23_run : box17156_2_gram1_right.bind (run row17156Orientation.signs 44 0x815281328271825171a8519791875187879582959875716481936172915287a1987185717120519791875187716470649243617287a143219460213074207120321071647064614240217490946021303210402121303210) = box17156_2_gram23_run32 :=
  run_from_eq row17156Orientation.signs 32 12 0x815281328271825171a8519791875187879582959875716481936172915287a1987185717120519791875187716470649243617287a143219460213074207120321071647064614240217490946021303210402121303210 box17156_2_gram23_run0_eq (box17156_2_gram23_run32_eq)

def box17156_2_gram23 : Tree 12 := .close 44 0x815281328271825171a8519791875187879582959875716481936172915287a1987185717120519791875187716470649243617287a143219460213074207120321071647064614240217490946021303210402121303210
private theorem box17156_2_gram23_checked : box17156_2_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram23_run (by decide +kernel)

def box17156_2_gram1 : Tree 12 := .split 5 0xa276a642a276a6422160 1 2 (76694471056635) box17156_2_gram2 box17156_2_gram23
private theorem box17156_2_gram1_checked : box17156_2_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram1_run box17156_2_gram1_left_eq box17156_2_gram1_right_eq box17156_2_gram2_checked box17156_2_gram23_checked

private def box17156_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram0_right.bind (run row17156Orientation.signs 25 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a641))).map Grid.toRows)
private def box17156_2_gram24_run0 : Option (Grid 12) := box17156_2_gram24_run0Rows.map Grid.ofRows
private theorem box17156_2_gram24_run0_eq : (box17156_2_gram0_right.bind (run row17156Orientation.signs 25 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a641)) = box17156_2_gram24_run0 := by decide +kernel

private theorem box17156_2_gram24_run : box17156_2_gram0_right.bind (run row17156Orientation.signs 25 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a641) = box17156_2_gram24_run0 :=
  box17156_2_gram24_run0_eq

private def box17156_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram24_run0 0 0 1 2 (77448641622966) false).map Grid.toRows)
private def box17156_2_gram24_left : Option (Grid 12) := box17156_2_gram24_leftRows.map Grid.ofRows
private theorem box17156_2_gram24_left_eq : splitChild? row17156Orientation.signs box17156_2_gram24_run0 0 0 1 2 (77448641622966) false = box17156_2_gram24_left := by decide +kernel

private def box17156_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram24_run0 0 0 1 2 (77448641622966) true).map Grid.toRows)
private def box17156_2_gram24_right : Option (Grid 12) := box17156_2_gram24_rightRows.map Grid.ofRows
private theorem box17156_2_gram24_right_eq : splitChild? row17156Orientation.signs box17156_2_gram24_run0 0 0 1 2 (77448641622966) true = box17156_2_gram24_right := by decide +kernel

private theorem box17156_2_gram25_run : box17156_2_gram24_left.bind (run row17156Orientation.signs 0 0x0) = box17156_2_gram24_left :=
  run_from_zero row17156Orientation.signs 0 box17156_2_gram24_left

private def box17156_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram24_left 0 0 1 6 (-70778142829560) false).map Grid.toRows)
private def box17156_2_gram25_left : Option (Grid 12) := box17156_2_gram25_leftRows.map Grid.ofRows
private theorem box17156_2_gram25_left_eq : splitChild? row17156Orientation.signs box17156_2_gram24_left 0 0 1 6 (-70778142829560) false = box17156_2_gram25_left := by decide +kernel

private def box17156_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_2_gram24_left 0 0 1 6 (-70778142829560) true).map Grid.toRows)
private def box17156_2_gram25_right : Option (Grid 12) := box17156_2_gram25_rightRows.map Grid.ofRows
private theorem box17156_2_gram25_right_eq : splitChild? row17156Orientation.signs box17156_2_gram24_left 0 0 1 6 (-70778142829560) true = box17156_2_gram25_right := by decide +kernel

private def box17156_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram25_left.bind (run row17156Orientation.signs 32 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b96391639243914390437062ba61634160314031a3214321749094603240b3a8a27670949463a672ba6163414031a32143214310a276a67232414031a2764361a6416310))).map Grid.toRows)
private def box17156_2_gram26_run0 : Option (Grid 12) := box17156_2_gram26_run0Rows.map Grid.ofRows
private theorem box17156_2_gram26_run0_eq : (box17156_2_gram25_left.bind (run row17156Orientation.signs 32 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b96391639243914390437062ba61634160314031a3214321749094603240b3a8a27670949463a672ba6163414031a32143214310a276a67232414031a2764361a6416310)) = box17156_2_gram26_run0 := by decide +kernel

private def box17156_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram26_run0.bind (run row17156Orientation.signs 21 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b9639163))).map Grid.toRows)
private def box17156_2_gram26_run32 : Option (Grid 12) := box17156_2_gram26_run32Rows.map Grid.ofRows
private theorem box17156_2_gram26_run32_eq : (box17156_2_gram26_run0.bind (run row17156Orientation.signs 21 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b9639163)) = box17156_2_gram26_run32 := by decide +kernel

private theorem box17156_2_gram26_run : box17156_2_gram25_left.bind (run row17156Orientation.signs 53 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b96391639243914390437062ba61634160314031a3214321749094603240b3a8a27670949463a672ba6163414031a32143214310a276a67232414031a2764361a6416310) = box17156_2_gram26_run32 :=
  run_from_eq row17156Orientation.signs 32 21 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b96391639243914390437062ba61634160314031a3214321749094603240b3a8a27670949463a672ba6163414031a32143214310a276a67232414031a2764361a6416310 box17156_2_gram26_run0_eq (box17156_2_gram26_run32_eq)

def box17156_2_gram26 : Tree 12 := .close 53 0xb295b2a4b9639243ba32a2714361634163214321946071203210b3a8219692b5b295b2a47164b96391639243914390437062ba61634160314031a3214321749094603240b3a8a27670949463a672ba6163414031a32143214310a276a67232414031a2764361a6416310
private theorem box17156_2_gram26_checked : box17156_2_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box17156_2_gram26_run (by decide +kernel)

private def box17156_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_2_gram27_run0 : Option (Grid 12) := box17156_2_gram27_run0Rows.map Grid.ofRows
private theorem box17156_2_gram27_run0_eq : (box17156_2_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_2_gram27_run0 := by decide +kernel

private theorem box17156_2_gram27_run : box17156_2_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_2_gram27_run0 :=
  box17156_2_gram27_run0_eq

def box17156_2_gram27 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_2_gram27_checked : box17156_2_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram27_run (by decide +kernel)

def box17156_2_gram25 : Tree 12 := .split 0 0x0 1 6 (-70778142829560) box17156_2_gram26 box17156_2_gram27
private theorem box17156_2_gram25_checked : box17156_2_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram24_left = true :=
  Tree.checkToFrom_split_eq box17156_2_gram25_run box17156_2_gram25_left_eq box17156_2_gram25_right_eq box17156_2_gram26_checked box17156_2_gram27_checked

private def box17156_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram24_right.bind (run row17156Orientation.signs 32 0x61936310918761a491647164983287a182a1a671213074207120321061a4716470649243a6728231432140217490946021303210a27661a4a672a641402121303210))).map Grid.toRows)
private def box17156_2_gram28_run0 : Option (Grid 12) := box17156_2_gram28_run0Rows.map Grid.ofRows
private theorem box17156_2_gram28_run0_eq : (box17156_2_gram24_right.bind (run row17156Orientation.signs 32 0x61936310918761a491647164983287a182a1a671213074207120321061a4716470649243a6728231432140217490946021303210a27661a4a672a641402121303210)) = box17156_2_gram28_run0 := by decide +kernel

private def box17156_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_2_gram28_run0.bind (run row17156Orientation.signs 1 0x6193))).map Grid.toRows)
private def box17156_2_gram28_run32 : Option (Grid 12) := box17156_2_gram28_run32Rows.map Grid.ofRows
private theorem box17156_2_gram28_run32_eq : (box17156_2_gram28_run0.bind (run row17156Orientation.signs 1 0x6193)) = box17156_2_gram28_run32 := by decide +kernel

private theorem box17156_2_gram28_run : box17156_2_gram24_right.bind (run row17156Orientation.signs 33 0x61936310918761a491647164983287a182a1a671213074207120321061a4716470649243a6728231432140217490946021303210a27661a4a672a641402121303210) = box17156_2_gram28_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0x61936310918761a491647164983287a182a1a671213074207120321061a4716470649243a6728231432140217490946021303210a27661a4a672a641402121303210 box17156_2_gram28_run0_eq (box17156_2_gram28_run32_eq)

def box17156_2_gram28 : Tree 12 := .close 33 0x61936310918761a491647164983287a182a1a671213074207120321061a4716470649243a6728231432140217490946021303210a27661a4a672a641402121303210
private theorem box17156_2_gram28_checked : box17156_2_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_2_gram28_run (by decide +kernel)

def box17156_2_gram24 : Tree 12 := .split 25 0xa27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a641a27661a4a672a276a672a276a672a276a641 1 2 (77448641622966) box17156_2_gram25 box17156_2_gram28
private theorem box17156_2_gram24_checked : box17156_2_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_2_gram24_run box17156_2_gram24_left_eq box17156_2_gram24_right_eq box17156_2_gram25_checked box17156_2_gram28_checked

def box17156_2_gram0 : Tree 12 := .split 2 0x51422140 1 6 (-112690954108126) box17156_2_gram1 box17156_2_gram24
private theorem box17156_2_gram0_checked : box17156_2_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_2_start = true :=
  Tree.checkToFrom_split_eq box17156_2_gram0_run box17156_2_gram0_left_eq box17156_2_gram0_right_eq box17156_2_gram1_checked box17156_2_gram24_checked

def box17156_2 : CoherenceTree 12 := .box box17156_2_gram0

theorem box17156_2_checked : box17156_2.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17156_2_gram0)
    box17156_2_start_eq box17156_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
