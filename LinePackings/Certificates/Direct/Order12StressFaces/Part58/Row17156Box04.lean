module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17156_4_start : Option (Grid 12) := box17156_4_startRows.map Grid.ofRows
private theorem box17156_4_start_eq : (some (angleStart row17156Pattern row17156Cuts (205265626766245, 205635062673177))) = box17156_4_start := by decide +kernel

private def box17156_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_start.bind (run row17156Orientation.signs 3 0x735251422140))).map Grid.toRows)
private def box17156_4_gram0_run0 : Option (Grid 12) := box17156_4_gram0_run0Rows.map Grid.ofRows
private theorem box17156_4_gram0_run0_eq : (box17156_4_start.bind (run row17156Orientation.signs 3 0x735251422140)) = box17156_4_gram0_run0 := by decide +kernel

private theorem box17156_4_gram0_run : box17156_4_start.bind (run row17156Orientation.signs 3 0x735251422140) = box17156_4_gram0_run0 :=
  box17156_4_gram0_run0_eq

private def box17156_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram0_run0 0 0 1 6 (-114066519206826) false).map Grid.toRows)
private def box17156_4_gram0_left : Option (Grid 12) := box17156_4_gram0_leftRows.map Grid.ofRows
private theorem box17156_4_gram0_left_eq : splitChild? row17156Orientation.signs box17156_4_gram0_run0 0 0 1 6 (-114066519206826) false = box17156_4_gram0_left := by decide +kernel

private def box17156_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram0_run0 0 0 1 6 (-114066519206826) true).map Grid.toRows)
private def box17156_4_gram0_right : Option (Grid 12) := box17156_4_gram0_rightRows.map Grid.ofRows
private theorem box17156_4_gram0_right_eq : splitChild? row17156Orientation.signs box17156_4_gram0_run0 0 0 1 6 (-114066519206826) true = box17156_4_gram0_right := by decide +kernel

private def box17156_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160))).map Grid.toRows)
private def box17156_4_gram1_run0 : Option (Grid 12) := box17156_4_gram1_run0Rows.map Grid.ofRows
private theorem box17156_4_gram1_run0_eq : (box17156_4_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160)) = box17156_4_gram1_run0 := by decide +kernel

private theorem box17156_4_gram1_run : box17156_4_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160) = box17156_4_gram1_run0 :=
  box17156_4_gram1_run0_eq

private def box17156_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram1_run0 0 0 1 2 (76850031072314) false).map Grid.toRows)
private def box17156_4_gram1_left : Option (Grid 12) := box17156_4_gram1_leftRows.map Grid.ofRows
private theorem box17156_4_gram1_left_eq : splitChild? row17156Orientation.signs box17156_4_gram1_run0 0 0 1 2 (76850031072314) false = box17156_4_gram1_left := by decide +kernel

private def box17156_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram1_run0 0 0 1 2 (76850031072314) true).map Grid.toRows)
private def box17156_4_gram1_right : Option (Grid 12) := box17156_4_gram1_rightRows.map Grid.ofRows
private theorem box17156_4_gram1_right_eq : splitChild? row17156Orientation.signs box17156_4_gram1_run0 0 0 1 2 (76850031072314) true = box17156_4_gram1_right := by decide +kernel

private theorem box17156_4_gram2_run : box17156_4_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram1_left

private def box17156_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram1_left 0 0 1 6 (-159850790940002) false).map Grid.toRows)
private def box17156_4_gram2_left : Option (Grid 12) := box17156_4_gram2_leftRows.map Grid.ofRows
private theorem box17156_4_gram2_left_eq : splitChild? row17156Orientation.signs box17156_4_gram1_left 0 0 1 6 (-159850790940002) false = box17156_4_gram2_left := by decide +kernel

private def box17156_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram1_left 0 0 1 6 (-159850790940002) true).map Grid.toRows)
private def box17156_4_gram2_right : Option (Grid 12) := box17156_4_gram2_rightRows.map Grid.ofRows
private theorem box17156_4_gram2_right_eq : splitChild? row17156Orientation.signs box17156_4_gram1_left 0 0 1 6 (-159850790940002) true = box17156_4_gram2_right := by decide +kernel

private theorem box17156_4_gram3_run : box17156_4_gram2_left.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram2_left :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram2_left

private def box17156_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram2_left 0 0 1 2 (47377485500112) false).map Grid.toRows)
private def box17156_4_gram3_left : Option (Grid 12) := box17156_4_gram3_leftRows.map Grid.ofRows
private theorem box17156_4_gram3_left_eq : splitChild? row17156Orientation.signs box17156_4_gram2_left 0 0 1 2 (47377485500112) false = box17156_4_gram3_left := by decide +kernel

private def box17156_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram2_left 0 0 1 2 (47377485500112) true).map Grid.toRows)
private def box17156_4_gram3_right : Option (Grid 12) := box17156_4_gram3_rightRows.map Grid.ofRows
private theorem box17156_4_gram3_right_eq : splitChild? row17156Orientation.signs box17156_4_gram2_left 0 0 1 2 (47377485500112) true = box17156_4_gram3_right := by decide +kernel

private theorem box17156_4_gram4_run : box17156_4_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram3_left

private def box17156_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram3_left 0 0 1 6 (-182742926806590) false).map Grid.toRows)
private def box17156_4_gram4_left : Option (Grid 12) := box17156_4_gram4_leftRows.map Grid.ofRows
private theorem box17156_4_gram4_left_eq : splitChild? row17156Orientation.signs box17156_4_gram3_left 0 0 1 6 (-182742926806590) false = box17156_4_gram4_left := by decide +kernel

private def box17156_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram3_left 0 0 1 6 (-182742926806590) true).map Grid.toRows)
private def box17156_4_gram4_right : Option (Grid 12) := box17156_4_gram4_rightRows.map Grid.ofRows
private theorem box17156_4_gram4_right_eq : splitChild? row17156Orientation.signs box17156_4_gram3_left 0 0 1 6 (-182742926806590) true = box17156_4_gram4_right := by decide +kernel

private def box17156_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_4_gram5_run0 : Option (Grid 12) := box17156_4_gram5_run0Rows.map Grid.ofRows
private theorem box17156_4_gram5_run0_eq : (box17156_4_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_4_gram5_run0 := by decide +kernel

private theorem box17156_4_gram5_run : box17156_4_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_4_gram5_run0 :=
  box17156_4_gram5_run0_eq

def box17156_4_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_4_gram5_checked : box17156_4_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram5_run (by decide +kernel)

private def box17156_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram4_right.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_4_gram6_run0 : Option (Grid 12) := box17156_4_gram6_run0Rows.map Grid.ofRows
private theorem box17156_4_gram6_run0_eq : (box17156_4_gram4_right.bind (run row17156Orientation.signs 1 0x7162)) = box17156_4_gram6_run0 := by decide +kernel

private theorem box17156_4_gram6_run : box17156_4_gram4_right.bind (run row17156Orientation.signs 1 0x7162) = box17156_4_gram6_run0 :=
  box17156_4_gram6_run0_eq

private def box17156_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram6_run0 0 0 1 2 (32641212714011) false).map Grid.toRows)
private def box17156_4_gram6_left : Option (Grid 12) := box17156_4_gram6_leftRows.map Grid.ofRows
private theorem box17156_4_gram6_left_eq : splitChild? row17156Orientation.signs box17156_4_gram6_run0 0 0 1 2 (32641212714011) false = box17156_4_gram6_left := by decide +kernel

private def box17156_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram6_run0 0 0 1 2 (32641212714011) true).map Grid.toRows)
private def box17156_4_gram6_right : Option (Grid 12) := box17156_4_gram6_rightRows.map Grid.ofRows
private theorem box17156_4_gram6_right_eq : splitChild? row17156Orientation.signs box17156_4_gram6_run0 0 0 1 2 (32641212714011) true = box17156_4_gram6_right := by decide +kernel

private def box17156_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram6_left.bind (run row17156Orientation.signs 10 0x7164749691439460716240314321602182103210))).map Grid.toRows)
private def box17156_4_gram7_run0 : Option (Grid 12) := box17156_4_gram7_run0Rows.map Grid.ofRows
private theorem box17156_4_gram7_run0_eq : (box17156_4_gram6_left.bind (run row17156Orientation.signs 10 0x7164749691439460716240314321602182103210)) = box17156_4_gram7_run0 := by decide +kernel

private theorem box17156_4_gram7_run : box17156_4_gram6_left.bind (run row17156Orientation.signs 10 0x7164749691439460716240314321602182103210) = box17156_4_gram7_run0 :=
  box17156_4_gram7_run0_eq

private def box17156_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram7_run0 0 0 1 6 (-171296858873296) false).map Grid.toRows)
private def box17156_4_gram7_left : Option (Grid 12) := box17156_4_gram7_leftRows.map Grid.ofRows
private theorem box17156_4_gram7_left_eq : splitChild? row17156Orientation.signs box17156_4_gram7_run0 0 0 1 6 (-171296858873296) false = box17156_4_gram7_left := by decide +kernel

private def box17156_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram7_run0 0 0 1 6 (-171296858873296) true).map Grid.toRows)
private def box17156_4_gram7_right : Option (Grid 12) := box17156_4_gram7_rightRows.map Grid.ofRows
private theorem box17156_4_gram7_right_eq : splitChild? row17156Orientation.signs box17156_4_gram7_run0 0 0 1 6 (-171296858873296) true = box17156_4_gram7_right := by decide +kernel

private def box17156_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram7_left.bind (run row17156Orientation.signs 21 0x82718251852182a7519791875187716487a1987174217164a142a2717421749094607162706242616021))).map Grid.toRows)
private def box17156_4_gram8_run0 : Option (Grid 12) := box17156_4_gram8_run0Rows.map Grid.ofRows
private theorem box17156_4_gram8_run0_eq : (box17156_4_gram7_left.bind (run row17156Orientation.signs 21 0x82718251852182a7519791875187716487a1987174217164a142a2717421749094607162706242616021)) = box17156_4_gram8_run0 := by decide +kernel

private theorem box17156_4_gram8_run : box17156_4_gram7_left.bind (run row17156Orientation.signs 21 0x82718251852182a7519791875187716487a1987174217164a142a2717421749094607162706242616021) = box17156_4_gram8_run0 :=
  box17156_4_gram8_run0_eq

def box17156_4_gram8 : Tree 12 := .close 21 0x82718251852182a7519791875187716487a1987174217164a142a2717421749094607162706242616021
private theorem box17156_4_gram8_checked : box17156_4_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram8_run (by decide +kernel)

private def box17156_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram7_right.bind (run row17156Orientation.signs 25 0x9183984384a281a2a1729152a142843282a1a2819871a27182a75187a14287a1a27192717164a142a2717421749671649461))).map Grid.toRows)
private def box17156_4_gram9_run0 : Option (Grid 12) := box17156_4_gram9_run0Rows.map Grid.ofRows
private theorem box17156_4_gram9_run0_eq : (box17156_4_gram7_right.bind (run row17156Orientation.signs 25 0x9183984384a281a2a1729152a142843282a1a2819871a27182a75187a14287a1a27192717164a142a2717421749671649461)) = box17156_4_gram9_run0 := by decide +kernel

private theorem box17156_4_gram9_run : box17156_4_gram7_right.bind (run row17156Orientation.signs 25 0x9183984384a281a2a1729152a142843282a1a2819871a27182a75187a14287a1a27192717164a142a2717421749671649461) = box17156_4_gram9_run0 :=
  box17156_4_gram9_run0_eq

def box17156_4_gram9 : Tree 12 := .close 25 0x9183984384a281a2a1729152a142843282a1a2819871a27182a75187a14287a1a27192717164a142a2717421749671649461
private theorem box17156_4_gram9_checked : box17156_4_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram9_run (by decide +kernel)

def box17156_4_gram7 : Tree 12 := .split 10 0x7164749691439460716240314321602182103210 1 6 (-171296858873296) box17156_4_gram8 box17156_4_gram9
private theorem box17156_4_gram7_checked : box17156_4_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram7_run box17156_4_gram7_left_eq box17156_4_gram7_right_eq box17156_4_gram8_checked box17156_4_gram9_checked

private def box17156_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram6_right.bind (run row17156Orientation.signs 31 0x215454b3b35254215321b3a8519791875187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a27173217164b243716273527432732143213210))).map Grid.toRows)
private def box17156_4_gram10_run0 : Option (Grid 12) := box17156_4_gram10_run0Rows.map Grid.ofRows
private theorem box17156_4_gram10_run0_eq : (box17156_4_gram6_right.bind (run row17156Orientation.signs 31 0x215454b3b35254215321b3a8519791875187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a27173217164b243716273527432732143213210)) = box17156_4_gram10_run0 := by decide +kernel

private theorem box17156_4_gram10_run : box17156_4_gram6_right.bind (run row17156Orientation.signs 31 0x215454b3b35254215321b3a8519791875187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a27173217164b243716273527432732143213210) = box17156_4_gram10_run0 :=
  box17156_4_gram10_run0_eq

def box17156_4_gram10 : Tree 12 := .close 31 0x215454b3b35254215321b3a8519791875187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a27173217164b243716273527432732143213210
private theorem box17156_4_gram10_checked : box17156_4_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram10_run (by decide +kernel)

def box17156_4_gram6 : Tree 12 := .split 1 0x7162 1 2 (32641212714011) box17156_4_gram7 box17156_4_gram10
private theorem box17156_4_gram6_checked : box17156_4_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram6_run box17156_4_gram6_left_eq box17156_4_gram6_right_eq box17156_4_gram7_checked box17156_4_gram10_checked

def box17156_4_gram4 : Tree 12 := .split 0 0x0 1 6 (-182742926806590) box17156_4_gram5 box17156_4_gram6
private theorem box17156_4_gram4_checked : box17156_4_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram4_run box17156_4_gram4_left_eq box17156_4_gram4_right_eq box17156_4_gram5_checked box17156_4_gram6_checked

private def box17156_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_4_gram11_run0 : Option (Grid 12) := box17156_4_gram11_run0Rows.map Grid.ofRows
private theorem box17156_4_gram11_run0_eq : (box17156_4_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_4_gram11_run0 := by decide +kernel

private theorem box17156_4_gram11_run : box17156_4_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_4_gram11_run0 :=
  box17156_4_gram11_run0_eq

def box17156_4_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_4_gram11_checked : box17156_4_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram11_run (by decide +kernel)

def box17156_4_gram3 : Tree 12 := .split 0 0x0 1 2 (47377485500112) box17156_4_gram4 box17156_4_gram11
private theorem box17156_4_gram3_checked : box17156_4_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram3_run box17156_4_gram3_left_eq box17156_4_gram3_right_eq box17156_4_gram4_checked box17156_4_gram11_checked

private theorem box17156_4_gram12_run : box17156_4_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram2_right

private def box17156_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram2_right 0 0 1 2 (47377485500112) false).map Grid.toRows)
private def box17156_4_gram12_left : Option (Grid 12) := box17156_4_gram12_leftRows.map Grid.ofRows
private theorem box17156_4_gram12_left_eq : splitChild? row17156Orientation.signs box17156_4_gram2_right 0 0 1 2 (47377485500112) false = box17156_4_gram12_left := by decide +kernel

private def box17156_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram2_right 0 0 1 2 (47377485500112) true).map Grid.toRows)
private def box17156_4_gram12_right : Option (Grid 12) := box17156_4_gram12_rightRows.map Grid.ofRows
private theorem box17156_4_gram12_right_eq : splitChild? row17156Orientation.signs box17156_4_gram2_right 0 0 1 2 (47377485500112) true = box17156_4_gram12_right := by decide +kernel

private def box17156_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210))).map Grid.toRows)
private def box17156_4_gram13_run0 : Option (Grid 12) := box17156_4_gram13_run0Rows.map Grid.ofRows
private theorem box17156_4_gram13_run0_eq : (box17156_4_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210)) = box17156_4_gram13_run0 := by decide +kernel

private theorem box17156_4_gram13_run : box17156_4_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210) = box17156_4_gram13_run0 :=
  box17156_4_gram13_run0_eq

private def box17156_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram13_run0 0 0 1 6 (-136958655073414) false).map Grid.toRows)
private def box17156_4_gram13_left : Option (Grid 12) := box17156_4_gram13_leftRows.map Grid.ofRows
private theorem box17156_4_gram13_left_eq : splitChild? row17156Orientation.signs box17156_4_gram13_run0 0 0 1 6 (-136958655073414) false = box17156_4_gram13_left := by decide +kernel

private def box17156_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram13_run0 0 0 1 6 (-136958655073414) true).map Grid.toRows)
private def box17156_4_gram13_right : Option (Grid 12) := box17156_4_gram13_rightRows.map Grid.ofRows
private theorem box17156_4_gram13_right_eq : splitChild? row17156Orientation.signs box17156_4_gram13_run0 0 0 1 6 (-136958655073414) true = box17156_4_gram13_right := by decide +kernel

private theorem box17156_4_gram14_run : box17156_4_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram13_left

private def box17156_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram13_left 0 0 1 2 (32641212714011) false).map Grid.toRows)
private def box17156_4_gram14_left : Option (Grid 12) := box17156_4_gram14_leftRows.map Grid.ofRows
private theorem box17156_4_gram14_left_eq : splitChild? row17156Orientation.signs box17156_4_gram13_left 0 0 1 2 (32641212714011) false = box17156_4_gram14_left := by decide +kernel

private def box17156_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram13_left 0 0 1 2 (32641212714011) true).map Grid.toRows)
private def box17156_4_gram14_right : Option (Grid 12) := box17156_4_gram14_rightRows.map Grid.ofRows
private theorem box17156_4_gram14_right_eq : splitChild? row17156Orientation.signs box17156_4_gram13_left 0 0 1 2 (32641212714011) true = box17156_4_gram14_right := by decide +kernel

private def box17156_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram14_left.bind (run row17156Orientation.signs 32 0x82b5b28382a18571a271b3a882a77162a14287a1a2717164ba43742174a67164a672a271a321519774a67164a672a27174a6a672a642a142a271a142a2717164749691439460b2437162403143213210))).map Grid.toRows)
private def box17156_4_gram15_run0 : Option (Grid 12) := box17156_4_gram15_run0Rows.map Grid.ofRows
private theorem box17156_4_gram15_run0_eq : (box17156_4_gram14_left.bind (run row17156Orientation.signs 32 0x82b5b28382a18571a271b3a882a77162a14287a1a2717164ba43742174a67164a672a271a321519774a67164a672a27174a6a672a642a142a271a142a2717164749691439460b2437162403143213210)) = box17156_4_gram15_run0 := by decide +kernel

private def box17156_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram15_run0.bind (run row17156Orientation.signs 8 0x82b5b28382a18571a271b3a882a77162))).map Grid.toRows)
private def box17156_4_gram15_run32 : Option (Grid 12) := box17156_4_gram15_run32Rows.map Grid.ofRows
private theorem box17156_4_gram15_run32_eq : (box17156_4_gram15_run0.bind (run row17156Orientation.signs 8 0x82b5b28382a18571a271b3a882a77162)) = box17156_4_gram15_run32 := by decide +kernel

private theorem box17156_4_gram15_run : box17156_4_gram14_left.bind (run row17156Orientation.signs 40 0x82b5b28382a18571a271b3a882a77162a14287a1a2717164ba43742174a67164a672a271a321519774a67164a672a27174a6a672a642a142a271a142a2717164749691439460b2437162403143213210) = box17156_4_gram15_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0x82b5b28382a18571a271b3a882a77162a14287a1a2717164ba43742174a67164a672a271a321519774a67164a672a27174a6a672a642a142a271a142a2717164749691439460b2437162403143213210 box17156_4_gram15_run0_eq (box17156_4_gram15_run32_eq)

def box17156_4_gram15 : Tree 12 := .close 40 0x82b5b28382a18571a271b3a882a77162a14287a1a2717164ba43742174a67164a672a271a321519774a67164a672a27174a6a672a642a142a271a142a2717164749691439460b2437162403143213210
private theorem box17156_4_gram15_checked : box17156_4_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram15_run (by decide +kernel)

private def box17156_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram14_right.bind (run row17156Orientation.signs 32 0x21a882b5b283a14282a18571a2717120b3a87164a142ba32703287a1a2717421a3217321716482b3b2437362a142a2717421b3a873a87164ba43a342a2717496716474909460716251326341432140213210))).map Grid.toRows)
private def box17156_4_gram16_run0 : Option (Grid 12) := box17156_4_gram16_run0Rows.map Grid.ofRows
private theorem box17156_4_gram16_run0_eq : (box17156_4_gram14_right.bind (run row17156Orientation.signs 32 0x21a882b5b283a14282a18571a2717120b3a87164a142ba32703287a1a2717421a3217321716482b3b2437362a142a2717421b3a873a87164ba43a342a2717496716474909460716251326341432140213210)) = box17156_4_gram16_run0 := by decide +kernel

private def box17156_4_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram16_run0.bind (run row17156Orientation.signs 9 0x21a882b5b283a14282a18571a2717120b3a8))).map Grid.toRows)
private def box17156_4_gram16_run32 : Option (Grid 12) := box17156_4_gram16_run32Rows.map Grid.ofRows
private theorem box17156_4_gram16_run32_eq : (box17156_4_gram16_run0.bind (run row17156Orientation.signs 9 0x21a882b5b283a14282a18571a2717120b3a8)) = box17156_4_gram16_run32 := by decide +kernel

private theorem box17156_4_gram16_run : box17156_4_gram14_right.bind (run row17156Orientation.signs 41 0x21a882b5b283a14282a18571a2717120b3a87164a142ba32703287a1a2717421a3217321716482b3b2437362a142a2717421b3a873a87164ba43a342a2717496716474909460716251326341432140213210) = box17156_4_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0x21a882b5b283a14282a18571a2717120b3a87164a142ba32703287a1a2717421a3217321716482b3b2437362a142a2717421b3a873a87164ba43a342a2717496716474909460716251326341432140213210 box17156_4_gram16_run0_eq (box17156_4_gram16_run32_eq)

def box17156_4_gram16 : Tree 12 := .close 41 0x21a882b5b283a14282a18571a2717120b3a87164a142ba32703287a1a2717421a3217321716482b3b2437362a142a2717421b3a873a87164ba43a342a2717496716474909460716251326341432140213210
private theorem box17156_4_gram16_checked : box17156_4_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram16_run (by decide +kernel)

def box17156_4_gram14 : Tree 12 := .split 0 0x0 1 2 (32641212714011) box17156_4_gram15 box17156_4_gram16
private theorem box17156_4_gram14_checked : box17156_4_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram14_run box17156_4_gram14_left_eq box17156_4_gram14_right_eq box17156_4_gram15_checked box17156_4_gram16_checked

private def box17156_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram13_right.bind (run row17156Orientation.signs 4 0x7164749694609461))).map Grid.toRows)
private def box17156_4_gram17_run0 : Option (Grid 12) := box17156_4_gram17_run0Rows.map Grid.ofRows
private theorem box17156_4_gram17_run0_eq : (box17156_4_gram13_right.bind (run row17156Orientation.signs 4 0x7164749694609461)) = box17156_4_gram17_run0 := by decide +kernel

private theorem box17156_4_gram17_run : box17156_4_gram13_right.bind (run row17156Orientation.signs 4 0x7164749694609461) = box17156_4_gram17_run0 :=
  box17156_4_gram17_run0_eq

private def box17156_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram17_run0 0 0 1 2 (32641212714011) false).map Grid.toRows)
private def box17156_4_gram17_left : Option (Grid 12) := box17156_4_gram17_leftRows.map Grid.ofRows
private theorem box17156_4_gram17_left_eq : splitChild? row17156Orientation.signs box17156_4_gram17_run0 0 0 1 2 (32641212714011) false = box17156_4_gram17_left := by decide +kernel

private def box17156_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram17_run0 0 0 1 2 (32641212714011) true).map Grid.toRows)
private def box17156_4_gram17_right : Option (Grid 12) := box17156_4_gram17_rightRows.map Grid.ofRows
private theorem box17156_4_gram17_right_eq : splitChild? row17156Orientation.signs box17156_4_gram17_run0 0 0 1 2 (32641212714011) true = box17156_4_gram17_right := by decide +kernel

private def box17156_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram17_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162))).map Grid.toRows)
private def box17156_4_gram18_run0 : Option (Grid 12) := box17156_4_gram18_run0Rows.map Grid.ofRows
private theorem box17156_4_gram18_run0_eq : (box17156_4_gram17_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162)) = box17156_4_gram18_run0 := by decide +kernel

private theorem box17156_4_gram18_run : box17156_4_gram17_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162) = box17156_4_gram18_run0 :=
  box17156_4_gram18_run0_eq

def box17156_4_gram18 : Tree 12 := .close 5 0x62a7a621a276a6717162
private theorem box17156_4_gram18_checked : box17156_4_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram18_run (by decide +kernel)

private def box17156_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram17_right.bind (run row17156Orientation.signs 27 0x82b5b2a4b24382a18571a2718271ba61872171208273a67273627342a14287a1a2717341742143217021716251324261712082103210))).map Grid.toRows)
private def box17156_4_gram19_run0 : Option (Grid 12) := box17156_4_gram19_run0Rows.map Grid.ofRows
private theorem box17156_4_gram19_run0_eq : (box17156_4_gram17_right.bind (run row17156Orientation.signs 27 0x82b5b2a4b24382a18571a2718271ba61872171208273a67273627342a14287a1a2717341742143217021716251324261712082103210)) = box17156_4_gram19_run0 := by decide +kernel

private theorem box17156_4_gram19_run : box17156_4_gram17_right.bind (run row17156Orientation.signs 27 0x82b5b2a4b24382a18571a2718271ba61872171208273a67273627342a14287a1a2717341742143217021716251324261712082103210) = box17156_4_gram19_run0 :=
  box17156_4_gram19_run0_eq

def box17156_4_gram19 : Tree 12 := .close 27 0x82b5b2a4b24382a18571a2718271ba61872171208273a67273627342a14287a1a2717341742143217021716251324261712082103210
private theorem box17156_4_gram19_checked : box17156_4_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram19_run (by decide +kernel)

def box17156_4_gram17 : Tree 12 := .split 4 0x7164749694609461 1 2 (32641212714011) box17156_4_gram18 box17156_4_gram19
private theorem box17156_4_gram17_checked : box17156_4_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram17_run box17156_4_gram17_left_eq box17156_4_gram17_right_eq box17156_4_gram18_checked box17156_4_gram19_checked

def box17156_4_gram13 : Tree 12 := .split 3 0x403143213210 1 6 (-136958655073414) box17156_4_gram14 box17156_4_gram17
private theorem box17156_4_gram13_checked : box17156_4_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram13_run box17156_4_gram13_left_eq box17156_4_gram13_right_eq box17156_4_gram14_checked box17156_4_gram17_checked

private def box17156_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram12_right.bind (run row17156Orientation.signs 5 0x71207094749694604021))).map Grid.toRows)
private def box17156_4_gram20_run0 : Option (Grid 12) := box17156_4_gram20_run0Rows.map Grid.ofRows
private theorem box17156_4_gram20_run0_eq : (box17156_4_gram12_right.bind (run row17156Orientation.signs 5 0x71207094749694604021)) = box17156_4_gram20_run0 := by decide +kernel

private theorem box17156_4_gram20_run : box17156_4_gram12_right.bind (run row17156Orientation.signs 5 0x71207094749694604021) = box17156_4_gram20_run0 :=
  box17156_4_gram20_run0_eq

private def box17156_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram20_run0 0 0 1 6 (-136958655073414) false).map Grid.toRows)
private def box17156_4_gram20_left : Option (Grid 12) := box17156_4_gram20_leftRows.map Grid.ofRows
private theorem box17156_4_gram20_left_eq : splitChild? row17156Orientation.signs box17156_4_gram20_run0 0 0 1 6 (-136958655073414) false = box17156_4_gram20_left := by decide +kernel

private def box17156_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram20_run0 0 0 1 6 (-136958655073414) true).map Grid.toRows)
private def box17156_4_gram20_right : Option (Grid 12) := box17156_4_gram20_rightRows.map Grid.ofRows
private theorem box17156_4_gram20_right_eq : splitChild? row17156Orientation.signs box17156_4_gram20_run0 0 0 1 6 (-136958655073414) true = box17156_4_gram20_right := by decide +kernel

private def box17156_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram20_left.bind (run row17156Orientation.signs 2 0x71647162))).map Grid.toRows)
private def box17156_4_gram21_run0 : Option (Grid 12) := box17156_4_gram21_run0Rows.map Grid.ofRows
private theorem box17156_4_gram21_run0_eq : (box17156_4_gram20_left.bind (run row17156Orientation.signs 2 0x71647162)) = box17156_4_gram21_run0 := by decide +kernel

private theorem box17156_4_gram21_run : box17156_4_gram20_left.bind (run row17156Orientation.signs 2 0x71647162) = box17156_4_gram21_run0 :=
  box17156_4_gram21_run0_eq

private def box17156_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram21_run0 0 0 1 2 (62113758286213) false).map Grid.toRows)
private def box17156_4_gram21_left : Option (Grid 12) := box17156_4_gram21_leftRows.map Grid.ofRows
private theorem box17156_4_gram21_left_eq : splitChild? row17156Orientation.signs box17156_4_gram21_run0 0 0 1 2 (62113758286213) false = box17156_4_gram21_left := by decide +kernel

private def box17156_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram21_run0 0 0 1 2 (62113758286213) true).map Grid.toRows)
private def box17156_4_gram21_right : Option (Grid 12) := box17156_4_gram21_rightRows.map Grid.ofRows
private theorem box17156_4_gram21_right_eq : splitChild? row17156Orientation.signs box17156_4_gram21_run0 0 0 1 2 (62113758286213) true = box17156_4_gram21_right := by decide +kernel

private def box17156_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram21_left.bind (run row17156Orientation.signs 29 0x32a882b5b2a4a342ba328571a271a3217120b3a87164703287a1a2717421a3217321749073a8b2a4ba43b2437162a3425132a271432140213210))).map Grid.toRows)
private def box17156_4_gram22_run0 : Option (Grid 12) := box17156_4_gram22_run0Rows.map Grid.ofRows
private theorem box17156_4_gram22_run0_eq : (box17156_4_gram21_left.bind (run row17156Orientation.signs 29 0x32a882b5b2a4a342ba328571a271a3217120b3a87164703287a1a2717421a3217321749073a8b2a4ba43b2437162a3425132a271432140213210)) = box17156_4_gram22_run0 := by decide +kernel

private theorem box17156_4_gram22_run : box17156_4_gram21_left.bind (run row17156Orientation.signs 29 0x32a882b5b2a4a342ba328571a271a3217120b3a87164703287a1a2717421a3217321749073a8b2a4ba43b2437162a3425132a271432140213210) = box17156_4_gram22_run0 :=
  box17156_4_gram22_run0_eq

def box17156_4_gram22 : Tree 12 := .close 29 0x32a882b5b2a4a342ba328571a271a3217120b3a87164703287a1a2717421a3217321749073a8b2a4ba43b2437162a3425132a271432140213210
private theorem box17156_4_gram22_checked : box17156_4_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram22_run (by decide +kernel)

private def box17156_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram21_right.bind (run row17156Orientation.signs 22 0x42b5b2a4ba32a271b2515421b3a85197918751877164ba43a34287a1a2717421716471627432432173203210))).map Grid.toRows)
private def box17156_4_gram23_run0 : Option (Grid 12) := box17156_4_gram23_run0Rows.map Grid.ofRows
private theorem box17156_4_gram23_run0_eq : (box17156_4_gram21_right.bind (run row17156Orientation.signs 22 0x42b5b2a4ba32a271b2515421b3a85197918751877164ba43a34287a1a2717421716471627432432173203210)) = box17156_4_gram23_run0 := by decide +kernel

private theorem box17156_4_gram23_run : box17156_4_gram21_right.bind (run row17156Orientation.signs 22 0x42b5b2a4ba32a271b2515421b3a85197918751877164ba43a34287a1a2717421716471627432432173203210) = box17156_4_gram23_run0 :=
  box17156_4_gram23_run0_eq

def box17156_4_gram23 : Tree 12 := .close 22 0x42b5b2a4ba32a271b2515421b3a85197918751877164ba43a34287a1a2717421716471627432432173203210
private theorem box17156_4_gram23_checked : box17156_4_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram23_run (by decide +kernel)

def box17156_4_gram21 : Tree 12 := .split 2 0x71647162 1 2 (62113758286213) box17156_4_gram22 box17156_4_gram23
private theorem box17156_4_gram21_checked : box17156_4_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram21_run box17156_4_gram21_left_eq box17156_4_gram21_right_eq box17156_4_gram22_checked box17156_4_gram23_checked

private def box17156_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram20_right.bind (run row17156Orientation.signs 6 0xba61a672a271a2767164a641))).map Grid.toRows)
private def box17156_4_gram24_run0 : Option (Grid 12) := box17156_4_gram24_run0Rows.map Grid.ofRows
private theorem box17156_4_gram24_run0_eq : (box17156_4_gram20_right.bind (run row17156Orientation.signs 6 0xba61a672a271a2767164a641)) = box17156_4_gram24_run0 := by decide +kernel

private theorem box17156_4_gram24_run : box17156_4_gram20_right.bind (run row17156Orientation.signs 6 0xba61a672a271a2767164a641) = box17156_4_gram24_run0 :=
  box17156_4_gram24_run0_eq

private def box17156_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram24_run0 0 0 1 2 (62113758286213) false).map Grid.toRows)
private def box17156_4_gram24_left : Option (Grid 12) := box17156_4_gram24_leftRows.map Grid.ofRows
private theorem box17156_4_gram24_left_eq : splitChild? row17156Orientation.signs box17156_4_gram24_run0 0 0 1 2 (62113758286213) false = box17156_4_gram24_left := by decide +kernel

private def box17156_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram24_run0 0 0 1 2 (62113758286213) true).map Grid.toRows)
private def box17156_4_gram24_right : Option (Grid 12) := box17156_4_gram24_rightRows.map Grid.ofRows
private theorem box17156_4_gram24_right_eq : splitChild? row17156Orientation.signs box17156_4_gram24_run0 0 0 1 2 (62113758286213) true = box17156_4_gram24_right := by decide +kernel

private def box17156_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram24_left.bind (run row17156Orientation.signs 20 0x21a882b5b2a4a142ba328571a2717120b3a87064b2437162513287a17421a3214321402171203210))).map Grid.toRows)
private def box17156_4_gram25_run0 : Option (Grid 12) := box17156_4_gram25_run0Rows.map Grid.ofRows
private theorem box17156_4_gram25_run0_eq : (box17156_4_gram24_left.bind (run row17156Orientation.signs 20 0x21a882b5b2a4a142ba328571a2717120b3a87064b2437162513287a17421a3214321402171203210)) = box17156_4_gram25_run0 := by decide +kernel

private theorem box17156_4_gram25_run : box17156_4_gram24_left.bind (run row17156Orientation.signs 20 0x21a882b5b2a4a142ba328571a2717120b3a87064b2437162513287a17421a3214321402171203210) = box17156_4_gram25_run0 :=
  box17156_4_gram25_run0_eq

def box17156_4_gram25 : Tree 12 := .close 20 0x21a882b5b2a4a142ba328571a2717120b3a87064b2437162513287a17421a3214321402171203210
private theorem box17156_4_gram25_checked : box17156_4_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram25_run (by decide +kernel)

private def box17156_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram24_right.bind (run row17156Orientation.signs 22 0x312032a882b5b2a4a342ba328571a2717120b3a871647064b243a3427432513287a143214021732071203210))).map Grid.toRows)
private def box17156_4_gram26_run0 : Option (Grid 12) := box17156_4_gram26_run0Rows.map Grid.ofRows
private theorem box17156_4_gram26_run0_eq : (box17156_4_gram24_right.bind (run row17156Orientation.signs 22 0x312032a882b5b2a4a342ba328571a2717120b3a871647064b243a3427432513287a143214021732071203210)) = box17156_4_gram26_run0 := by decide +kernel

private theorem box17156_4_gram26_run : box17156_4_gram24_right.bind (run row17156Orientation.signs 22 0x312032a882b5b2a4a342ba328571a2717120b3a871647064b243a3427432513287a143214021732071203210) = box17156_4_gram26_run0 :=
  box17156_4_gram26_run0_eq

def box17156_4_gram26 : Tree 12 := .close 22 0x312032a882b5b2a4a342ba328571a2717120b3a871647064b243a3427432513287a143214021732071203210
private theorem box17156_4_gram26_checked : box17156_4_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram26_run (by decide +kernel)

def box17156_4_gram24 : Tree 12 := .split 6 0xba61a672a271a2767164a641 1 2 (62113758286213) box17156_4_gram25 box17156_4_gram26
private theorem box17156_4_gram24_checked : box17156_4_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram24_run box17156_4_gram24_left_eq box17156_4_gram24_right_eq box17156_4_gram25_checked box17156_4_gram26_checked

def box17156_4_gram20 : Tree 12 := .split 5 0x71207094749694604021 1 6 (-136958655073414) box17156_4_gram21 box17156_4_gram24
private theorem box17156_4_gram20_checked : box17156_4_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram20_run box17156_4_gram20_left_eq box17156_4_gram20_right_eq box17156_4_gram21_checked box17156_4_gram24_checked

def box17156_4_gram12 : Tree 12 := .split 0 0x0 1 2 (47377485500112) box17156_4_gram13 box17156_4_gram20
private theorem box17156_4_gram12_checked : box17156_4_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram12_run box17156_4_gram12_left_eq box17156_4_gram12_right_eq box17156_4_gram13_checked box17156_4_gram20_checked

def box17156_4_gram2 : Tree 12 := .split 0 0x0 1 6 (-159850790940002) box17156_4_gram3 box17156_4_gram12
private theorem box17156_4_gram2_checked : box17156_4_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram2_run box17156_4_gram2_left_eq box17156_4_gram2_right_eq box17156_4_gram3_checked box17156_4_gram12_checked

private def box17156_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram1_right.bind (run row17156Orientation.signs 32 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a19871857174207120519791877164706492436172b34287a14321402121307420712032107164706461424021213074203210706440217490946021303210402121303210))).map Grid.toRows)
private def box17156_4_gram27_run0 : Option (Grid 12) := box17156_4_gram27_run0Rows.map Grid.ofRows
private theorem box17156_4_gram27_run0_eq : (box17156_4_gram1_right.bind (run row17156Orientation.signs 32 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a19871857174207120519791877164706492436172b34287a14321402121307420712032107164706461424021213074203210706440217490946021303210402121303210)) = box17156_4_gram27_run0 := by decide +kernel

private def box17156_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram27_run0.bind (run row17156Orientation.signs 28 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a198718571))).map Grid.toRows)
private def box17156_4_gram27_run32 : Option (Grid 12) := box17156_4_gram27_run32Rows.map Grid.ofRows
private theorem box17156_4_gram27_run32_eq : (box17156_4_gram27_run0.bind (run row17156Orientation.signs 28 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a198718571)) = box17156_4_gram27_run32 := by decide +kernel

private theorem box17156_4_gram27_run : box17156_4_gram1_right.bind (run row17156Orientation.signs 60 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a19871857174207120519791877164706492436172b34287a14321402121307420712032107164706461424021213074203210706440217490946021303210402121303210) = box17156_4_gram27_run32 :=
  run_from_eq row17156Orientation.signs 32 28 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a19871857174207120519791877164706492436172b34287a14321402121307420712032107164706461424021213074203210706440217490946021303210402121303210 box17156_4_gram27_run0_eq (box17156_4_gram27_run32_eq)

def box17156_4_gram27 : Tree 12 := .close 60 0x82b5b2959285b2a4ba84b983928384a2a271827171a884a7859787959875859787958295b985987587a1712085979875706487a19871857174207120519791877164706492436172b34287a14321402121307420712032107164706461424021213074203210706440217490946021303210402121303210
private theorem box17156_4_gram27_checked : box17156_4_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram27_run (by decide +kernel)

def box17156_4_gram1 : Tree 12 := .split 5 0xa276a642a276a6422160 1 2 (76850031072314) box17156_4_gram2 box17156_4_gram27
private theorem box17156_4_gram1_checked : box17156_4_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram1_run box17156_4_gram1_left_eq box17156_4_gram1_right_eq box17156_4_gram2_checked box17156_4_gram27_checked

private def box17156_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram0_right.bind (run row17156Orientation.signs 13 0xa27661a4a672a276a672a276a672a276a672a276a672a276a641))).map Grid.toRows)
private def box17156_4_gram28_run0 : Option (Grid 12) := box17156_4_gram28_run0Rows.map Grid.ofRows
private theorem box17156_4_gram28_run0_eq : (box17156_4_gram0_right.bind (run row17156Orientation.signs 13 0xa27661a4a672a276a672a276a672a276a672a276a672a276a641)) = box17156_4_gram28_run0 := by decide +kernel

private theorem box17156_4_gram28_run : box17156_4_gram0_right.bind (run row17156Orientation.signs 13 0xa27661a4a672a276a672a276a672a276a672a276a672a276a641) = box17156_4_gram28_run0 :=
  box17156_4_gram28_run0_eq

private def box17156_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram28_run0 0 0 1 2 (78329576057873) false).map Grid.toRows)
private def box17156_4_gram28_left : Option (Grid 12) := box17156_4_gram28_leftRows.map Grid.ofRows
private theorem box17156_4_gram28_left_eq : splitChild? row17156Orientation.signs box17156_4_gram28_run0 0 0 1 2 (78329576057873) false = box17156_4_gram28_left := by decide +kernel

private def box17156_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram28_run0 0 0 1 2 (78329576057873) true).map Grid.toRows)
private def box17156_4_gram28_right : Option (Grid 12) := box17156_4_gram28_rightRows.map Grid.ofRows
private theorem box17156_4_gram28_right_eq : splitChild? row17156Orientation.signs box17156_4_gram28_run0 0 0 1 2 (78329576057873) true = box17156_4_gram28_right := by decide +kernel

private theorem box17156_4_gram29_run : box17156_4_gram28_left.bind (run row17156Orientation.signs 0 0x0) = box17156_4_gram28_left :=
  run_from_zero row17156Orientation.signs 0 box17156_4_gram28_left

private def box17156_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram28_left 0 0 1 6 (-70437158573201) false).map Grid.toRows)
private def box17156_4_gram29_left : Option (Grid 12) := box17156_4_gram29_leftRows.map Grid.ofRows
private theorem box17156_4_gram29_left_eq : splitChild? row17156Orientation.signs box17156_4_gram28_left 0 0 1 6 (-70437158573201) false = box17156_4_gram29_left := by decide +kernel

private def box17156_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram28_left 0 0 1 6 (-70437158573201) true).map Grid.toRows)
private def box17156_4_gram29_right : Option (Grid 12) := box17156_4_gram29_rightRows.map Grid.ofRows
private theorem box17156_4_gram29_right_eq : splitChild? row17156Orientation.signs box17156_4_gram28_left 0 0 1 6 (-70437158573201) true = box17156_4_gram29_right := by decide +kernel

private def box17156_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram29_left.bind (run row17156Orientation.signs 32 0x716440314321324074207062436140314321324063104361603163106341603140314321324043616341403143213240631070646031403143616341432174903240631060314031709463414321946032404031432143103241403143616310))).map Grid.toRows)
private def box17156_4_gram30_run0 : Option (Grid 12) := box17156_4_gram30_run0Rows.map Grid.ofRows
private theorem box17156_4_gram30_run0_eq : (box17156_4_gram29_left.bind (run row17156Orientation.signs 32 0x716440314321324074207062436140314321324063104361603163106341603140314321324043616341403143213240631070646031403143616341432174903240631060314031709463414321946032404031432143103241403143616310)) = box17156_4_gram30_run0 := by decide +kernel

private def box17156_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram30_run0.bind (run row17156Orientation.signs 16 0x7164403143213240742070624361403143213240631043616031631063416031))).map Grid.toRows)
private def box17156_4_gram30_run32 : Option (Grid 12) := box17156_4_gram30_run32Rows.map Grid.ofRows
private theorem box17156_4_gram30_run32_eq : (box17156_4_gram30_run0.bind (run row17156Orientation.signs 16 0x7164403143213240742070624361403143213240631043616031631063416031)) = box17156_4_gram30_run32 := by decide +kernel

private theorem box17156_4_gram30_run : box17156_4_gram29_left.bind (run row17156Orientation.signs 48 0x716440314321324074207062436140314321324063104361603163106341603140314321324043616341403143213240631070646031403143616341432174903240631060314031709463414321946032404031432143103241403143616310) = box17156_4_gram30_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0x716440314321324074207062436140314321324063104361603163106341603140314321324043616341403143213240631070646031403143616341432174903240631060314031709463414321946032404031432143103241403143616310 box17156_4_gram30_run0_eq (box17156_4_gram30_run32_eq)

private def box17156_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram30_run32 0 0 1 2 (48117257992891) false).map Grid.toRows)
private def box17156_4_gram30_left : Option (Grid 12) := box17156_4_gram30_leftRows.map Grid.ofRows
private theorem box17156_4_gram30_left_eq : splitChild? row17156Orientation.signs box17156_4_gram30_run32 0 0 1 2 (48117257992891) false = box17156_4_gram30_left := by decide +kernel

private def box17156_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_4_gram30_run32 0 0 1 2 (48117257992891) true).map Grid.toRows)
private def box17156_4_gram30_right : Option (Grid 12) := box17156_4_gram30_rightRows.map Grid.ofRows
private theorem box17156_4_gram30_right_eq : splitChild? row17156Orientation.signs box17156_4_gram30_run32 0 0 1 2 (48117257992891) true = box17156_4_gram30_right := by decide +kernel

private def box17156_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram30_left.bind (run row17156Orientation.signs 4 0x6341632143213240))).map Grid.toRows)
private def box17156_4_gram31_run0 : Option (Grid 12) := box17156_4_gram31_run0Rows.map Grid.ofRows
private theorem box17156_4_gram31_run0_eq : (box17156_4_gram30_left.bind (run row17156Orientation.signs 4 0x6341632143213240)) = box17156_4_gram31_run0 := by decide +kernel

private theorem box17156_4_gram31_run : box17156_4_gram30_left.bind (run row17156Orientation.signs 4 0x6341632143213240) = box17156_4_gram31_run0 :=
  box17156_4_gram31_run0_eq

def box17156_4_gram31 : Tree 12 := .close 4 0x6341632143213240
private theorem box17156_4_gram31_checked : box17156_4_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box17156_4_gram31_run (by decide +kernel)

private def box17156_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram30_right.bind (run row17156Orientation.signs 6 0x632132102176617271627120))).map Grid.toRows)
private def box17156_4_gram32_run0 : Option (Grid 12) := box17156_4_gram32_run0Rows.map Grid.ofRows
private theorem box17156_4_gram32_run0_eq : (box17156_4_gram30_right.bind (run row17156Orientation.signs 6 0x632132102176617271627120)) = box17156_4_gram32_run0 := by decide +kernel

private theorem box17156_4_gram32_run : box17156_4_gram30_right.bind (run row17156Orientation.signs 6 0x632132102176617271627120) = box17156_4_gram32_run0 :=
  box17156_4_gram32_run0_eq

def box17156_4_gram32 : Tree 12 := .close 6 0x632132102176617271627120
private theorem box17156_4_gram32_checked : box17156_4_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram32_run (by decide +kernel)

def box17156_4_gram30 : Tree 12 := .split 48 0x716440314321324074207062436140314321324063104361603163106341603140314321324043616341403143213240631070646031403143616341432174903240631060314031709463414321946032404031432143103241403143616310 1 2 (48117257992891) box17156_4_gram31 box17156_4_gram32
private theorem box17156_4_gram30_checked : box17156_4_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram30_run box17156_4_gram30_left_eq box17156_4_gram30_right_eq box17156_4_gram31_checked box17156_4_gram32_checked

private def box17156_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram29_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_4_gram33_run0 : Option (Grid 12) := box17156_4_gram33_run0Rows.map Grid.ofRows
private theorem box17156_4_gram33_run0_eq : (box17156_4_gram29_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_4_gram33_run0 := by decide +kernel

private theorem box17156_4_gram33_run : box17156_4_gram29_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_4_gram33_run0 :=
  box17156_4_gram33_run0_eq

def box17156_4_gram33 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_4_gram33_checked : box17156_4_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram33_run (by decide +kernel)

def box17156_4_gram29 : Tree 12 := .split 0 0x0 1 6 (-70437158573201) box17156_4_gram30 box17156_4_gram33
private theorem box17156_4_gram29_checked : box17156_4_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box17156_4_gram29_run box17156_4_gram29_left_eq box17156_4_gram29_right_eq box17156_4_gram30_checked box17156_4_gram33_checked

private def box17156_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram28_right.bind (run row17156Orientation.signs 32 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4a16471647064a671402194602130742071203210716470644321402121307420321061a47064a672823140217490946021303210a276a672a641402121303210))).map Grid.toRows)
private def box17156_4_gram34_run0 : Option (Grid 12) := box17156_4_gram34_run0Rows.map Grid.ofRows
private theorem box17156_4_gram34_run0_eq : (box17156_4_gram28_right.bind (run row17156Orientation.signs 32 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4a16471647064a671402194602130742071203210716470644321402121307420321061a47064a672823140217490946021303210a276a672a641402121303210)) = box17156_4_gram34_run0 := by decide +kernel

private def box17156_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram34_run0.bind (run row17156Orientation.signs 32 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4))).map Grid.toRows)
private def box17156_4_gram34_run32 : Option (Grid 12) := box17156_4_gram34_run32Rows.map Grid.ofRows
private theorem box17156_4_gram34_run32_eq : (box17156_4_gram34_run0.bind (run row17156Orientation.signs 32 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4)) = box17156_4_gram34_run32 := by decide +kernel

private def box17156_4_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_4_gram34_run32.bind (run row17156Orientation.signs 11 0x6287827682b58795b2959875b2a4869387a163919871))).map Grid.toRows)
private def box17156_4_gram34_run64 : Option (Grid 12) := box17156_4_gram34_run64Rows.map Grid.ofRows
private theorem box17156_4_gram34_run64_eq : (box17156_4_gram34_run32.bind (run row17156Orientation.signs 11 0x6287827682b58795b2959875b2a4869387a163919871)) = box17156_4_gram34_run64 := by decide +kernel

private theorem box17156_4_gram34_run : box17156_4_gram28_right.bind (run row17156Orientation.signs 75 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4a16471647064a671402194602130742071203210716470644321402121307420321061a47064a672823140217490946021303210a276a672a641402121303210) = box17156_4_gram34_run64 :=
  run_from_eq row17156Orientation.signs 32 43 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4a16471647064a671402194602130742071203210716470644321402121307420321061a47064a672823140217490946021303210a276a672a641402121303210 box17156_4_gram34_run0_eq (run_from_eq row17156Orientation.signs 32 11 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4 box17156_4_gram34_run32_eq (box17156_4_gram34_run64_eq))

def box17156_4_gram34 : Tree 12 := .close 75 0x6287827682b58795b2959875b2a4869387a1639198718671857192317120631051979187a27661a47164983287a182a1a671ba61a641a27661a4a1649164716470649243863282a1a671a641742071206310a27661a4a16471647064a671402194602130742071203210716470644321402121307420321061a47064a672823140217490946021303210a276a672a641402121303210
private theorem box17156_4_gram34_checked : box17156_4_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box17156_4_gram34_run (by decide +kernel)

def box17156_4_gram28 : Tree 12 := .split 13 0xa27661a4a672a276a672a276a672a276a672a276a672a276a641 1 2 (78329576057873) box17156_4_gram29 box17156_4_gram34
private theorem box17156_4_gram28_checked : box17156_4_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_4_gram28_run box17156_4_gram28_left_eq box17156_4_gram28_right_eq box17156_4_gram29_checked box17156_4_gram34_checked

def box17156_4_gram0 : Tree 12 := .split 3 0x735251422140 1 6 (-114066519206826) box17156_4_gram1 box17156_4_gram28
private theorem box17156_4_gram0_checked : box17156_4_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_4_start = true :=
  Tree.checkToFrom_split_eq box17156_4_gram0_run box17156_4_gram0_left_eq box17156_4_gram0_right_eq box17156_4_gram1_checked box17156_4_gram28_checked

def box17156_4 : CoherenceTree 12 := .box box17156_4_gram0

theorem box17156_4_checked : box17156_4.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17156_4_gram0)
    box17156_4_start_eq box17156_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
