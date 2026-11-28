module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17156_5_start : Option (Grid 12) := box17156_5_startRows.map Grid.ofRows
private theorem box17156_5_start_eq : (some (angleStart row17156Pattern row17156Cuts (205635062673177, 206004498580110))) = box17156_5_start := by decide +kernel

private def box17156_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_start.bind (run row17156Orientation.signs 2 0x73525142))).map Grid.toRows)
private def box17156_5_gram0_run0 : Option (Grid 12) := box17156_5_gram0_run0Rows.map Grid.ofRows
private theorem box17156_5_gram0_run0_eq : (box17156_5_start.bind (run row17156Orientation.signs 2 0x73525142)) = box17156_5_gram0_run0 := by decide +kernel

private theorem box17156_5_gram0_run : box17156_5_start.bind (run row17156Orientation.signs 2 0x73525142) = box17156_5_gram0_run0 :=
  box17156_5_gram0_run0_eq

private def box17156_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram0_run0 0 0 1 6 (-114756288986715) false).map Grid.toRows)
private def box17156_5_gram0_left : Option (Grid 12) := box17156_5_gram0_leftRows.map Grid.ofRows
private theorem box17156_5_gram0_left_eq : splitChild? row17156Orientation.signs box17156_5_gram0_run0 0 0 1 6 (-114756288986715) false = box17156_5_gram0_left := by decide +kernel

private def box17156_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram0_run0 0 0 1 6 (-114756288986715) true).map Grid.toRows)
private def box17156_5_gram0_right : Option (Grid 12) := box17156_5_gram0_rightRows.map Grid.ofRows
private theorem box17156_5_gram0_right_eq : splitChild? row17156Orientation.signs box17156_5_gram0_run0 0 0 1 6 (-114756288986715) true = box17156_5_gram0_right := by decide +kernel

private def box17156_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642))).map Grid.toRows)
private def box17156_5_gram1_run0 : Option (Grid 12) := box17156_5_gram1_run0Rows.map Grid.ofRows
private theorem box17156_5_gram1_run0_eq : (box17156_5_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642)) = box17156_5_gram1_run0 := by decide +kernel

private theorem box17156_5_gram1_run : box17156_5_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642) = box17156_5_gram1_run0 :=
  box17156_5_gram1_run0_eq

private def box17156_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram1_run0 0 0 1 2 (76916472481185) false).map Grid.toRows)
private def box17156_5_gram1_left : Option (Grid 12) := box17156_5_gram1_leftRows.map Grid.ofRows
private theorem box17156_5_gram1_left_eq : splitChild? row17156Orientation.signs box17156_5_gram1_run0 0 0 1 2 (76916472481185) false = box17156_5_gram1_left := by decide +kernel

private def box17156_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram1_run0 0 0 1 2 (76916472481185) true).map Grid.toRows)
private def box17156_5_gram1_right : Option (Grid 12) := box17156_5_gram1_rightRows.map Grid.ofRows
private theorem box17156_5_gram1_right_eq : splitChild? row17156Orientation.signs box17156_5_gram1_run0 0 0 1 2 (76916472481185) true = box17156_5_gram1_right := by decide +kernel

private theorem box17156_5_gram2_run : box17156_5_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram1_left

private def box17156_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram1_left 0 0 1 6 (-160380393783413) false).map Grid.toRows)
private def box17156_5_gram2_left : Option (Grid 12) := box17156_5_gram2_leftRows.map Grid.ofRows
private theorem box17156_5_gram2_left_eq : splitChild? row17156Orientation.signs box17156_5_gram1_left 0 0 1 6 (-160380393783413) false = box17156_5_gram2_left := by decide +kernel

private def box17156_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram1_left 0 0 1 6 (-160380393783413) true).map Grid.toRows)
private def box17156_5_gram2_right : Option (Grid 12) := box17156_5_gram2_rightRows.map Grid.ofRows
private theorem box17156_5_gram2_right_eq : splitChild? row17156Orientation.signs box17156_5_gram1_left 0 0 1 6 (-160380393783413) true = box17156_5_gram2_right := by decide +kernel

private def box17156_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_5_gram3_run0 : Option (Grid 12) := box17156_5_gram3_run0Rows.map Grid.ofRows
private theorem box17156_5_gram3_run0_eq : (box17156_5_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_5_gram3_run0 := by decide +kernel

private theorem box17156_5_gram3_run : box17156_5_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_5_gram3_run0 :=
  box17156_5_gram3_run0_eq

private def box17156_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram3_run0 0 0 1 2 (47502639469986) false).map Grid.toRows)
private def box17156_5_gram3_left : Option (Grid 12) := box17156_5_gram3_leftRows.map Grid.ofRows
private theorem box17156_5_gram3_left_eq : splitChild? row17156Orientation.signs box17156_5_gram3_run0 0 0 1 2 (47502639469986) false = box17156_5_gram3_left := by decide +kernel

private def box17156_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram3_run0 0 0 1 2 (47502639469986) true).map Grid.toRows)
private def box17156_5_gram3_right : Option (Grid 12) := box17156_5_gram3_rightRows.map Grid.ofRows
private theorem box17156_5_gram3_right_eq : splitChild? row17156Orientation.signs box17156_5_gram3_run0 0 0 1 2 (47502639469986) true = box17156_5_gram3_right := by decide +kernel

private theorem box17156_5_gram4_run : box17156_5_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram3_left

private def box17156_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram3_left 0 0 1 6 (-183192446181762) false).map Grid.toRows)
private def box17156_5_gram4_left : Option (Grid 12) := box17156_5_gram4_leftRows.map Grid.ofRows
private theorem box17156_5_gram4_left_eq : splitChild? row17156Orientation.signs box17156_5_gram3_left 0 0 1 6 (-183192446181762) false = box17156_5_gram4_left := by decide +kernel

private def box17156_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram3_left 0 0 1 6 (-183192446181762) true).map Grid.toRows)
private def box17156_5_gram4_right : Option (Grid 12) := box17156_5_gram4_rightRows.map Grid.ofRows
private theorem box17156_5_gram4_right_eq : splitChild? row17156Orientation.signs box17156_5_gram3_left 0 0 1 6 (-183192446181762) true = box17156_5_gram4_right := by decide +kernel

private def box17156_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_5_gram5_run0 : Option (Grid 12) := box17156_5_gram5_run0Rows.map Grid.ofRows
private theorem box17156_5_gram5_run0_eq : (box17156_5_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_5_gram5_run0 := by decide +kernel

private theorem box17156_5_gram5_run : box17156_5_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_5_gram5_run0 :=
  box17156_5_gram5_run0_eq

def box17156_5_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_5_gram5_checked : box17156_5_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram5_run (by decide +kernel)

private def box17156_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461))).map Grid.toRows)
private def box17156_5_gram6_run0 : Option (Grid 12) := box17156_5_gram6_run0Rows.map Grid.ofRows
private theorem box17156_5_gram6_run0_eq : (box17156_5_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461)) = box17156_5_gram6_run0 := by decide +kernel

private theorem box17156_5_gram6_run : box17156_5_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461) = box17156_5_gram6_run0 :=
  box17156_5_gram6_run0_eq

private def box17156_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram6_run0 0 0 1 2 (33243096853836) false).map Grid.toRows)
private def box17156_5_gram6_left : Option (Grid 12) := box17156_5_gram6_leftRows.map Grid.ofRows
private theorem box17156_5_gram6_left_eq : splitChild? row17156Orientation.signs box17156_5_gram6_run0 0 0 1 2 (33243096853836) false = box17156_5_gram6_left := by decide +kernel

private def box17156_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram6_run0 0 0 1 2 (33243096853836) true).map Grid.toRows)
private def box17156_5_gram6_right : Option (Grid 12) := box17156_5_gram6_rightRows.map Grid.ofRows
private theorem box17156_5_gram6_right_eq : splitChild? row17156Orientation.signs box17156_5_gram6_run0 0 0 1 2 (33243096853836) true = box17156_5_gram6_right := by decide +kernel

private def box17156_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram6_left.bind (run row17156Orientation.signs 5 0x71624031432182103210))).map Grid.toRows)
private def box17156_5_gram7_run0 : Option (Grid 12) := box17156_5_gram7_run0Rows.map Grid.ofRows
private theorem box17156_5_gram7_run0_eq : (box17156_5_gram6_left.bind (run row17156Orientation.signs 5 0x71624031432182103210)) = box17156_5_gram7_run0 := by decide +kernel

private theorem box17156_5_gram7_run : box17156_5_gram6_left.bind (run row17156Orientation.signs 5 0x71624031432182103210) = box17156_5_gram7_run0 :=
  box17156_5_gram7_run0_eq

private def box17156_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram7_run0 0 0 1 6 (-171786419982588) false).map Grid.toRows)
private def box17156_5_gram7_left : Option (Grid 12) := box17156_5_gram7_leftRows.map Grid.ofRows
private theorem box17156_5_gram7_left_eq : splitChild? row17156Orientation.signs box17156_5_gram7_run0 0 0 1 6 (-171786419982588) false = box17156_5_gram7_left := by decide +kernel

private def box17156_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram7_run0 0 0 1 6 (-171786419982588) true).map Grid.toRows)
private def box17156_5_gram7_right : Option (Grid 12) := box17156_5_gram7_rightRows.map Grid.ofRows
private theorem box17156_5_gram7_right_eq : splitChild? row17156Orientation.signs box17156_5_gram7_run0 0 0 1 6 (-171786419982588) true = box17156_5_gram7_right := by decide +kernel

private def box17156_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram7_left.bind (run row17156Orientation.signs 22 0xa281a2718251852182a75197918751877164a14287a1a27174217164a142a271749094607162706242616021))).map Grid.toRows)
private def box17156_5_gram8_run0 : Option (Grid 12) := box17156_5_gram8_run0Rows.map Grid.ofRows
private theorem box17156_5_gram8_run0_eq : (box17156_5_gram7_left.bind (run row17156Orientation.signs 22 0xa281a2718251852182a75197918751877164a14287a1a27174217164a142a271749094607162706242616021)) = box17156_5_gram8_run0 := by decide +kernel

private theorem box17156_5_gram8_run : box17156_5_gram7_left.bind (run row17156Orientation.signs 22 0xa281a2718251852182a75197918751877164a14287a1a27174217164a142a271749094607162706242616021) = box17156_5_gram8_run0 :=
  box17156_5_gram8_run0_eq

def box17156_5_gram8 : Tree 12 := .close 22 0xa281a2718251852182a75197918751877164a14287a1a27174217164a142a271749094607162706242616021
private theorem box17156_5_gram8_checked : box17156_5_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram8_run (by decide +kernel)

private def box17156_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3518282a1a27154215321b3a882a75197918751877164ba43a14287a1a2717421a3217164a142a271749671649461))).map Grid.toRows)
private def box17156_5_gram9_run0 : Option (Grid 12) := box17156_5_gram9_run0Rows.map Grid.ofRows
private theorem box17156_5_gram9_run0_eq : (box17156_5_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3518282a1a27154215321b3a882a75197918751877164ba43a14287a1a2717421a3217164a142a271749671649461)) = box17156_5_gram9_run0 := by decide +kernel

private theorem box17156_5_gram9_run : box17156_5_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3518282a1a27154215321b3a882a75197918751877164ba43a14287a1a2717421a3217164a142a271749671649461) = box17156_5_gram9_run0 :=
  box17156_5_gram9_run0_eq

def box17156_5_gram9 : Tree 12 := .close 25 0x215454b3518282a1a27154215321b3a882a75197918751877164ba43a14287a1a2717421a3217164a142a271749671649461
private theorem box17156_5_gram9_checked : box17156_5_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram9_run (by decide +kernel)

def box17156_5_gram7 : Tree 12 := .split 5 0x71624031432182103210 1 6 (-171786419982588) box17156_5_gram8 box17156_5_gram9
private theorem box17156_5_gram7_checked : box17156_5_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram7_run box17156_5_gram7_left_eq box17156_5_gram7_right_eq box17156_5_gram8_checked box17156_5_gram9_checked

private def box17156_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram6_right.bind (run row17156Orientation.signs 32 0x54b353b2b352b25154215321519791875187b1a6b2a47164b143a672ba3287a19871a2717421a321b3a8b2a47164ba43a342a1427432a271732173647164b243716263427432a321732143213210))).map Grid.toRows)
private def box17156_5_gram10_run0 : Option (Grid 12) := box17156_5_gram10_run0Rows.map Grid.ofRows
private theorem box17156_5_gram10_run0_eq : (box17156_5_gram6_right.bind (run row17156Orientation.signs 32 0x54b353b2b352b25154215321519791875187b1a6b2a47164b143a672ba3287a19871a2717421a321b3a8b2a47164ba43a342a1427432a271732173647164b243716263427432a321732143213210)) = box17156_5_gram10_run0 := by decide +kernel

private def box17156_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram10_run0.bind (run row17156Orientation.signs 7 0x54b353b2b352b251542153215197))).map Grid.toRows)
private def box17156_5_gram10_run32 : Option (Grid 12) := box17156_5_gram10_run32Rows.map Grid.ofRows
private theorem box17156_5_gram10_run32_eq : (box17156_5_gram10_run0.bind (run row17156Orientation.signs 7 0x54b353b2b352b251542153215197)) = box17156_5_gram10_run32 := by decide +kernel

private theorem box17156_5_gram10_run : box17156_5_gram6_right.bind (run row17156Orientation.signs 39 0x54b353b2b352b25154215321519791875187b1a6b2a47164b143a672ba3287a19871a2717421a321b3a8b2a47164ba43a342a1427432a271732173647164b243716263427432a321732143213210) = box17156_5_gram10_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x54b353b2b352b25154215321519791875187b1a6b2a47164b143a672ba3287a19871a2717421a321b3a8b2a47164ba43a342a1427432a271732173647164b243716263427432a321732143213210 box17156_5_gram10_run0_eq (box17156_5_gram10_run32_eq)

def box17156_5_gram10 : Tree 12 := .close 39 0x54b353b2b352b25154215321519791875187b1a6b2a47164b143a672ba3287a19871a2717421a321b3a8b2a47164ba43a342a1427432a271732173647164b243716263427432a321732143213210
private theorem box17156_5_gram10_checked : box17156_5_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram10_run (by decide +kernel)

def box17156_5_gram6 : Tree 12 := .split 4 0x7164749671629461 1 2 (33243096853836) box17156_5_gram7 box17156_5_gram10
private theorem box17156_5_gram6_checked : box17156_5_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram6_run box17156_5_gram6_left_eq box17156_5_gram6_right_eq box17156_5_gram7_checked box17156_5_gram10_checked

def box17156_5_gram4 : Tree 12 := .split 0 0x0 1 6 (-183192446181762) box17156_5_gram5 box17156_5_gram6
private theorem box17156_5_gram4_checked : box17156_5_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram4_run box17156_5_gram4_left_eq box17156_5_gram4_right_eq box17156_5_gram5_checked box17156_5_gram6_checked

private def box17156_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_5_gram11_run0 : Option (Grid 12) := box17156_5_gram11_run0Rows.map Grid.ofRows
private theorem box17156_5_gram11_run0_eq : (box17156_5_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_5_gram11_run0 := by decide +kernel

private theorem box17156_5_gram11_run : box17156_5_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_5_gram11_run0 :=
  box17156_5_gram11_run0_eq

def box17156_5_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_5_gram11_checked : box17156_5_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram11_run (by decide +kernel)

def box17156_5_gram3 : Tree 12 := .split 1 0x9160 1 2 (47502639469986) box17156_5_gram4 box17156_5_gram11
private theorem box17156_5_gram3_checked : box17156_5_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram3_run box17156_5_gram3_left_eq box17156_5_gram3_right_eq box17156_5_gram4_checked box17156_5_gram11_checked

private theorem box17156_5_gram12_run : box17156_5_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram2_right

private def box17156_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram2_right 0 0 1 2 (47950013359435) false).map Grid.toRows)
private def box17156_5_gram12_left : Option (Grid 12) := box17156_5_gram12_leftRows.map Grid.ofRows
private theorem box17156_5_gram12_left_eq : splitChild? row17156Orientation.signs box17156_5_gram2_right 0 0 1 2 (47950013359435) false = box17156_5_gram12_left := by decide +kernel

private def box17156_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram2_right 0 0 1 2 (47950013359435) true).map Grid.toRows)
private def box17156_5_gram12_right : Option (Grid 12) := box17156_5_gram12_rightRows.map Grid.ofRows
private theorem box17156_5_gram12_right_eq : splitChild? row17156Orientation.signs box17156_5_gram2_right 0 0 1 2 (47950013359435) true = box17156_5_gram12_right := by decide +kernel

private theorem box17156_5_gram13_run : box17156_5_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram12_left

private def box17156_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram12_left 0 0 1 6 (-137568341385064) false).map Grid.toRows)
private def box17156_5_gram13_left : Option (Grid 12) := box17156_5_gram13_leftRows.map Grid.ofRows
private theorem box17156_5_gram13_left_eq : splitChild? row17156Orientation.signs box17156_5_gram12_left 0 0 1 6 (-137568341385064) false = box17156_5_gram13_left := by decide +kernel

private def box17156_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram12_left 0 0 1 6 (-137568341385064) true).map Grid.toRows)
private def box17156_5_gram13_right : Option (Grid 12) := box17156_5_gram13_rightRows.map Grid.ofRows
private theorem box17156_5_gram13_right_eq : splitChild? row17156Orientation.signs box17156_5_gram12_left 0 0 1 6 (-137568341385064) true = box17156_5_gram13_right := by decide +kernel

private theorem box17156_5_gram14_run : box17156_5_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram13_left

private def box17156_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram13_left 0 0 1 2 (33466783798560) false).map Grid.toRows)
private def box17156_5_gram14_left : Option (Grid 12) := box17156_5_gram14_leftRows.map Grid.ofRows
private theorem box17156_5_gram14_left_eq : splitChild? row17156Orientation.signs box17156_5_gram13_left 0 0 1 2 (33466783798560) false = box17156_5_gram14_left := by decide +kernel

private def box17156_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram13_left 0 0 1 2 (33466783798560) true).map Grid.toRows)
private def box17156_5_gram14_right : Option (Grid 12) := box17156_5_gram14_rightRows.map Grid.ofRows
private theorem box17156_5_gram14_right_eq : splitChild? row17156Orientation.signs box17156_5_gram13_left 0 0 1 2 (33466783798560) true = box17156_5_gram14_right := by decide +kernel

private def box17156_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram14_left.bind (run row17156Orientation.signs 10 0x7164749691439460b24351324031432140213210))).map Grid.toRows)
private def box17156_5_gram15_run0 : Option (Grid 12) := box17156_5_gram15_run0Rows.map Grid.ofRows
private theorem box17156_5_gram15_run0_eq : (box17156_5_gram14_left.bind (run row17156Orientation.signs 10 0x7164749691439460b24351324031432140213210)) = box17156_5_gram15_run0 := by decide +kernel

private theorem box17156_5_gram15_run : box17156_5_gram14_left.bind (run row17156Orientation.signs 10 0x7164749691439460b24351324031432140213210) = box17156_5_gram15_run0 :=
  box17156_5_gram15_run0_eq

private def box17156_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram15_run0 0 0 1 6 (-148974367584239) false).map Grid.toRows)
private def box17156_5_gram15_left : Option (Grid 12) := box17156_5_gram15_leftRows.map Grid.ofRows
private theorem box17156_5_gram15_left_eq : splitChild? row17156Orientation.signs box17156_5_gram15_run0 0 0 1 6 (-148974367584239) false = box17156_5_gram15_left := by decide +kernel

private def box17156_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram15_run0 0 0 1 6 (-148974367584239) true).map Grid.toRows)
private def box17156_5_gram15_right : Option (Grid 12) := box17156_5_gram15_rightRows.map Grid.ofRows
private theorem box17156_5_gram15_right_eq : splitChild? row17156Orientation.signs box17156_5_gram15_run0 0 0 1 6 (-148974367584239) true = box17156_5_gram15_right := by decide +kernel

private def box17156_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram15_left.bind (run row17156Orientation.signs 18 0xa672a281a271a62182a782b5b2a4ba64a672a14287a1a6718571a2717162716474969461))).map Grid.toRows)
private def box17156_5_gram16_run0 : Option (Grid 12) := box17156_5_gram16_run0Rows.map Grid.ofRows
private theorem box17156_5_gram16_run0_eq : (box17156_5_gram15_left.bind (run row17156Orientation.signs 18 0xa672a281a271a62182a782b5b2a4ba64a672a14287a1a6718571a2717162716474969461)) = box17156_5_gram16_run0 := by decide +kernel

private theorem box17156_5_gram16_run : box17156_5_gram15_left.bind (run row17156Orientation.signs 18 0xa672a281a271a62182a782b5b2a4ba64a672a14287a1a6718571a2717162716474969461) = box17156_5_gram16_run0 :=
  box17156_5_gram16_run0_eq

def box17156_5_gram16 : Tree 12 := .close 18 0xa672a281a271a62182a782b5b2a4ba64a672a14287a1a6718571a2717162716474969461
private theorem box17156_5_gram16_checked : box17156_5_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram16_run (by decide +kernel)

private def box17156_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram15_right.bind (run row17156Orientation.signs 15 0xa672a281a271a62182a782b5b2a4a164ba43a34287a1a6718571a2717162))).map Grid.toRows)
private def box17156_5_gram17_run0 : Option (Grid 12) := box17156_5_gram17_run0Rows.map Grid.ofRows
private theorem box17156_5_gram17_run0_eq : (box17156_5_gram15_right.bind (run row17156Orientation.signs 15 0xa672a281a271a62182a782b5b2a4a164ba43a34287a1a6718571a2717162)) = box17156_5_gram17_run0 := by decide +kernel

private theorem box17156_5_gram17_run : box17156_5_gram15_right.bind (run row17156Orientation.signs 15 0xa672a281a271a62182a782b5b2a4a164ba43a34287a1a6718571a2717162) = box17156_5_gram17_run0 :=
  box17156_5_gram17_run0_eq

def box17156_5_gram17 : Tree 12 := .close 15 0xa672a281a271a62182a782b5b2a4a164ba43a34287a1a6718571a2717162
private theorem box17156_5_gram17_checked : box17156_5_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram17_run (by decide +kernel)

def box17156_5_gram15 : Tree 12 := .split 10 0x7164749691439460b24351324031432140213210 1 6 (-148974367584239) box17156_5_gram16 box17156_5_gram17
private theorem box17156_5_gram15_checked : box17156_5_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram15_run box17156_5_gram15_left_eq box17156_5_gram15_right_eq box17156_5_gram16_checked box17156_5_gram17_checked

private def box17156_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram14_right.bind (run row17156Orientation.signs 32 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a2717421a3217321716487a2a14282a1a2717421716482b3b2437362b3a873a874a6ba43a672a642a342a142a2717164749694607162514251326341432140213210))).map Grid.toRows)
private def box17156_5_gram18_run0 : Option (Grid 12) := box17156_5_gram18_run0Rows.map Grid.ofRows
private theorem box17156_5_gram18_run0_eq : (box17156_5_gram14_right.bind (run row17156Orientation.signs 32 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a2717421a3217321716487a2a14282a1a2717421716482b3b2437362b3a873a874a6ba43a672a642a342a142a2717164749694607162514251326341432140213210)) = box17156_5_gram18_run0 := by decide +kernel

private def box17156_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram18_run0.bind (run row17156Orientation.signs 23 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a271))).map Grid.toRows)
private def box17156_5_gram18_run32 : Option (Grid 12) := box17156_5_gram18_run32Rows.map Grid.ofRows
private theorem box17156_5_gram18_run32_eq : (box17156_5_gram18_run0.bind (run row17156Orientation.signs 23 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a271)) = box17156_5_gram18_run32 := by decide +kernel

private theorem box17156_5_gram18_run : box17156_5_gram14_right.bind (run row17156Orientation.signs 55 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a2717421a3217321716487a2a14282a1a2717421716482b3b2437362b3a873a874a6ba43a672a642a342a142a2717164749694607162514251326341432140213210) = box17156_5_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a2717421a3217321716487a2a14282a1a2717421716482b3b2437362b3a873a874a6ba43a672a642a342a142a2717164749694607162514251326341432140213210 box17156_5_gram18_run0_eq (box17156_5_gram18_run32_eq)

def box17156_5_gram18 : Tree 12 := .close 55 0x321032a821a882b5b2a4a142ba32a2718521a3217120b3a8519782b5b2a47164a342a142ba32703282a18571a2717421a3217321716487a2a14282a1a2717421716482b3b2437362b3a873a874a6ba43a672a642a342a142a2717164749694607162514251326341432140213210
private theorem box17156_5_gram18_checked : box17156_5_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram18_run (by decide +kernel)

def box17156_5_gram14 : Tree 12 := .split 0 0x0 1 2 (33466783798560) box17156_5_gram15 box17156_5_gram18
private theorem box17156_5_gram14_checked : box17156_5_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram14_run box17156_5_gram14_left_eq box17156_5_gram14_right_eq box17156_5_gram15_checked box17156_5_gram18_checked

private def box17156_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram13_right.bind (run row17156Orientation.signs 1 0x7164))).map Grid.toRows)
private def box17156_5_gram19_run0 : Option (Grid 12) := box17156_5_gram19_run0Rows.map Grid.ofRows
private theorem box17156_5_gram19_run0_eq : (box17156_5_gram13_right.bind (run row17156Orientation.signs 1 0x7164)) = box17156_5_gram19_run0 := by decide +kernel

private theorem box17156_5_gram19_run : box17156_5_gram13_right.bind (run row17156Orientation.signs 1 0x7164) = box17156_5_gram19_run0 :=
  box17156_5_gram19_run0_eq

private def box17156_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram19_run0 0 0 1 2 (33466783798560) false).map Grid.toRows)
private def box17156_5_gram19_left : Option (Grid 12) := box17156_5_gram19_leftRows.map Grid.ofRows
private theorem box17156_5_gram19_left_eq : splitChild? row17156Orientation.signs box17156_5_gram19_run0 0 0 1 2 (33466783798560) false = box17156_5_gram19_left := by decide +kernel

private def box17156_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram19_run0 0 0 1 2 (33466783798560) true).map Grid.toRows)
private def box17156_5_gram19_right : Option (Grid 12) := box17156_5_gram19_rightRows.map Grid.ofRows
private theorem box17156_5_gram19_right_eq : splitChild? row17156Orientation.signs box17156_5_gram19_run0 0 0 1 2 (33466783798560) true = box17156_5_gram19_right := by decide +kernel

private def box17156_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram19_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162))).map Grid.toRows)
private def box17156_5_gram20_run0 : Option (Grid 12) := box17156_5_gram20_run0Rows.map Grid.ofRows
private theorem box17156_5_gram20_run0_eq : (box17156_5_gram19_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162)) = box17156_5_gram20_run0 := by decide +kernel

private theorem box17156_5_gram20_run : box17156_5_gram19_left.bind (run row17156Orientation.signs 5 0x62a7a621a276a6717162) = box17156_5_gram20_run0 :=
  box17156_5_gram20_run0_eq

def box17156_5_gram20 : Tree 12 := .close 5 0x62a7a621a276a6717162
private theorem box17156_5_gram20_checked : box17156_5_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram20_run (by decide +kernel)

private def box17156_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram19_right.bind (run row17156Orientation.signs 28 0x218782b5b2a487a18571a271ba6171205197a6727162a1427032a27171207164709342639163b24373626321749094606341432140213210))).map Grid.toRows)
private def box17156_5_gram21_run0 : Option (Grid 12) := box17156_5_gram21_run0Rows.map Grid.ofRows
private theorem box17156_5_gram21_run0_eq : (box17156_5_gram19_right.bind (run row17156Orientation.signs 28 0x218782b5b2a487a18571a271ba6171205197a6727162a1427032a27171207164709342639163b24373626321749094606341432140213210)) = box17156_5_gram21_run0 := by decide +kernel

private theorem box17156_5_gram21_run : box17156_5_gram19_right.bind (run row17156Orientation.signs 28 0x218782b5b2a487a18571a271ba6171205197a6727162a1427032a27171207164709342639163b24373626321749094606341432140213210) = box17156_5_gram21_run0 :=
  box17156_5_gram21_run0_eq

def box17156_5_gram21 : Tree 12 := .close 28 0x218782b5b2a487a18571a271ba6171205197a6727162a1427032a27171207164709342639163b24373626321749094606341432140213210
private theorem box17156_5_gram21_checked : box17156_5_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram21_run (by decide +kernel)

def box17156_5_gram19 : Tree 12 := .split 1 0x7164 1 2 (33466783798560) box17156_5_gram20 box17156_5_gram21
private theorem box17156_5_gram19_checked : box17156_5_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram19_run box17156_5_gram19_left_eq box17156_5_gram19_right_eq box17156_5_gram20_checked box17156_5_gram21_checked

def box17156_5_gram13 : Tree 12 := .split 0 0x0 1 6 (-137568341385064) box17156_5_gram14 box17156_5_gram19
private theorem box17156_5_gram13_checked : box17156_5_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram13_run box17156_5_gram13_left_eq box17156_5_gram13_right_eq box17156_5_gram14_checked box17156_5_gram19_checked

private def box17156_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram12_right.bind (run row17156Orientation.signs 4 0x7496709494604021))).map Grid.toRows)
private def box17156_5_gram22_run0 : Option (Grid 12) := box17156_5_gram22_run0Rows.map Grid.ofRows
private theorem box17156_5_gram22_run0_eq : (box17156_5_gram12_right.bind (run row17156Orientation.signs 4 0x7496709494604021)) = box17156_5_gram22_run0 := by decide +kernel

private theorem box17156_5_gram22_run : box17156_5_gram12_right.bind (run row17156Orientation.signs 4 0x7496709494604021) = box17156_5_gram22_run0 :=
  box17156_5_gram22_run0_eq

private def box17156_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram22_run0 0 0 1 6 (-137568341385064) false).map Grid.toRows)
private def box17156_5_gram22_left : Option (Grid 12) := box17156_5_gram22_leftRows.map Grid.ofRows
private theorem box17156_5_gram22_left_eq : splitChild? row17156Orientation.signs box17156_5_gram22_run0 0 0 1 6 (-137568341385064) false = box17156_5_gram22_left := by decide +kernel

private def box17156_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram22_run0 0 0 1 6 (-137568341385064) true).map Grid.toRows)
private def box17156_5_gram22_right : Option (Grid 12) := box17156_5_gram22_rightRows.map Grid.ofRows
private theorem box17156_5_gram22_right_eq : splitChild? row17156Orientation.signs box17156_5_gram22_run0 0 0 1 6 (-137568341385064) true = box17156_5_gram22_right := by decide +kernel

private def box17156_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram22_left.bind (run row17156Orientation.signs 2 0x71647162))).map Grid.toRows)
private def box17156_5_gram23_run0 : Option (Grid 12) := box17156_5_gram23_run0Rows.map Grid.ofRows
private theorem box17156_5_gram23_run0_eq : (box17156_5_gram22_left.bind (run row17156Orientation.signs 2 0x71647162)) = box17156_5_gram23_run0 := by decide +kernel

private theorem box17156_5_gram23_run : box17156_5_gram22_left.bind (run row17156Orientation.signs 2 0x71647162) = box17156_5_gram23_run0 :=
  box17156_5_gram23_run0_eq

private def box17156_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram23_run0 0 0 1 2 (62433242920310) false).map Grid.toRows)
private def box17156_5_gram23_left : Option (Grid 12) := box17156_5_gram23_leftRows.map Grid.ofRows
private theorem box17156_5_gram23_left_eq : splitChild? row17156Orientation.signs box17156_5_gram23_run0 0 0 1 2 (62433242920310) false = box17156_5_gram23_left := by decide +kernel

private def box17156_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram23_run0 0 0 1 2 (62433242920310) true).map Grid.toRows)
private def box17156_5_gram23_right : Option (Grid 12) := box17156_5_gram23_rightRows.map Grid.ofRows
private theorem box17156_5_gram23_right_eq : splitChild? row17156Orientation.signs box17156_5_gram23_run0 0 0 1 2 (62433242920310) true = box17156_5_gram23_right := by decide +kernel

private def box17156_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram23_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a342ba328571a2717120b3a8519791877164a342ba32703287a1a2717421a321732174909460b3a873a8b2a47164ba43b2437162a3427432a2714321402173203210))).map Grid.toRows)
private def box17156_5_gram24_run0 : Option (Grid 12) := box17156_5_gram24_run0Rows.map Grid.ofRows
private theorem box17156_5_gram24_run0_eq : (box17156_5_gram23_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a342ba328571a2717120b3a8519791877164a342ba32703287a1a2717421a321732174909460b3a873a8b2a47164ba43b2437162a3427432a2714321402173203210)) = box17156_5_gram24_run0 := by decide +kernel

private def box17156_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram24_run0.bind (run row17156Orientation.signs 5 0x312032a882b5b2a4a342))).map Grid.toRows)
private def box17156_5_gram24_run32 : Option (Grid 12) := box17156_5_gram24_run32Rows.map Grid.ofRows
private theorem box17156_5_gram24_run32_eq : (box17156_5_gram24_run0.bind (run row17156Orientation.signs 5 0x312032a882b5b2a4a342)) = box17156_5_gram24_run32 := by decide +kernel

private theorem box17156_5_gram24_run : box17156_5_gram23_left.bind (run row17156Orientation.signs 37 0x312032a882b5b2a4a342ba328571a2717120b3a8519791877164a342ba32703287a1a2717421a321732174909460b3a873a8b2a47164ba43b2437162a3427432a2714321402173203210) = box17156_5_gram24_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0x312032a882b5b2a4a342ba328571a2717120b3a8519791877164a342ba32703287a1a2717421a321732174909460b3a873a8b2a47164ba43b2437162a3427432a2714321402173203210 box17156_5_gram24_run0_eq (box17156_5_gram24_run32_eq)

def box17156_5_gram24 : Tree 12 := .close 37 0x312032a882b5b2a4a342ba328571a2717120b3a8519791877164a342ba32703287a1a2717421a321732174909460b3a873a8b2a47164ba43b2437162a3427432a2714321402173203210
private theorem box17156_5_gram24_checked : box17156_5_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram24_run (by decide +kernel)

private def box17156_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram23_right.bind (run row17156Orientation.signs 21 0x42b5b2a4ba32a2715421a321b3a85197918751877164ba43a342743287a1a2717321b243716243213210))).map Grid.toRows)
private def box17156_5_gram25_run0 : Option (Grid 12) := box17156_5_gram25_run0Rows.map Grid.ofRows
private theorem box17156_5_gram25_run0_eq : (box17156_5_gram23_right.bind (run row17156Orientation.signs 21 0x42b5b2a4ba32a2715421a321b3a85197918751877164ba43a342743287a1a2717321b243716243213210)) = box17156_5_gram25_run0 := by decide +kernel

private theorem box17156_5_gram25_run : box17156_5_gram23_right.bind (run row17156Orientation.signs 21 0x42b5b2a4ba32a2715421a321b3a85197918751877164ba43a342743287a1a2717321b243716243213210) = box17156_5_gram25_run0 :=
  box17156_5_gram25_run0_eq

def box17156_5_gram25 : Tree 12 := .close 21 0x42b5b2a4ba32a2715421a321b3a85197918751877164ba43a342743287a1a2717321b243716243213210
private theorem box17156_5_gram25_checked : box17156_5_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram25_run (by decide +kernel)

def box17156_5_gram23 : Tree 12 := .split 2 0x71647162 1 2 (62433242920310) box17156_5_gram24 box17156_5_gram25
private theorem box17156_5_gram23_checked : box17156_5_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram23_run box17156_5_gram23_left_eq box17156_5_gram23_right_eq box17156_5_gram24_checked box17156_5_gram25_checked

private def box17156_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram22_right.bind (run row17156Orientation.signs 3 0xa2767164a641))).map Grid.toRows)
private def box17156_5_gram26_run0 : Option (Grid 12) := box17156_5_gram26_run0Rows.map Grid.ofRows
private theorem box17156_5_gram26_run0_eq : (box17156_5_gram22_right.bind (run row17156Orientation.signs 3 0xa2767164a641)) = box17156_5_gram26_run0 := by decide +kernel

private theorem box17156_5_gram26_run : box17156_5_gram22_right.bind (run row17156Orientation.signs 3 0xa2767164a641) = box17156_5_gram26_run0 :=
  box17156_5_gram26_run0_eq

private def box17156_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram26_run0 0 0 1 2 (62433242920310) false).map Grid.toRows)
private def box17156_5_gram26_left : Option (Grid 12) := box17156_5_gram26_leftRows.map Grid.ofRows
private theorem box17156_5_gram26_left_eq : splitChild? row17156Orientation.signs box17156_5_gram26_run0 0 0 1 2 (62433242920310) false = box17156_5_gram26_left := by decide +kernel

private def box17156_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram26_run0 0 0 1 2 (62433242920310) true).map Grid.toRows)
private def box17156_5_gram26_right : Option (Grid 12) := box17156_5_gram26_rightRows.map Grid.ofRows
private theorem box17156_5_gram26_right_eq : splitChild? row17156Orientation.signs box17156_5_gram26_run0 0 0 1 2 (62433242920310) true = box17156_5_gram26_right := by decide +kernel

private def box17156_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram26_left.bind (run row17156Orientation.signs 29 0x21a882b5b2a4a142ba328571a2717120b3a87162703287a1a32173217120736471647064ba43b243a3425132a271634174214321402171203210))).map Grid.toRows)
private def box17156_5_gram27_run0 : Option (Grid 12) := box17156_5_gram27_run0Rows.map Grid.ofRows
private theorem box17156_5_gram27_run0_eq : (box17156_5_gram26_left.bind (run row17156Orientation.signs 29 0x21a882b5b2a4a142ba328571a2717120b3a87162703287a1a32173217120736471647064ba43b243a3425132a271634174214321402171203210)) = box17156_5_gram27_run0 := by decide +kernel

private theorem box17156_5_gram27_run : box17156_5_gram26_left.bind (run row17156Orientation.signs 29 0x21a882b5b2a4a142ba328571a2717120b3a87162703287a1a32173217120736471647064ba43b243a3425132a271634174214321402171203210) = box17156_5_gram27_run0 :=
  box17156_5_gram27_run0_eq

def box17156_5_gram27 : Tree 12 := .close 29 0x21a882b5b2a4a142ba328571a2717120b3a87162703287a1a32173217120736471647064ba43b243a3425132a271634174214321402171203210
private theorem box17156_5_gram27_checked : box17156_5_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram27_run (by decide +kernel)

private def box17156_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram26_right.bind (run row17156Orientation.signs 23 0x32a882b5b2a4a3428571a271ba61519791877164a67287a1a2717420712071647064b24374324321402173203210))).map Grid.toRows)
private def box17156_5_gram28_run0 : Option (Grid 12) := box17156_5_gram28_run0Rows.map Grid.ofRows
private theorem box17156_5_gram28_run0_eq : (box17156_5_gram26_right.bind (run row17156Orientation.signs 23 0x32a882b5b2a4a3428571a271ba61519791877164a67287a1a2717420712071647064b24374324321402173203210)) = box17156_5_gram28_run0 := by decide +kernel

private theorem box17156_5_gram28_run : box17156_5_gram26_right.bind (run row17156Orientation.signs 23 0x32a882b5b2a4a3428571a271ba61519791877164a67287a1a2717420712071647064b24374324321402173203210) = box17156_5_gram28_run0 :=
  box17156_5_gram28_run0_eq

def box17156_5_gram28 : Tree 12 := .close 23 0x32a882b5b2a4a3428571a271ba61519791877164a67287a1a2717420712071647064b24374324321402173203210
private theorem box17156_5_gram28_checked : box17156_5_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram28_run (by decide +kernel)

def box17156_5_gram26 : Tree 12 := .split 3 0xa2767164a641 1 2 (62433242920310) box17156_5_gram27 box17156_5_gram28
private theorem box17156_5_gram26_checked : box17156_5_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram26_run box17156_5_gram26_left_eq box17156_5_gram26_right_eq box17156_5_gram27_checked box17156_5_gram28_checked

def box17156_5_gram22 : Tree 12 := .split 4 0x7496709494604021 1 6 (-137568341385064) box17156_5_gram23 box17156_5_gram26
private theorem box17156_5_gram22_checked : box17156_5_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram22_run box17156_5_gram22_left_eq box17156_5_gram22_right_eq box17156_5_gram23_checked box17156_5_gram26_checked

def box17156_5_gram12 : Tree 12 := .split 0 0x0 1 2 (47950013359435) box17156_5_gram13 box17156_5_gram22
private theorem box17156_5_gram12_checked : box17156_5_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram12_run box17156_5_gram12_left_eq box17156_5_gram12_right_eq box17156_5_gram13_checked box17156_5_gram22_checked

def box17156_5_gram2 : Tree 12 := .split 0 0x0 1 6 (-160380393783413) box17156_5_gram3 box17156_5_gram12
private theorem box17156_5_gram2_checked : box17156_5_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram2_run box17156_5_gram2_left_eq box17156_5_gram2_right_eq box17156_5_gram3_checked box17156_5_gram12_checked

private def box17156_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram1_right.bind (run row17156Orientation.signs 32 0x716470646172742071207164706461727420716470646172213074207120321071647064617240212130742032107164706461724021213074207120321071647064742070644021213074203210706440217490946021303210709440219460213032106142402121303210))).map Grid.toRows)
private def box17156_5_gram29_run0 : Option (Grid 12) := box17156_5_gram29_run0Rows.map Grid.ofRows
private theorem box17156_5_gram29_run0_eq : (box17156_5_gram1_right.bind (run row17156Orientation.signs 32 0x716470646172742071207164706461727420716470646172213074207120321071647064617240212130742032107164706461724021213074207120321071647064742070644021213074203210706440217490946021303210709440219460213032106142402121303210)) = box17156_5_gram29_run0 := by decide +kernel

private def box17156_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram29_run0.bind (run row17156Orientation.signs 22 0x7164706461727420712071647064617274207164706461722130742071203210716470646172402121307420))).map Grid.toRows)
private def box17156_5_gram29_run32 : Option (Grid 12) := box17156_5_gram29_run32Rows.map Grid.ofRows
private theorem box17156_5_gram29_run32_eq : (box17156_5_gram29_run0.bind (run row17156Orientation.signs 22 0x7164706461727420712071647064617274207164706461722130742071203210716470646172402121307420)) = box17156_5_gram29_run32 := by decide +kernel

private theorem box17156_5_gram29_run : box17156_5_gram1_right.bind (run row17156Orientation.signs 54 0x716470646172742071207164706461727420716470646172213074207120321071647064617240212130742032107164706461724021213074207120321071647064742070644021213074203210706440217490946021303210709440219460213032106142402121303210) = box17156_5_gram29_run32 :=
  run_from_eq row17156Orientation.signs 32 22 0x716470646172742071207164706461727420716470646172213074207120321071647064617240212130742032107164706461724021213074207120321071647064742070644021213074203210706440217490946021303210709440219460213032106142402121303210 box17156_5_gram29_run0_eq (box17156_5_gram29_run32_eq)

private def box17156_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram29_run32 0 0 1 6 (-145136182127982) false).map Grid.toRows)
private def box17156_5_gram29_left : Option (Grid 12) := box17156_5_gram29_leftRows.map Grid.ofRows
private theorem box17156_5_gram29_left_eq : splitChild? row17156Orientation.signs box17156_5_gram29_run32 0 0 1 6 (-145136182127982) false = box17156_5_gram29_left := by decide +kernel

private def box17156_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram29_run32 0 0 1 6 (-145136182127982) true).map Grid.toRows)
private def box17156_5_gram29_right : Option (Grid 12) := box17156_5_gram29_rightRows.map Grid.ofRows
private theorem box17156_5_gram29_right_eq : splitChild? row17156Orientation.signs box17156_5_gram29_run32 0 0 1 6 (-145136182127982) true = box17156_5_gram29_right := by decide +kernel

private def box17156_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram29_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_5_gram30_run0 : Option (Grid 12) := box17156_5_gram30_run0Rows.map Grid.ofRows
private theorem box17156_5_gram30_run0_eq : (box17156_5_gram29_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_5_gram30_run0 := by decide +kernel

private theorem box17156_5_gram30_run : box17156_5_gram29_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_5_gram30_run0 :=
  box17156_5_gram30_run0_eq

def box17156_5_gram30 : Tree 12 := .close 1 0x6021
private theorem box17156_5_gram30_checked : box17156_5_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram30_run (by decide +kernel)

private def box17156_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram29_right.bind (run row17156Orientation.signs 32 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a687959875ba6471647064a67287a1a27174208597a28787959875827171208597987582757164706487a19871857174207120519791877164706487a174207120))).map Grid.toRows)
private def box17156_5_gram31_run0 : Option (Grid 12) := box17156_5_gram31_run0Rows.map Grid.ofRows
private theorem box17156_5_gram31_run0_eq : (box17156_5_gram29_right.bind (run row17156Orientation.signs 32 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a687959875ba6471647064a67287a1a27174208597a28787959875827171208597987582757164706487a19871857174207120519791877164706487a174207120)) = box17156_5_gram31_run0 := by decide +kernel

private def box17156_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram31_run0.bind (run row17156Orientation.signs 16 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a6))).map Grid.toRows)
private def box17156_5_gram31_run32 : Option (Grid 12) := box17156_5_gram31_run32Rows.map Grid.ofRows
private theorem box17156_5_gram31_run32_eq : (box17156_5_gram31_run0.bind (run row17156Orientation.signs 16 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a6)) = box17156_5_gram31_run32 := by decide +kernel

private theorem box17156_5_gram31_run : box17156_5_gram29_right.bind (run row17156Orientation.signs 48 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a687959875ba6471647064a67287a1a27174208597a28787959875827171208597987582757164706487a19871857174207120519791877164706487a174207120) = box17156_5_gram31_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a687959875ba6471647064a67287a1a27174208597a28787959875827171208597987582757164706487a19871857174207120519791877164706487a174207120 box17156_5_gram31_run0_eq (box17156_5_gram31_run32_eq)

def box17156_5_gram31 : Tree 12 := .close 48 0xa152a571a5b851a751878795987587a1a571ba617120a5b8859751979187b1a687959875ba6471647064a67287a1a27174208597a28787959875827171208597987582757164706487a19871857174207120519791877164706487a174207120
private theorem box17156_5_gram31_checked : box17156_5_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram31_run (by decide +kernel)

def box17156_5_gram29 : Tree 12 := .split 54 0x716470646172742071207164706461727420716470646172213074207120321071647064617240212130742032107164706461724021213074207120321071647064742070644021213074203210706440217490946021303210709440219460213032106142402121303210 1 6 (-145136182127982) box17156_5_gram30 box17156_5_gram31
private theorem box17156_5_gram29_checked : box17156_5_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram29_run box17156_5_gram29_left_eq box17156_5_gram29_right_eq box17156_5_gram30_checked box17156_5_gram31_checked

def box17156_5_gram1 : Tree 12 := .split 4 0xa276a642a276a642 1 2 (76916472481185) box17156_5_gram2 box17156_5_gram29
private theorem box17156_5_gram1_checked : box17156_5_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram1_run box17156_5_gram1_left_eq box17156_5_gram1_right_eq box17156_5_gram2_checked box17156_5_gram29_checked

private theorem box17156_5_gram32_run : box17156_5_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_5_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_5_gram0_right

private def box17156_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram0_right 0 0 1 2 (78765876776121) false).map Grid.toRows)
private def box17156_5_gram32_left : Option (Grid 12) := box17156_5_gram32_leftRows.map Grid.ofRows
private theorem box17156_5_gram32_left_eq : splitChild? row17156Orientation.signs box17156_5_gram0_right 0 0 1 2 (78765876776121) false = box17156_5_gram32_left := by decide +kernel

private def box17156_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram0_right 0 0 1 2 (78765876776121) true).map Grid.toRows)
private def box17156_5_gram32_right : Option (Grid 12) := box17156_5_gram32_rightRows.map Grid.ofRows
private theorem box17156_5_gram32_right_eq : splitChild? row17156Orientation.signs box17156_5_gram0_right 0 0 1 2 (78765876776121) true = box17156_5_gram32_right := by decide +kernel

private def box17156_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram32_left.bind (run row17156Orientation.signs 10 0xa672a276a672a276a6724310a276a64140213210))).map Grid.toRows)
private def box17156_5_gram33_run0 : Option (Grid 12) := box17156_5_gram33_run0Rows.map Grid.ofRows
private theorem box17156_5_gram33_run0_eq : (box17156_5_gram32_left.bind (run row17156Orientation.signs 10 0xa672a276a672a276a6724310a276a64140213210)) = box17156_5_gram33_run0 := by decide +kernel

private theorem box17156_5_gram33_run : box17156_5_gram32_left.bind (run row17156Orientation.signs 10 0xa672a276a672a276a6724310a276a64140213210) = box17156_5_gram33_run0 :=
  box17156_5_gram33_run0_eq

private def box17156_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram33_run0 0 0 1 6 (-70206859815060) false).map Grid.toRows)
private def box17156_5_gram33_left : Option (Grid 12) := box17156_5_gram33_leftRows.map Grid.ofRows
private theorem box17156_5_gram33_left_eq : splitChild? row17156Orientation.signs box17156_5_gram33_run0 0 0 1 6 (-70206859815060) false = box17156_5_gram33_left := by decide +kernel

private def box17156_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram33_run0 0 0 1 6 (-70206859815060) true).map Grid.toRows)
private def box17156_5_gram33_right : Option (Grid 12) := box17156_5_gram33_rightRows.map Grid.ofRows
private theorem box17156_5_gram33_right_eq : splitChild? row17156Orientation.signs box17156_5_gram33_run0 0 0 1 6 (-70206859815060) true = box17156_5_gram33_right := by decide +kernel

private def box17156_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram33_left.bind (run row17156Orientation.signs 10 0x7496946032407164403143214310403143616310))).map Grid.toRows)
private def box17156_5_gram34_run0 : Option (Grid 12) := box17156_5_gram34_run0Rows.map Grid.ofRows
private theorem box17156_5_gram34_run0_eq : (box17156_5_gram33_left.bind (run row17156Orientation.signs 10 0x7496946032407164403143214310403143616310)) = box17156_5_gram34_run0 := by decide +kernel

private theorem box17156_5_gram34_run : box17156_5_gram33_left.bind (run row17156Orientation.signs 10 0x7496946032407164403143214310403143616310) = box17156_5_gram34_run0 :=
  box17156_5_gram34_run0_eq

private def box17156_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram34_run0 0 0 1 2 (48874715506903) false).map Grid.toRows)
private def box17156_5_gram34_left : Option (Grid 12) := box17156_5_gram34_leftRows.map Grid.ofRows
private theorem box17156_5_gram34_left_eq : splitChild? row17156Orientation.signs box17156_5_gram34_run0 0 0 1 2 (48874715506903) false = box17156_5_gram34_left := by decide +kernel

private def box17156_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram34_run0 0 0 1 2 (48874715506903) true).map Grid.toRows)
private def box17156_5_gram34_right : Option (Grid 12) := box17156_5_gram34_rightRows.map Grid.ofRows
private theorem box17156_5_gram34_right_eq : splitChild? row17156Orientation.signs box17156_5_gram34_run0 0 0 1 2 (48874715506903) true = box17156_5_gram34_right := by decide +kernel

private def box17156_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram34_left.bind (run row17156Orientation.signs 11 0x21732163736271627352613232616341324143217120))).map Grid.toRows)
private def box17156_5_gram35_run0 : Option (Grid 12) := box17156_5_gram35_run0Rows.map Grid.ofRows
private theorem box17156_5_gram35_run0_eq : (box17156_5_gram34_left.bind (run row17156Orientation.signs 11 0x21732163736271627352613232616341324143217120)) = box17156_5_gram35_run0 := by decide +kernel

private theorem box17156_5_gram35_run : box17156_5_gram34_left.bind (run row17156Orientation.signs 11 0x21732163736271627352613232616341324143217120) = box17156_5_gram35_run0 :=
  box17156_5_gram35_run0_eq

def box17156_5_gram35 : Tree 12 := .close 11 0x21732163736271627352613232616341324143217120
private theorem box17156_5_gram35_checked : box17156_5_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram34_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram35_run (by decide +kernel)

private def box17156_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram34_right.bind (run row17156Orientation.signs 32 0xa152a571a271a5b85197918751877186a164869387a186a19871a6718571712086a751979163a672a572703287a1a271ba617120716470647362743270947364736251326341403143213210))).map Grid.toRows)
private def box17156_5_gram36_run0 : Option (Grid 12) := box17156_5_gram36_run0Rows.map Grid.ofRows
private theorem box17156_5_gram36_run0_eq : (box17156_5_gram34_right.bind (run row17156Orientation.signs 32 0xa152a571a271a5b85197918751877186a164869387a186a19871a6718571712086a751979163a672a572703287a1a271ba617120716470647362743270947364736251326341403143213210)) = box17156_5_gram36_run0 := by decide +kernel

private def box17156_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram36_run0.bind (run row17156Orientation.signs 6 0xa152a571a271a5b851979187))).map Grid.toRows)
private def box17156_5_gram36_run32 : Option (Grid 12) := box17156_5_gram36_run32Rows.map Grid.ofRows
private theorem box17156_5_gram36_run32_eq : (box17156_5_gram36_run0.bind (run row17156Orientation.signs 6 0xa152a571a271a5b851979187)) = box17156_5_gram36_run32 := by decide +kernel

private theorem box17156_5_gram36_run : box17156_5_gram34_right.bind (run row17156Orientation.signs 38 0xa152a571a271a5b85197918751877186a164869387a186a19871a6718571712086a751979163a672a572703287a1a271ba617120716470647362743270947364736251326341403143213210) = box17156_5_gram36_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0xa152a571a271a5b85197918751877186a164869387a186a19871a6718571712086a751979163a672a572703287a1a271ba617120716470647362743270947364736251326341403143213210 box17156_5_gram36_run0_eq (box17156_5_gram36_run32_eq)

def box17156_5_gram36 : Tree 12 := .close 38 0xa152a571a271a5b85197918751877186a164869387a186a19871a6718571712086a751979163a672a572703287a1a271ba617120716470647362743270947364736251326341403143213210
private theorem box17156_5_gram36_checked : box17156_5_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram36_run (by decide +kernel)

def box17156_5_gram34 : Tree 12 := .split 10 0x7496946032407164403143214310403143616310 1 2 (48874715506903) box17156_5_gram35 box17156_5_gram36
private theorem box17156_5_gram34_checked : box17156_5_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram33_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram34_run box17156_5_gram34_left_eq box17156_5_gram34_right_eq box17156_5_gram35_checked box17156_5_gram36_checked

private def box17156_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram33_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_5_gram37_run0 : Option (Grid 12) := box17156_5_gram37_run0Rows.map Grid.ofRows
private theorem box17156_5_gram37_run0_eq : (box17156_5_gram33_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_5_gram37_run0 := by decide +kernel

private theorem box17156_5_gram37_run : box17156_5_gram33_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_5_gram37_run0 :=
  box17156_5_gram37_run0_eq

def box17156_5_gram37 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_5_gram37_checked : box17156_5_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram37_run (by decide +kernel)

def box17156_5_gram33 : Tree 12 := .split 10 0xa672a276a672a276a6724310a276a64140213210 1 6 (-70206859815060) box17156_5_gram34 box17156_5_gram37
private theorem box17156_5_gram33_checked : box17156_5_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box17156_5_gram33_run box17156_5_gram33_left_eq box17156_5_gram33_right_eq box17156_5_gram34_checked box17156_5_gram37_checked

private def box17156_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram32_right.bind (run row17156Orientation.signs 20 0x70646341432140212130742032107064402121303210749094602130321040212130321021303210))).map Grid.toRows)
private def box17156_5_gram38_run0 : Option (Grid 12) := box17156_5_gram38_run0Rows.map Grid.ofRows
private theorem box17156_5_gram38_run0_eq : (box17156_5_gram32_right.bind (run row17156Orientation.signs 20 0x70646341432140212130742032107064402121303210749094602130321040212130321021303210)) = box17156_5_gram38_run0 := by decide +kernel

private theorem box17156_5_gram38_run : box17156_5_gram32_right.bind (run row17156Orientation.signs 20 0x70646341432140212130742032107064402121303210749094602130321040212130321021303210) = box17156_5_gram38_run0 :=
  box17156_5_gram38_run0_eq

private def box17156_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram38_run0 0 0 1 6 (-70206859815060) false).map Grid.toRows)
private def box17156_5_gram38_left : Option (Grid 12) := box17156_5_gram38_leftRows.map Grid.ofRows
private theorem box17156_5_gram38_left_eq : splitChild? row17156Orientation.signs box17156_5_gram38_run0 0 0 1 6 (-70206859815060) false = box17156_5_gram38_left := by decide +kernel

private def box17156_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_5_gram38_run0 0 0 1 6 (-70206859815060) true).map Grid.toRows)
private def box17156_5_gram38_right : Option (Grid 12) := box17156_5_gram38_rightRows.map Grid.ofRows
private theorem box17156_5_gram38_right_eq : splitChild? row17156Orientation.signs box17156_5_gram38_run0 0 0 1 6 (-70206859815060) true = box17156_5_gram38_right := by decide +kernel

private def box17156_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram38_left.bind (run row17156Orientation.signs 25 0x3160631063b9b3a8b975b7a4ba61a321b96074a6b1a6b0a6a276a064b042a042a032a671a2717120a27671647064a6417420))).map Grid.toRows)
private def box17156_5_gram39_run0 : Option (Grid 12) := box17156_5_gram39_run0Rows.map Grid.ofRows
private theorem box17156_5_gram39_run0_eq : (box17156_5_gram38_left.bind (run row17156Orientation.signs 25 0x3160631063b9b3a8b975b7a4ba61a321b96074a6b1a6b0a6a276a064b042a042a032a671a2717120a27671647064a6417420)) = box17156_5_gram39_run0 := by decide +kernel

private theorem box17156_5_gram39_run : box17156_5_gram38_left.bind (run row17156Orientation.signs 25 0x3160631063b9b3a8b975b7a4ba61a321b96074a6b1a6b0a6a276a064b042a042a032a671a2717120a27671647064a6417420) = box17156_5_gram39_run0 :=
  box17156_5_gram39_run0_eq

def box17156_5_gram39 : Tree 12 := .close 25 0x3160631063b9b3a8b975b7a4ba61a321b96074a6b1a6b0a6a276a064b042a042a032a671a2717120a27671647064a6417420
private theorem box17156_5_gram39_checked : box17156_5_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box17156_5_gram39_run (by decide +kernel)

private def box17156_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_5_gram38_right.bind (run row17156Orientation.signs 3 0x643163216310))).map Grid.toRows)
private def box17156_5_gram40_run0 : Option (Grid 12) := box17156_5_gram40_run0Rows.map Grid.ofRows
private theorem box17156_5_gram40_run0_eq : (box17156_5_gram38_right.bind (run row17156Orientation.signs 3 0x643163216310)) = box17156_5_gram40_run0 := by decide +kernel

private theorem box17156_5_gram40_run : box17156_5_gram38_right.bind (run row17156Orientation.signs 3 0x643163216310) = box17156_5_gram40_run0 :=
  box17156_5_gram40_run0_eq

def box17156_5_gram40 : Tree 12 := .close 3 0x643163216310
private theorem box17156_5_gram40_checked : box17156_5_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box17156_5_gram40_run (by decide +kernel)

def box17156_5_gram38 : Tree 12 := .split 20 0x70646341432140212130742032107064402121303210749094602130321040212130321021303210 1 6 (-70206859815060) box17156_5_gram39 box17156_5_gram40
private theorem box17156_5_gram38_checked : box17156_5_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram38_run box17156_5_gram38_left_eq box17156_5_gram38_right_eq box17156_5_gram39_checked box17156_5_gram40_checked

def box17156_5_gram32 : Tree 12 := .split 0 0x0 1 2 (78765876776121) box17156_5_gram33 box17156_5_gram38
private theorem box17156_5_gram32_checked : box17156_5_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_5_gram32_run box17156_5_gram32_left_eq box17156_5_gram32_right_eq box17156_5_gram33_checked box17156_5_gram38_checked

def box17156_5_gram0 : Tree 12 := .split 2 0x73525142 1 6 (-114756288986715) box17156_5_gram1 box17156_5_gram32
private theorem box17156_5_gram0_checked : box17156_5_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_5_start = true :=
  Tree.checkToFrom_split_eq box17156_5_gram0_run box17156_5_gram0_left_eq box17156_5_gram0_right_eq box17156_5_gram1_checked box17156_5_gram32_checked

def box17156_5 : CoherenceTree 12 := .box box17156_5_gram0

theorem box17156_5_checked : box17156_5.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17156_5_gram0)
    box17156_5_start_eq box17156_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
