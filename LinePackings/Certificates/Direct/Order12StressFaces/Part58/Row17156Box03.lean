module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box17156_3_start : Option (Grid 12) := box17156_3_startRows.map Grid.ofRows
private theorem box17156_3_start_eq : (some (angleStart row17156Pattern row17156Cuts (204896190859312, 205265626766245))) = box17156_3_start := by decide +kernel

private def box17156_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_start.bind (run row17156Orientation.signs 5 0xa2767352a64251422140))).map Grid.toRows)
private def box17156_3_gram0_run0 : Option (Grid 12) := box17156_3_gram0_run0Rows.map Grid.ofRows
private theorem box17156_3_gram0_run0_eq : (box17156_3_start.bind (run row17156Orientation.signs 5 0xa2767352a64251422140)) = box17156_3_gram0_run0 := by decide +kernel

private theorem box17156_3_gram0_run : box17156_3_start.bind (run row17156Orientation.signs 5 0xa2767352a64251422140) = box17156_3_gram0_run0 :=
  box17156_3_gram0_run0_eq

private def box17156_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram0_run0 0 0 1 6 (-113378073571005) false).map Grid.toRows)
private def box17156_3_gram0_left : Option (Grid 12) := box17156_3_gram0_leftRows.map Grid.ofRows
private theorem box17156_3_gram0_left_eq : splitChild? row17156Orientation.signs box17156_3_gram0_run0 0 0 1 6 (-113378073571005) false = box17156_3_gram0_left := by decide +kernel

private def box17156_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram0_run0 0 0 1 6 (-113378073571005) true).map Grid.toRows)
private def box17156_3_gram0_right : Option (Grid 12) := box17156_3_gram0_rightRows.map Grid.ofRows
private theorem box17156_3_gram0_right_eq : splitChild? row17156Orientation.signs box17156_3_gram0_run0 0 0 1 6 (-113378073571005) true = box17156_3_gram0_right := by decide +kernel

private def box17156_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160))).map Grid.toRows)
private def box17156_3_gram1_run0 : Option (Grid 12) := box17156_3_gram1_run0Rows.map Grid.ofRows
private theorem box17156_3_gram1_run0_eq : (box17156_3_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160)) = box17156_3_gram1_run0 := by decide +kernel

private theorem box17156_3_gram1_run : box17156_3_gram0_left.bind (run row17156Orientation.signs 5 0xa276a642a276a6422160) = box17156_3_gram1_run0 :=
  box17156_3_gram1_run0_eq

private def box17156_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram1_run0 0 0 1 2 (76775902759107) false).map Grid.toRows)
private def box17156_3_gram1_left : Option (Grid 12) := box17156_3_gram1_leftRows.map Grid.ofRows
private theorem box17156_3_gram1_left_eq : splitChild? row17156Orientation.signs box17156_3_gram1_run0 0 0 1 2 (76775902759107) false = box17156_3_gram1_left := by decide +kernel

private def box17156_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram1_run0 0 0 1 2 (76775902759107) true).map Grid.toRows)
private def box17156_3_gram1_right : Option (Grid 12) := box17156_3_gram1_rightRows.map Grid.ofRows
private theorem box17156_3_gram1_right_eq : splitChild? row17156Orientation.signs box17156_3_gram1_run0 0 0 1 2 (76775902759107) true = box17156_3_gram1_right := by decide +kernel

private theorem box17156_3_gram2_run : box17156_3_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_3_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_3_gram1_left

private def box17156_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram1_left 0 0 1 6 (-159321850168625) false).map Grid.toRows)
private def box17156_3_gram2_left : Option (Grid 12) := box17156_3_gram2_leftRows.map Grid.ofRows
private theorem box17156_3_gram2_left_eq : splitChild? row17156Orientation.signs box17156_3_gram1_left 0 0 1 6 (-159321850168625) false = box17156_3_gram2_left := by decide +kernel

private def box17156_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram1_left 0 0 1 6 (-159321850168625) true).map Grid.toRows)
private def box17156_3_gram2_right : Option (Grid 12) := box17156_3_gram2_rightRows.map Grid.ofRows
private theorem box17156_3_gram2_right_eq : splitChild? row17156Orientation.signs box17156_3_gram1_left 0 0 1 6 (-159321850168625) true = box17156_3_gram2_right := by decide +kernel

private def box17156_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_3_gram3_run0 : Option (Grid 12) := box17156_3_gram3_run0Rows.map Grid.ofRows
private theorem box17156_3_gram3_run0_eq : (box17156_3_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_3_gram3_run0 := by decide +kernel

private theorem box17156_3_gram3_run : box17156_3_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_3_gram3_run0 :=
  box17156_3_gram3_run0_eq

private def box17156_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram3_run0 0 0 1 2 (46802083957874) false).map Grid.toRows)
private def box17156_3_gram3_left : Option (Grid 12) := box17156_3_gram3_leftRows.map Grid.ofRows
private theorem box17156_3_gram3_left_eq : splitChild? row17156Orientation.signs box17156_3_gram3_run0 0 0 1 2 (46802083957874) false = box17156_3_gram3_left := by decide +kernel

private def box17156_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram3_run0 0 0 1 2 (46802083957874) true).map Grid.toRows)
private def box17156_3_gram3_right : Option (Grid 12) := box17156_3_gram3_rightRows.map Grid.ofRows
private theorem box17156_3_gram3_right_eq : splitChild? row17156Orientation.signs box17156_3_gram3_run0 0 0 1 2 (46802083957874) true = box17156_3_gram3_right := by decide +kernel

private theorem box17156_3_gram4_run : box17156_3_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_3_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_3_gram3_left

private def box17156_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram3_left 0 0 1 6 (-182293738467435) false).map Grid.toRows)
private def box17156_3_gram4_left : Option (Grid 12) := box17156_3_gram4_leftRows.map Grid.ofRows
private theorem box17156_3_gram4_left_eq : splitChild? row17156Orientation.signs box17156_3_gram3_left 0 0 1 6 (-182293738467435) false = box17156_3_gram4_left := by decide +kernel

private def box17156_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram3_left 0 0 1 6 (-182293738467435) true).map Grid.toRows)
private def box17156_3_gram4_right : Option (Grid 12) := box17156_3_gram4_rightRows.map Grid.ofRows
private theorem box17156_3_gram4_right_eq : splitChild? row17156Orientation.signs box17156_3_gram3_left 0 0 1 6 (-182293738467435) true = box17156_3_gram4_right := by decide +kernel

private def box17156_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_3_gram5_run0 : Option (Grid 12) := box17156_3_gram5_run0Rows.map Grid.ofRows
private theorem box17156_3_gram5_run0_eq : (box17156_3_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_3_gram5_run0 := by decide +kernel

private theorem box17156_3_gram5_run : box17156_3_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_3_gram5_run0 :=
  box17156_3_gram5_run0_eq

def box17156_3_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_3_gram5_checked : box17156_3_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_3_gram5_run (by decide +kernel)

private def box17156_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461))).map Grid.toRows)
private def box17156_3_gram6_run0 : Option (Grid 12) := box17156_3_gram6_run0Rows.map Grid.ofRows
private theorem box17156_3_gram6_run0_eq : (box17156_3_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461)) = box17156_3_gram6_run0 := by decide +kernel

private theorem box17156_3_gram6_run : box17156_3_gram4_right.bind (run row17156Orientation.signs 4 0x7164749671629461) = box17156_3_gram6_run0 :=
  box17156_3_gram6_run0_eq

private def box17156_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram6_run0 0 0 1 2 (31815174557258) false).map Grid.toRows)
private def box17156_3_gram6_left : Option (Grid 12) := box17156_3_gram6_leftRows.map Grid.ofRows
private theorem box17156_3_gram6_left_eq : splitChild? row17156Orientation.signs box17156_3_gram6_run0 0 0 1 2 (31815174557258) false = box17156_3_gram6_left := by decide +kernel

private def box17156_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram6_run0 0 0 1 2 (31815174557258) true).map Grid.toRows)
private def box17156_3_gram6_right : Option (Grid 12) := box17156_3_gram6_rightRows.map Grid.ofRows
private theorem box17156_3_gram6_right_eq : splitChild? row17156Orientation.signs box17156_3_gram6_run0 0 0 1 2 (31815174557258) true = box17156_3_gram6_right := by decide +kernel

private def box17156_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram6_left.bind (run row17156Orientation.signs 15 0xa142a271b3a87164ba43a3217496a2719460716240314321602182103210))).map Grid.toRows)
private def box17156_3_gram7_run0 : Option (Grid 12) := box17156_3_gram7_run0Rows.map Grid.ofRows
private theorem box17156_3_gram7_run0_eq : (box17156_3_gram6_left.bind (run row17156Orientation.signs 15 0xa142a271b3a87164ba43a3217496a2719460716240314321602182103210)) = box17156_3_gram7_run0 := by decide +kernel

private theorem box17156_3_gram7_run : box17156_3_gram6_left.bind (run row17156Orientation.signs 15 0xa142a271b3a87164ba43a3217496a2719460716240314321602182103210) = box17156_3_gram7_run0 :=
  box17156_3_gram7_run0_eq

private def box17156_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram7_run0 0 0 1 6 (-170807794318030) false).map Grid.toRows)
private def box17156_3_gram7_left : Option (Grid 12) := box17156_3_gram7_leftRows.map Grid.ofRows
private theorem box17156_3_gram7_left_eq : splitChild? row17156Orientation.signs box17156_3_gram7_run0 0 0 1 6 (-170807794318030) false = box17156_3_gram7_left := by decide +kernel

private def box17156_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram7_run0 0 0 1 6 (-170807794318030) true).map Grid.toRows)
private def box17156_3_gram7_right : Option (Grid 12) := box17156_3_gram7_rightRows.map Grid.ofRows
private theorem box17156_3_gram7_right_eq : splitChild? row17156Orientation.signs box17156_3_gram7_run0 0 0 1 6 (-170807794318030) true = box17156_3_gram7_right := by decide +kernel

private def box17156_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram7_left.bind (run row17156Orientation.signs 16 0x905191875187716487a1987174217164a142a271742174909460716270626021))).map Grid.toRows)
private def box17156_3_gram8_run0 : Option (Grid 12) := box17156_3_gram8_run0Rows.map Grid.ofRows
private theorem box17156_3_gram8_run0_eq : (box17156_3_gram7_left.bind (run row17156Orientation.signs 16 0x905191875187716487a1987174217164a142a271742174909460716270626021)) = box17156_3_gram8_run0 := by decide +kernel

private theorem box17156_3_gram8_run : box17156_3_gram7_left.bind (run row17156Orientation.signs 16 0x905191875187716487a1987174217164a142a271742174909460716270626021) = box17156_3_gram8_run0 :=
  box17156_3_gram8_run0_eq

def box17156_3_gram8 : Tree 12 := .close 16 0x905191875187716487a1987174217164a142a271742174909460716270626021
private theorem box17156_3_gram8_checked : box17156_3_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_3_gram8_run (by decide +kernel)

private def box17156_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3549351939483918384a251828432813282a19871a2715421532182a75197918751877164a14287a1a27174217164))).map Grid.toRows)
private def box17156_3_gram9_run0 : Option (Grid 12) := box17156_3_gram9_run0Rows.map Grid.ofRows
private theorem box17156_3_gram9_run0_eq : (box17156_3_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3549351939483918384a251828432813282a19871a2715421532182a75197918751877164a14287a1a27174217164)) = box17156_3_gram9_run0 := by decide +kernel

private theorem box17156_3_gram9_run : box17156_3_gram7_right.bind (run row17156Orientation.signs 25 0x215454b3549351939483918384a251828432813282a19871a2715421532182a75197918751877164a14287a1a27174217164) = box17156_3_gram9_run0 :=
  box17156_3_gram9_run0_eq

def box17156_3_gram9 : Tree 12 := .close 25 0x215454b3549351939483918384a251828432813282a19871a2715421532182a75197918751877164a14287a1a27174217164
private theorem box17156_3_gram9_checked : box17156_3_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram9_run (by decide +kernel)

def box17156_3_gram7 : Tree 12 := .split 15 0xa142a271b3a87164ba43a3217496a2719460716240314321602182103210 1 6 (-170807794318030) box17156_3_gram8 box17156_3_gram9
private theorem box17156_3_gram7_checked : box17156_3_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram7_run box17156_3_gram7_left_eq box17156_3_gram7_right_eq box17156_3_gram8_checked box17156_3_gram9_checked

private def box17156_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram6_right.bind (run row17156Orientation.signs 32 0xb283b253b35282a1a2715321b3a85187b2a471648273a142ba3287a1a2717421a321b3a873647164ba43a3427432a271732173a87164b243716274326341a321732143213210))).map Grid.toRows)
private def box17156_3_gram10_run0 : Option (Grid 12) := box17156_3_gram10_run0Rows.map Grid.ofRows
private theorem box17156_3_gram10_run0_eq : (box17156_3_gram6_right.bind (run row17156Orientation.signs 32 0xb283b253b35282a1a2715321b3a85187b2a471648273a142ba3287a1a2717421a321b3a873647164ba43a3427432a271732173a87164b243716274326341a321732143213210)) = box17156_3_gram10_run0 := by decide +kernel

private def box17156_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram10_run0.bind (run row17156Orientation.signs 3 0xb283b253b352))).map Grid.toRows)
private def box17156_3_gram10_run32 : Option (Grid 12) := box17156_3_gram10_run32Rows.map Grid.ofRows
private theorem box17156_3_gram10_run32_eq : (box17156_3_gram10_run0.bind (run row17156Orientation.signs 3 0xb283b253b352)) = box17156_3_gram10_run32 := by decide +kernel

private theorem box17156_3_gram10_run : box17156_3_gram6_right.bind (run row17156Orientation.signs 35 0xb283b253b35282a1a2715321b3a85187b2a471648273a142ba3287a1a2717421a321b3a873647164ba43a3427432a271732173a87164b243716274326341a321732143213210) = box17156_3_gram10_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0xb283b253b35282a1a2715321b3a85187b2a471648273a142ba3287a1a2717421a321b3a873647164ba43a3427432a271732173a87164b243716274326341a321732143213210 box17156_3_gram10_run0_eq (box17156_3_gram10_run32_eq)

def box17156_3_gram10 : Tree 12 := .close 35 0xb283b253b35282a1a2715321b3a85187b2a471648273a142ba3287a1a2717421a321b3a873647164ba43a3427432a271732173a87164b243716274326341a321732143213210
private theorem box17156_3_gram10_checked : box17156_3_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram10_run (by decide +kernel)

def box17156_3_gram6 : Tree 12 := .split 4 0x7164749671629461 1 2 (31815174557258) box17156_3_gram7 box17156_3_gram10
private theorem box17156_3_gram6_checked : box17156_3_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_3_gram6_run box17156_3_gram6_left_eq box17156_3_gram6_right_eq box17156_3_gram7_checked box17156_3_gram10_checked

def box17156_3_gram4 : Tree 12 := .split 0 0x0 1 6 (-182293738467435) box17156_3_gram5 box17156_3_gram6
private theorem box17156_3_gram4_checked : box17156_3_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram4_run box17156_3_gram4_left_eq box17156_3_gram4_right_eq box17156_3_gram5_checked box17156_3_gram6_checked

private def box17156_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_3_gram11_run0 : Option (Grid 12) := box17156_3_gram11_run0Rows.map Grid.ofRows
private theorem box17156_3_gram11_run0_eq : (box17156_3_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_3_gram11_run0 := by decide +kernel

private theorem box17156_3_gram11_run : box17156_3_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_3_gram11_run0 :=
  box17156_3_gram11_run0_eq

def box17156_3_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_3_gram11_checked : box17156_3_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram11_run (by decide +kernel)

def box17156_3_gram3 : Tree 12 := .split 1 0x9160 1 2 (46802083957874) box17156_3_gram4 box17156_3_gram11
private theorem box17156_3_gram3_checked : box17156_3_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram3_run box17156_3_gram3_left_eq box17156_3_gram3_right_eq box17156_3_gram4_checked box17156_3_gram11_checked

private theorem box17156_3_gram12_run : box17156_3_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_3_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_3_gram2_right

private def box17156_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram2_right 0 0 1 2 (46802083957874) false).map Grid.toRows)
private def box17156_3_gram12_left : Option (Grid 12) := box17156_3_gram12_leftRows.map Grid.ofRows
private theorem box17156_3_gram12_left_eq : splitChild? row17156Orientation.signs box17156_3_gram2_right 0 0 1 2 (46802083957874) false = box17156_3_gram12_left := by decide +kernel

private def box17156_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram2_right 0 0 1 2 (46802083957874) true).map Grid.toRows)
private def box17156_3_gram12_right : Option (Grid 12) := box17156_3_gram12_rightRows.map Grid.ofRows
private theorem box17156_3_gram12_right_eq : splitChild? row17156Orientation.signs box17156_3_gram2_right 0 0 1 2 (46802083957874) true = box17156_3_gram12_right := by decide +kernel

private def box17156_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210))).map Grid.toRows)
private def box17156_3_gram13_run0 : Option (Grid 12) := box17156_3_gram13_run0Rows.map Grid.ofRows
private theorem box17156_3_gram13_run0_eq : (box17156_3_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210)) = box17156_3_gram13_run0 := by decide +kernel

private theorem box17156_3_gram13_run : box17156_3_gram12_left.bind (run row17156Orientation.signs 3 0x403143213210) = box17156_3_gram13_run0 :=
  box17156_3_gram13_run0_eq

private def box17156_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram13_run0 0 0 1 6 (-136349961869815) false).map Grid.toRows)
private def box17156_3_gram13_left : Option (Grid 12) := box17156_3_gram13_leftRows.map Grid.ofRows
private theorem box17156_3_gram13_left_eq : splitChild? row17156Orientation.signs box17156_3_gram13_run0 0 0 1 6 (-136349961869815) false = box17156_3_gram13_left := by decide +kernel

private def box17156_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram13_run0 0 0 1 6 (-136349961869815) true).map Grid.toRows)
private def box17156_3_gram13_right : Option (Grid 12) := box17156_3_gram13_rightRows.map Grid.ofRows
private theorem box17156_3_gram13_right_eq : splitChild? row17156Orientation.signs box17156_3_gram13_run0 0 0 1 6 (-136349961869815) true = box17156_3_gram13_right := by decide +kernel

private theorem box17156_3_gram14_run : box17156_3_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_3_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_3_gram13_left

private def box17156_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram13_left 0 0 1 2 (31815174557258) false).map Grid.toRows)
private def box17156_3_gram14_left : Option (Grid 12) := box17156_3_gram14_leftRows.map Grid.ofRows
private theorem box17156_3_gram14_left_eq : splitChild? row17156Orientation.signs box17156_3_gram13_left 0 0 1 2 (31815174557258) false = box17156_3_gram14_left := by decide +kernel

private def box17156_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram13_left 0 0 1 2 (31815174557258) true).map Grid.toRows)
private def box17156_3_gram14_right : Option (Grid 12) := box17156_3_gram14_rightRows.map Grid.ofRows
private theorem box17156_3_gram14_right_eq : splitChild? row17156Orientation.signs box17156_3_gram13_left 0 0 1 2 (31815174557258) true = box17156_3_gram14_right := by decide +kernel

private def box17156_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram14_left.bind (run row17156Orientation.signs 17 0xa672a281a271a62182a7a14287a1a671a27171627164749694604031432182103210))).map Grid.toRows)
private def box17156_3_gram15_run0 : Option (Grid 12) := box17156_3_gram15_run0Rows.map Grid.ofRows
private theorem box17156_3_gram15_run0_eq : (box17156_3_gram14_left.bind (run row17156Orientation.signs 17 0xa672a281a271a62182a7a14287a1a671a27171627164749694604031432182103210)) = box17156_3_gram15_run0 := by decide +kernel

private theorem box17156_3_gram15_run : box17156_3_gram14_left.bind (run row17156Orientation.signs 17 0xa672a281a271a62182a7a14287a1a671a27171627164749694604031432182103210) = box17156_3_gram15_run0 :=
  box17156_3_gram15_run0_eq

def box17156_3_gram15 : Tree 12 := .close 17 0xa672a281a271a62182a7a14287a1a671a27171627164749694604031432182103210
private theorem box17156_3_gram15_checked : box17156_3_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box17156_3_gram15_run (by decide +kernel)

private def box17156_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram14_right.bind (run row17156Orientation.signs 32 0x82b5b283b24382a18571a2717120b3a8519771648273a342a142703287a1a2717421a321732173a87164ba43a342a142a271742171649143749094607162432140213210))).map Grid.toRows)
private def box17156_3_gram16_run0 : Option (Grid 12) := box17156_3_gram16_run0Rows.map Grid.ofRows
private theorem box17156_3_gram16_run0_eq : (box17156_3_gram14_right.bind (run row17156Orientation.signs 32 0x82b5b283b24382a18571a2717120b3a8519771648273a342a142703287a1a2717421a321732173a87164ba43a342a142a271742171649143749094607162432140213210)) = box17156_3_gram16_run0 := by decide +kernel

private def box17156_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram16_run0.bind (run row17156Orientation.signs 2 0x82b5b283))).map Grid.toRows)
private def box17156_3_gram16_run32 : Option (Grid 12) := box17156_3_gram16_run32Rows.map Grid.ofRows
private theorem box17156_3_gram16_run32_eq : (box17156_3_gram16_run0.bind (run row17156Orientation.signs 2 0x82b5b283)) = box17156_3_gram16_run32 := by decide +kernel

private theorem box17156_3_gram16_run : box17156_3_gram14_right.bind (run row17156Orientation.signs 34 0x82b5b283b24382a18571a2717120b3a8519771648273a342a142703287a1a2717421a321732173a87164ba43a342a142a271742171649143749094607162432140213210) = box17156_3_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0x82b5b283b24382a18571a2717120b3a8519771648273a342a142703287a1a2717421a321732173a87164ba43a342a142a271742171649143749094607162432140213210 box17156_3_gram16_run0_eq (box17156_3_gram16_run32_eq)

def box17156_3_gram16 : Tree 12 := .close 34 0x82b5b283b24382a18571a2717120b3a8519771648273a342a142703287a1a2717421a321732173a87164ba43a342a142a271742171649143749094607162432140213210
private theorem box17156_3_gram16_checked : box17156_3_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram16_run (by decide +kernel)

def box17156_3_gram14 : Tree 12 := .split 0 0x0 1 2 (31815174557258) box17156_3_gram15 box17156_3_gram16
private theorem box17156_3_gram14_checked : box17156_3_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram14_run box17156_3_gram14_left_eq box17156_3_gram14_right_eq box17156_3_gram15_checked box17156_3_gram16_checked

private def box17156_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram13_right.bind (run row17156Orientation.signs 15 0x62a7a621a276a621a276a672a671a2717162716474969460a2769461a641))).map Grid.toRows)
private def box17156_3_gram17_run0 : Option (Grid 12) := box17156_3_gram17_run0Rows.map Grid.ofRows
private theorem box17156_3_gram17_run0_eq : (box17156_3_gram13_right.bind (run row17156Orientation.signs 15 0x62a7a621a276a621a276a672a671a2717162716474969460a2769461a641)) = box17156_3_gram17_run0 := by decide +kernel

private theorem box17156_3_gram17_run : box17156_3_gram13_right.bind (run row17156Orientation.signs 15 0x62a7a621a276a621a276a672a671a2717162716474969460a2769461a641) = box17156_3_gram17_run0 :=
  box17156_3_gram17_run0_eq

def box17156_3_gram17 : Tree 12 := .close 15 0x62a7a621a276a621a276a672a671a2717162716474969460a2769461a641
private theorem box17156_3_gram17_checked : box17156_3_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram17_run (by decide +kernel)

def box17156_3_gram13 : Tree 12 := .split 3 0x403143213210 1 6 (-136349961869815) box17156_3_gram14 box17156_3_gram17
private theorem box17156_3_gram13_checked : box17156_3_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram13_run box17156_3_gram13_left_eq box17156_3_gram13_right_eq box17156_3_gram14_checked box17156_3_gram17_checked

private def box17156_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram12_right.bind (run row17156Orientation.signs 9 0x7120709474909460b2435132432140213210))).map Grid.toRows)
private def box17156_3_gram18_run0 : Option (Grid 12) := box17156_3_gram18_run0Rows.map Grid.ofRows
private theorem box17156_3_gram18_run0_eq : (box17156_3_gram12_right.bind (run row17156Orientation.signs 9 0x7120709474909460b2435132432140213210)) = box17156_3_gram18_run0 := by decide +kernel

private theorem box17156_3_gram18_run : box17156_3_gram12_right.bind (run row17156Orientation.signs 9 0x7120709474909460b2435132432140213210) = box17156_3_gram18_run0 :=
  box17156_3_gram18_run0_eq

private def box17156_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram18_run0 0 0 1 6 (-136349961869815) false).map Grid.toRows)
private def box17156_3_gram18_left : Option (Grid 12) := box17156_3_gram18_leftRows.map Grid.ofRows
private theorem box17156_3_gram18_left_eq : splitChild? row17156Orientation.signs box17156_3_gram18_run0 0 0 1 6 (-136349961869815) false = box17156_3_gram18_left := by decide +kernel

private def box17156_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram18_run0 0 0 1 6 (-136349961869815) true).map Grid.toRows)
private def box17156_3_gram18_right : Option (Grid 12) := box17156_3_gram18_rightRows.map Grid.ofRows
private theorem box17156_3_gram18_right_eq : splitChild? row17156Orientation.signs box17156_3_gram18_run0 0 0 1 6 (-136349961869815) true = box17156_3_gram18_right := by decide +kernel

private def box17156_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram18_left.bind (run row17156Orientation.signs 1 0x7164))).map Grid.toRows)
private def box17156_3_gram19_run0 : Option (Grid 12) := box17156_3_gram19_run0Rows.map Grid.ofRows
private theorem box17156_3_gram19_run0_eq : (box17156_3_gram18_left.bind (run row17156Orientation.signs 1 0x7164)) = box17156_3_gram19_run0 := by decide +kernel

private theorem box17156_3_gram19_run : box17156_3_gram18_left.bind (run row17156Orientation.signs 1 0x7164) = box17156_3_gram19_run0 :=
  box17156_3_gram19_run0_eq

private def box17156_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram19_run0 0 0 1 2 (61788993358490) false).map Grid.toRows)
private def box17156_3_gram19_left : Option (Grid 12) := box17156_3_gram19_leftRows.map Grid.ofRows
private theorem box17156_3_gram19_left_eq : splitChild? row17156Orientation.signs box17156_3_gram19_run0 0 0 1 2 (61788993358490) false = box17156_3_gram19_left := by decide +kernel

private def box17156_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram19_run0 0 0 1 2 (61788993358490) true).map Grid.toRows)
private def box17156_3_gram19_right : Option (Grid 12) := box17156_3_gram19_rightRows.map Grid.ofRows
private theorem box17156_3_gram19_right_eq : splitChild? row17156Orientation.signs box17156_3_gram19_run0 0 0 1 2 (61788993358490) true = box17156_3_gram19_right := by decide +kernel

private def box17156_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram19_left.bind (run row17156Orientation.signs 29 0xa152a251a521a5b88597519791875187ba3287a198718571a2717120b3a85197918771647064ba43a342513287a1a2717421a321432140217120))).map Grid.toRows)
private def box17156_3_gram20_run0 : Option (Grid 12) := box17156_3_gram20_run0Rows.map Grid.ofRows
private theorem box17156_3_gram20_run0_eq : (box17156_3_gram19_left.bind (run row17156Orientation.signs 29 0xa152a251a521a5b88597519791875187ba3287a198718571a2717120b3a85197918771647064ba43a342513287a1a2717421a321432140217120)) = box17156_3_gram20_run0 := by decide +kernel

private theorem box17156_3_gram20_run : box17156_3_gram19_left.bind (run row17156Orientation.signs 29 0xa152a251a521a5b88597519791875187ba3287a198718571a2717120b3a85197918771647064ba43a342513287a1a2717421a321432140217120) = box17156_3_gram20_run0 :=
  box17156_3_gram20_run0_eq

def box17156_3_gram20 : Tree 12 := .close 29 0xa152a251a521a5b88597519791875187ba3287a198718571a2717120b3a85197918771647064ba43a342513287a1a2717421a321432140217120
private theorem box17156_3_gram20_checked : box17156_3_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_3_gram20_run (by decide +kernel)

private def box17156_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram19_right.bind (run row17156Orientation.signs 26 0x32a882b5b295b2a49243a342ba328571a2719460b3a8519791877164ba437162a342743287a1a271a32143214021732071203210))).map Grid.toRows)
private def box17156_3_gram21_run0 : Option (Grid 12) := box17156_3_gram21_run0Rows.map Grid.ofRows
private theorem box17156_3_gram21_run0_eq : (box17156_3_gram19_right.bind (run row17156Orientation.signs 26 0x32a882b5b295b2a49243a342ba328571a2719460b3a8519791877164ba437162a342743287a1a271a32143214021732071203210)) = box17156_3_gram21_run0 := by decide +kernel

private theorem box17156_3_gram21_run : box17156_3_gram19_right.bind (run row17156Orientation.signs 26 0x32a882b5b295b2a49243a342ba328571a2719460b3a8519791877164ba437162a342743287a1a271a32143214021732071203210) = box17156_3_gram21_run0 :=
  box17156_3_gram21_run0_eq

def box17156_3_gram21 : Tree 12 := .close 26 0x32a882b5b295b2a49243a342ba328571a2719460b3a8519791877164ba437162a342743287a1a271a32143214021732071203210
private theorem box17156_3_gram21_checked : box17156_3_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram21_run (by decide +kernel)

def box17156_3_gram19 : Tree 12 := .split 1 0x7164 1 2 (61788993358490) box17156_3_gram20 box17156_3_gram21
private theorem box17156_3_gram19_checked : box17156_3_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram19_run box17156_3_gram19_left_eq box17156_3_gram19_right_eq box17156_3_gram20_checked box17156_3_gram21_checked

private def box17156_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram18_right.bind (run row17156Orientation.signs 32 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a642803287a182a18571a271ba61742171207081803287a182a1a27182b682b5b2a47164a6728571a271ba617421712086a7b1a670947164a672a57287a1a27174217164))).map Grid.toRows)
private def box17156_3_gram22_run0 : Option (Grid 12) := box17156_3_gram22_run0Rows.map Grid.ofRows
private theorem box17156_3_gram22_run0_eq : (box17156_3_gram18_right.bind (run row17156Orientation.signs 32 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a642803287a182a18571a271ba61742171207081803287a182a1a27182b682b5b2a47164a6728571a271ba617421712086a7b1a670947164a672a57287a1a27174217164)) = box17156_3_gram22_run0 := by decide +kernel

private def box17156_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram22_run0.bind (run row17156Orientation.signs 25 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a6428032))).map Grid.toRows)
private def box17156_3_gram22_run32 : Option (Grid 12) := box17156_3_gram22_run32Rows.map Grid.ofRows
private theorem box17156_3_gram22_run32_eq : (box17156_3_gram22_run0.bind (run row17156Orientation.signs 25 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a6428032)) = box17156_3_gram22_run32 := by decide +kernel

private theorem box17156_3_gram22_run : box17156_3_gram18_right.bind (run row17156Orientation.signs 57 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a642803287a182a18571a271ba61742171207081803287a182a1a27182b682b5b2a47164a6728571a271ba617421712086a7b1a670947164a672a57287a1a27174217164) = box17156_3_gram22_run32 :=
  run_from_eq row17156Orientation.signs 32 25 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a642803287a182a18571a271ba61742171207081803287a182a1a27182b682b5b2a47164a6728571a271ba617421712086a7b1a670947164a672a57287a1a27174217164 box17156_3_gram22_run0_eq (box17156_3_gram22_run32_eq)

def box17156_3_gram22 : Tree 12 := .close 57 0xa152a2717120a5b885975197918751879875708198718571ba618721a52151979187b1a682b5b2a4a1647164a672a642803287a182a18571a271ba61742171207081803287a182a1a27182b682b5b2a47164a6728571a271ba617421712086a7b1a670947164a672a57287a1a27174217164
private theorem box17156_3_gram22_checked : box17156_3_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram22_run (by decide +kernel)

def box17156_3_gram18 : Tree 12 := .split 9 0x7120709474909460b2435132432140213210 1 6 (-136349961869815) box17156_3_gram19 box17156_3_gram22
private theorem box17156_3_gram18_checked : box17156_3_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_3_gram18_run box17156_3_gram18_left_eq box17156_3_gram18_right_eq box17156_3_gram19_checked box17156_3_gram22_checked

def box17156_3_gram12 : Tree 12 := .split 0 0x0 1 2 (46802083957874) box17156_3_gram13 box17156_3_gram18
private theorem box17156_3_gram12_checked : box17156_3_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_3_gram12_run box17156_3_gram12_left_eq box17156_3_gram12_right_eq box17156_3_gram13_checked box17156_3_gram18_checked

def box17156_3_gram2 : Tree 12 := .split 0 0x0 1 6 (-159321850168625) box17156_3_gram3 box17156_3_gram12
private theorem box17156_3_gram2_checked : box17156_3_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram2_run box17156_3_gram2_left_eq box17156_3_gram2_right_eq box17156_3_gram3_checked box17156_3_gram12_checked

private def box17156_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram1_right.bind (run row17156Orientation.signs 32 0x31727352715253b87598739853988597518787959785987587a173217320712032108597879598757164706487a198718571402121307420712032105197918771647064617287a17420712071647064614240217490946021303210402121303210))).map Grid.toRows)
private def box17156_3_gram23_run0 : Option (Grid 12) := box17156_3_gram23_run0Rows.map Grid.ofRows
private theorem box17156_3_gram23_run0_eq : (box17156_3_gram1_right.bind (run row17156Orientation.signs 32 0x31727352715253b87598739853988597518787959785987587a173217320712032108597879598757164706487a198718571402121307420712032105197918771647064617287a17420712071647064614240217490946021303210402121303210)) = box17156_3_gram23_run0 := by decide +kernel

private def box17156_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram23_run0.bind (run row17156Orientation.signs 17 0x31727352715253b87598739853988597518787959785987587a17321732071203210))).map Grid.toRows)
private def box17156_3_gram23_run32 : Option (Grid 12) := box17156_3_gram23_run32Rows.map Grid.ofRows
private theorem box17156_3_gram23_run32_eq : (box17156_3_gram23_run0.bind (run row17156Orientation.signs 17 0x31727352715253b87598739853988597518787959785987587a17321732071203210)) = box17156_3_gram23_run32 := by decide +kernel

private theorem box17156_3_gram23_run : box17156_3_gram1_right.bind (run row17156Orientation.signs 49 0x31727352715253b87598739853988597518787959785987587a173217320712032108597879598757164706487a198718571402121307420712032105197918771647064617287a17420712071647064614240217490946021303210402121303210) = box17156_3_gram23_run32 :=
  run_from_eq row17156Orientation.signs 32 17 0x31727352715253b87598739853988597518787959785987587a173217320712032108597879598757164706487a198718571402121307420712032105197918771647064617287a17420712071647064614240217490946021303210402121303210 box17156_3_gram23_run0_eq (box17156_3_gram23_run32_eq)

def box17156_3_gram23 : Tree 12 := .close 49 0x31727352715253b87598739853988597518787959785987587a173217320712032108597879598757164706487a198718571402121307420712032105197918771647064617287a17420712071647064614240217490946021303210402121303210
private theorem box17156_3_gram23_checked : box17156_3_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram23_run (by decide +kernel)

def box17156_3_gram1 : Tree 12 := .split 5 0xa276a642a276a6422160 1 2 (76775902759107) box17156_3_gram2 box17156_3_gram23
private theorem box17156_3_gram1_checked : box17156_3_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram1_run box17156_3_gram1_left_eq box17156_3_gram1_right_eq box17156_3_gram2_checked box17156_3_gram23_checked

private def box17156_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram0_right.bind (run row17156Orientation.signs 12 0xa276a672a276a672a276a672a276a672a276a672a276a641))).map Grid.toRows)
private def box17156_3_gram24_run0 : Option (Grid 12) := box17156_3_gram24_run0Rows.map Grid.ofRows
private theorem box17156_3_gram24_run0_eq : (box17156_3_gram0_right.bind (run row17156Orientation.signs 12 0xa276a672a276a672a276a672a276a672a276a672a276a641)) = box17156_3_gram24_run0 := by decide +kernel

private theorem box17156_3_gram24_run : box17156_3_gram0_right.bind (run row17156Orientation.signs 12 0xa276a672a276a672a276a672a276a672a276a672a276a641) = box17156_3_gram24_run0 :=
  box17156_3_gram24_run0_eq

private def box17156_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram24_run0 0 0 1 2 (77890455955218) false).map Grid.toRows)
private def box17156_3_gram24_left : Option (Grid 12) := box17156_3_gram24_leftRows.map Grid.ofRows
private theorem box17156_3_gram24_left_eq : splitChild? row17156Orientation.signs box17156_3_gram24_run0 0 0 1 2 (77890455955218) false = box17156_3_gram24_left := by decide +kernel

private def box17156_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram24_run0 0 0 1 2 (77890455955218) true).map Grid.toRows)
private def box17156_3_gram24_right : Option (Grid 12) := box17156_3_gram24_rightRows.map Grid.ofRows
private theorem box17156_3_gram24_right_eq : splitChild? row17156Orientation.signs box17156_3_gram24_run0 0 0 1 2 (77890455955218) true = box17156_3_gram24_right := by decide +kernel

private theorem box17156_3_gram25_run : box17156_3_gram24_left.bind (run row17156Orientation.signs 0 0x0) = box17156_3_gram24_left :=
  run_from_zero row17156Orientation.signs 0 box17156_3_gram24_left

private def box17156_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram24_left 0 0 1 6 (-70626422931651) false).map Grid.toRows)
private def box17156_3_gram25_left : Option (Grid 12) := box17156_3_gram25_leftRows.map Grid.ofRows
private theorem box17156_3_gram25_left_eq : splitChild? row17156Orientation.signs box17156_3_gram24_left 0 0 1 6 (-70626422931651) false = box17156_3_gram25_left := by decide +kernel

private def box17156_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_3_gram24_left 0 0 1 6 (-70626422931651) true).map Grid.toRows)
private def box17156_3_gram25_right : Option (Grid 12) := box17156_3_gram25_rightRows.map Grid.ofRows
private theorem box17156_3_gram25_right_eq : splitChild? row17156Orientation.signs box17156_3_gram24_left 0 0 1 6 (-70626422931651) true = box17156_3_gram25_right := by decide +kernel

private def box17156_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram25_left.bind (run row17156Orientation.signs 32 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164916392439143634160314031a32143219460324074206310a27670649043ba616341603140314321749094603240634140314321431032414031a67243616310))).map Grid.toRows)
private def box17156_3_gram26_run0 : Option (Grid 12) := box17156_3_gram26_run0Rows.map Grid.ofRows
private theorem box17156_3_gram26_run0_eq : (box17156_3_gram25_left.bind (run row17156Orientation.signs 32 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164916392439143634160314031a32143219460324074206310a27670649043ba616341603140314321749094603240634140314321431032414031a67243616310)) = box17156_3_gram26_run0 := by decide +kernel

private def box17156_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram26_run0.bind (run row17156Orientation.signs 23 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164))).map Grid.toRows)
private def box17156_3_gram26_run32 : Option (Grid 12) := box17156_3_gram26_run32Rows.map Grid.ofRows
private theorem box17156_3_gram26_run32_eq : (box17156_3_gram26_run0.bind (run row17156Orientation.signs 23 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164)) = box17156_3_gram26_run32 := by decide +kernel

private theorem box17156_3_gram26_run : box17156_3_gram25_left.bind (run row17156Orientation.signs 55 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164916392439143634160314031a32143219460324074206310a27670649043ba616341603140314321749094603240634140314321431032414031a67243616310) = box17156_3_gram26_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164916392439143634160314031a32143219460324074206310a27670649043ba616341603140314321749094603240634140314321431032414031a67243616310 box17156_3_gram26_run0_eq (box17156_3_gram26_run32_eq)

def box17156_3_gram26 : Tree 12 := .close 55 0x72617120219692b5b2a4b9639243617271627062a271436163414321719094609160324071206310b3a821967164916392439143634160314031a32143219460324074206310a27670649043ba616341603140314321749094603240634140314321431032414031a67243616310
private theorem box17156_3_gram26_checked : box17156_3_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box17156_3_gram26_run (by decide +kernel)

private def box17156_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_3_gram27_run0 : Option (Grid 12) := box17156_3_gram27_run0Rows.map Grid.ofRows
private theorem box17156_3_gram27_run0_eq : (box17156_3_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_3_gram27_run0 := by decide +kernel

private theorem box17156_3_gram27_run : box17156_3_gram25_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_3_gram27_run0 :=
  box17156_3_gram27_run0_eq

def box17156_3_gram27 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_3_gram27_checked : box17156_3_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram27_run (by decide +kernel)

def box17156_3_gram25 : Tree 12 := .split 0 0x0 1 6 (-70626422931651) box17156_3_gram26 box17156_3_gram27
private theorem box17156_3_gram25_checked : box17156_3_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box17156_3_gram25_run box17156_3_gram25_left_eq box17156_3_gram25_right_eq box17156_3_gram26_checked box17156_3_gram27_checked

private def box17156_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram24_right.bind (run row17156Orientation.signs 32 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130742071203210a27661a4a16471647064a67182314021213074207120321061a4716470649243a672432140217490946021303210a27661a4a672402121303210))).map Grid.toRows)
private def box17156_3_gram28_run0 : Option (Grid 12) := box17156_3_gram28_run0Rows.map Grid.ofRows
private theorem box17156_3_gram28_run0_eq : (box17156_3_gram24_right.bind (run row17156Orientation.signs 32 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130742071203210a27661a4a16471647064a67182314021213074207120321061a4716470649243a672432140217490946021303210a27661a4a672402121303210)) = box17156_3_gram28_run0 := by decide +kernel

private def box17156_3_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_3_gram28_run0.bind (run row17156Orientation.signs 22 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130))).map Grid.toRows)
private def box17156_3_gram28_run32 : Option (Grid 12) := box17156_3_gram28_run32Rows.map Grid.ofRows
private theorem box17156_3_gram28_run32_eq : (box17156_3_gram28_run0.bind (run row17156Orientation.signs 22 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130)) = box17156_3_gram28_run32 := by decide +kernel

private theorem box17156_3_gram28_run : box17156_3_gram24_right.bind (run row17156Orientation.signs 54 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130742071203210a27661a4a16471647064a67182314021213074207120321061a4716470649243a672432140217490946021303210a27661a4a672402121303210) = box17156_3_gram28_run32 :=
  run_from_eq row17156Orientation.signs 32 22 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130742071203210a27661a4a16471647064a67182314021213074207120321061a4716470649243a672432140217490946021303210a27661a4a672402121303210 box17156_3_gram28_run0_eq (box17156_3_gram28_run32_eq)

def box17156_3_gram28 : Tree 12 := .close 54 0x8176718586938193916387a1639198717120631081975197918761a491647164983287a182a1a67194602130742071203210a27661a4a16471647064a67182314021213074207120321061a4716470649243a672432140217490946021303210a27661a4a672402121303210
private theorem box17156_3_gram28_checked : box17156_3_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_3_gram28_run (by decide +kernel)

def box17156_3_gram24 : Tree 12 := .split 12 0xa276a672a276a672a276a672a276a672a276a672a276a641 1 2 (77890455955218) box17156_3_gram25 box17156_3_gram28
private theorem box17156_3_gram24_checked : box17156_3_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_3_gram24_run box17156_3_gram24_left_eq box17156_3_gram24_right_eq box17156_3_gram25_checked box17156_3_gram28_checked

def box17156_3_gram0 : Tree 12 := .split 5 0xa2767352a64251422140 1 6 (-113378073571005) box17156_3_gram1 box17156_3_gram24
private theorem box17156_3_gram0_checked : box17156_3_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_3_start = true :=
  Tree.checkToFrom_split_eq box17156_3_gram0_run box17156_3_gram0_left_eq box17156_3_gram0_right_eq box17156_3_gram1_checked box17156_3_gram24_checked

def box17156_3 : CoherenceTree 12 := .box box17156_3_gram0

theorem box17156_3_checked : box17156_3.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box17156_3_gram0)
    box17156_3_start_eq box17156_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
