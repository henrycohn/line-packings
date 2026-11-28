module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box17156_1_start : Option (Grid 12) := box17156_1_startRows.map Grid.ofRows
private theorem box17156_1_start_eq : (some (angleStart row17156Pattern row17156Cuts (204157319045446, 204526754952379))) = box17156_1_start := by decide +kernel

private def box17156_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_start.bind (run row17156Orientation.signs 4 0xa276a64251422140))).map Grid.toRows)
private def box17156_1_gram0_run0 : Option (Grid 12) := box17156_1_gram0_run0Rows.map Grid.ofRows
private theorem box17156_1_gram0_run0_eq : (box17156_1_start.bind (run row17156Orientation.signs 4 0xa276a64251422140)) = box17156_1_gram0_run0 := by decide +kernel

private theorem box17156_1_gram0_run : box17156_1_start.bind (run row17156Orientation.signs 4 0xa276a64251422140) = box17156_1_gram0_run0 :=
  box17156_1_gram0_run0_eq

private def box17156_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram0_run0 0 0 1 6 (-112005162850217) false).map Grid.toRows)
private def box17156_1_gram0_left : Option (Grid 12) := box17156_1_gram0_leftRows.map Grid.ofRows
private theorem box17156_1_gram0_left_eq : splitChild? row17156Orientation.signs box17156_1_gram0_run0 0 0 1 6 (-112005162850217) false = box17156_1_gram0_left := by decide +kernel

private def box17156_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram0_run0 0 0 1 6 (-112005162850217) true).map Grid.toRows)
private def box17156_1_gram0_right : Option (Grid 12) := box17156_1_gram0_rightRows.map Grid.ofRows
private theorem box17156_1_gram0_right_eq : splitChild? row17156Orientation.signs box17156_1_gram0_run0 0 0 1 6 (-112005162850217) true = box17156_1_gram0_right := by decide +kernel

private def box17156_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642))).map Grid.toRows)
private def box17156_1_gram1_run0 : Option (Grid 12) := box17156_1_gram1_run0Rows.map Grid.ofRows
private theorem box17156_1_gram1_run0_eq : (box17156_1_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642)) = box17156_1_gram1_run0 := by decide +kernel

private theorem box17156_1_gram1_run : box17156_1_gram0_left.bind (run row17156Orientation.signs 2 0xa276a642) = box17156_1_gram1_run0 :=
  box17156_1_gram1_run0_eq

private def box17156_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram1_run0 0 0 1 2 (76606091294552) false).map Grid.toRows)
private def box17156_1_gram1_left : Option (Grid 12) := box17156_1_gram1_leftRows.map Grid.ofRows
private theorem box17156_1_gram1_left_eq : splitChild? row17156Orientation.signs box17156_1_gram1_run0 0 0 1 2 (76606091294552) false = box17156_1_gram1_left := by decide +kernel

private def box17156_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram1_run0 0 0 1 2 (76606091294552) true).map Grid.toRows)
private def box17156_1_gram1_right : Option (Grid 12) := box17156_1_gram1_rightRows.map Grid.ofRows
private theorem box17156_1_gram1_right_eq : splitChild? row17156Orientation.signs box17156_1_gram1_run0 0 0 1 2 (76606091294552) true = box17156_1_gram1_right := by decide +kernel

private theorem box17156_1_gram2_run : box17156_1_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_1_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_1_gram1_left

private def box17156_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram1_left 0 0 1 6 (-158265958901298) false).map Grid.toRows)
private def box17156_1_gram2_left : Option (Grid 12) := box17156_1_gram2_leftRows.map Grid.ofRows
private theorem box17156_1_gram2_left_eq : splitChild? row17156Orientation.signs box17156_1_gram1_left 0 0 1 6 (-158265958901298) false = box17156_1_gram2_left := by decide +kernel

private def box17156_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram1_left 0 0 1 6 (-158265958901298) true).map Grid.toRows)
private def box17156_1_gram2_right : Option (Grid 12) := box17156_1_gram2_rightRows.map Grid.ofRows
private theorem box17156_1_gram2_right_eq : splitChild? row17156Orientation.signs box17156_1_gram1_left 0 0 1 6 (-158265958901298) true = box17156_1_gram2_right := by decide +kernel

private theorem box17156_1_gram3_run : box17156_1_gram2_left.bind (run row17156Orientation.signs 0 0x0) = box17156_1_gram2_left :=
  run_from_zero row17156Orientation.signs 0 box17156_1_gram2_left

private def box17156_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram2_left 0 0 1 2 (45643412762096) false).map Grid.toRows)
private def box17156_1_gram3_left : Option (Grid 12) := box17156_1_gram3_leftRows.map Grid.ofRows
private theorem box17156_1_gram3_left_eq : splitChild? row17156Orientation.signs box17156_1_gram2_left 0 0 1 2 (45643412762096) false = box17156_1_gram3_left := by decide +kernel

private def box17156_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram2_left 0 0 1 2 (45643412762096) true).map Grid.toRows)
private def box17156_1_gram3_right : Option (Grid 12) := box17156_1_gram3_rightRows.map Grid.ofRows
private theorem box17156_1_gram3_right_eq : splitChild? row17156Orientation.signs box17156_1_gram2_left 0 0 1 2 (45643412762096) true = box17156_1_gram3_right := by decide +kernel

private def box17156_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram3_left.bind (run row17156Orientation.signs 5 0x74969460403143213210))).map Grid.toRows)
private def box17156_1_gram4_run0 : Option (Grid 12) := box17156_1_gram4_run0Rows.map Grid.ofRows
private theorem box17156_1_gram4_run0_eq : (box17156_1_gram3_left.bind (run row17156Orientation.signs 5 0x74969460403143213210)) = box17156_1_gram4_run0 := by decide +kernel

private theorem box17156_1_gram4_run : box17156_1_gram3_left.bind (run row17156Orientation.signs 5 0x74969460403143213210) = box17156_1_gram4_run0 :=
  box17156_1_gram4_run0_eq

private def box17156_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram4_run0 0 0 1 6 (-181396356926839) false).map Grid.toRows)
private def box17156_1_gram4_left : Option (Grid 12) := box17156_1_gram4_leftRows.map Grid.ofRows
private theorem box17156_1_gram4_left_eq : splitChild? row17156Orientation.signs box17156_1_gram4_run0 0 0 1 6 (-181396356926839) false = box17156_1_gram4_left := by decide +kernel

private def box17156_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram4_run0 0 0 1 6 (-181396356926839) true).map Grid.toRows)
private def box17156_1_gram4_right : Option (Grid 12) := box17156_1_gram4_rightRows.map Grid.ofRows
private theorem box17156_1_gram4_right_eq : splitChild? row17156Orientation.signs box17156_1_gram4_run0 0 0 1 6 (-181396356926839) true = box17156_1_gram4_right := by decide +kernel

private def box17156_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram4_left.bind (run row17156Orientation.signs 32 0x90877086807686a4869384938073a6727062a64287a19871a271602121607364716470647462a142a271426140317421432160214021749094602160631032106021216071627062634160219160))).map Grid.toRows)
private def box17156_1_gram5_run0 : Option (Grid 12) := box17156_1_gram5_run0Rows.map Grid.ofRows
private theorem box17156_1_gram5_run0_eq : (box17156_1_gram4_left.bind (run row17156Orientation.signs 32 0x90877086807686a4869384938073a6727062a64287a19871a271602121607364716470647462a142a271426140317421432160214021749094602160631032106021216071627062634160219160)) = box17156_1_gram5_run0 := by decide +kernel

private def box17156_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram5_run0.bind (run row17156Orientation.signs 7 0x90877086807686a4869384938073))).map Grid.toRows)
private def box17156_1_gram5_run32 : Option (Grid 12) := box17156_1_gram5_run32Rows.map Grid.ofRows
private theorem box17156_1_gram5_run32_eq : (box17156_1_gram5_run0.bind (run row17156Orientation.signs 7 0x90877086807686a4869384938073)) = box17156_1_gram5_run32 := by decide +kernel

private theorem box17156_1_gram5_run : box17156_1_gram4_left.bind (run row17156Orientation.signs 39 0x90877086807686a4869384938073a6727062a64287a19871a271602121607364716470647462a142a271426140317421432160214021749094602160631032106021216071627062634160219160) = box17156_1_gram5_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x90877086807686a4869384938073a6727062a64287a19871a271602121607364716470647462a142a271426140317421432160214021749094602160631032106021216071627062634160219160 box17156_1_gram5_run0_eq (box17156_1_gram5_run32_eq)

def box17156_1_gram5 : Tree 12 := .close 39 0x90877086807686a4869384938073a6727062a64287a19871a271602121607364716470647462a142a271426140317421432160214021749094602160631032106021216071627062634160219160
private theorem box17156_1_gram5_checked : box17156_1_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_1_gram5_run (by decide +kernel)

private def box17156_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram4_right.bind (run row17156Orientation.signs 1 0x7164))).map Grid.toRows)
private def box17156_1_gram6_run0 : Option (Grid 12) := box17156_1_gram6_run0Rows.map Grid.ofRows
private theorem box17156_1_gram6_run0_eq : (box17156_1_gram4_right.bind (run row17156Orientation.signs 1 0x7164)) = box17156_1_gram6_run0 := by decide +kernel

private theorem box17156_1_gram6_run : box17156_1_gram4_right.bind (run row17156Orientation.signs 1 0x7164) = box17156_1_gram6_run0 :=
  box17156_1_gram6_run0_eq

private def box17156_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram6_run0 0 0 1 2 (30162073495868) false).map Grid.toRows)
private def box17156_1_gram6_left : Option (Grid 12) := box17156_1_gram6_leftRows.map Grid.ofRows
private theorem box17156_1_gram6_left_eq : splitChild? row17156Orientation.signs box17156_1_gram6_run0 0 0 1 2 (30162073495868) false = box17156_1_gram6_left := by decide +kernel

private def box17156_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram6_run0 0 0 1 2 (30162073495868) true).map Grid.toRows)
private def box17156_1_gram6_right : Option (Grid 12) := box17156_1_gram6_rightRows.map Grid.ofRows
private theorem box17156_1_gram6_right_eq : splitChild? row17156Orientation.signs box17156_1_gram6_run0 0 0 1 2 (30162073495868) true = box17156_1_gram6_right := by decide +kernel

private def box17156_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram6_left.bind (run row17156Orientation.signs 32 0x215454b3549354215321b3a8519791875187716487a1742174a67164ba43a672a27174a6a672a642a142a271a3217164a142a2717496a142a27194607162403143213210))).map Grid.toRows)
private def box17156_1_gram7_run0 : Option (Grid 12) := box17156_1_gram7_run0Rows.map Grid.ofRows
private theorem box17156_1_gram7_run0_eq : (box17156_1_gram6_left.bind (run row17156Orientation.signs 32 0x215454b3549354215321b3a8519791875187716487a1742174a67164ba43a672a27174a6a672a642a142a271a3217164a142a2717496a142a27194607162403143213210)) = box17156_1_gram7_run0 := by decide +kernel

private def box17156_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram7_run0.bind (run row17156Orientation.signs 2 0x215454b3))).map Grid.toRows)
private def box17156_1_gram7_run32 : Option (Grid 12) := box17156_1_gram7_run32Rows.map Grid.ofRows
private theorem box17156_1_gram7_run32_eq : (box17156_1_gram7_run0.bind (run row17156Orientation.signs 2 0x215454b3)) = box17156_1_gram7_run32 := by decide +kernel

private theorem box17156_1_gram7_run : box17156_1_gram6_left.bind (run row17156Orientation.signs 34 0x215454b3549354215321b3a8519791875187716487a1742174a67164ba43a672a27174a6a672a642a142a271a3217164a142a2717496a142a27194607162403143213210) = box17156_1_gram7_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0x215454b3549354215321b3a8519791875187716487a1742174a67164ba43a672a27174a6a672a642a142a271a3217164a142a2717496a142a27194607162403143213210 box17156_1_gram7_run0_eq (box17156_1_gram7_run32_eq)

def box17156_1_gram7 : Tree 12 := .close 34 0x215454b3549354215321b3a8519791875187716487a1742174a67164ba43a672a27174a6a672a642a142a271a3217164a142a2717496a142a27194607162403143213210
private theorem box17156_1_gram7_checked : box17156_1_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box17156_1_gram7_run (by decide +kernel)

private def box17156_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram6_right.bind (run row17156Orientation.signs 27 0x91839152815282a198718571a271923151979187518771648273a14287a1a27174217364716474327321716273526342432182303210))).map Grid.toRows)
private def box17156_1_gram8_run0 : Option (Grid 12) := box17156_1_gram8_run0Rows.map Grid.ofRows
private theorem box17156_1_gram8_run0_eq : (box17156_1_gram6_right.bind (run row17156Orientation.signs 27 0x91839152815282a198718571a271923151979187518771648273a14287a1a27174217364716474327321716273526342432182303210)) = box17156_1_gram8_run0 := by decide +kernel

private theorem box17156_1_gram8_run : box17156_1_gram6_right.bind (run row17156Orientation.signs 27 0x91839152815282a198718571a271923151979187518771648273a14287a1a27174217364716474327321716273526342432182303210) = box17156_1_gram8_run0 :=
  box17156_1_gram8_run0_eq

def box17156_1_gram8 : Tree 12 := .close 27 0x91839152815282a198718571a271923151979187518771648273a14287a1a27174217364716474327321716273526342432182303210
private theorem box17156_1_gram8_checked : box17156_1_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram8_run (by decide +kernel)

def box17156_1_gram6 : Tree 12 := .split 1 0x7164 1 2 (30162073495868) box17156_1_gram7 box17156_1_gram8
private theorem box17156_1_gram6_checked : box17156_1_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_1_gram6_run box17156_1_gram6_left_eq box17156_1_gram6_right_eq box17156_1_gram7_checked box17156_1_gram8_checked

def box17156_1_gram4 : Tree 12 := .split 5 0x74969460403143213210 1 6 (-181396356926839) box17156_1_gram5 box17156_1_gram6
private theorem box17156_1_gram4_checked : box17156_1_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram4_run box17156_1_gram4_left_eq box17156_1_gram4_right_eq box17156_1_gram5_checked box17156_1_gram6_checked

private def box17156_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_1_gram9_run0 : Option (Grid 12) := box17156_1_gram9_run0Rows.map Grid.ofRows
private theorem box17156_1_gram9_run0_eq : (box17156_1_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_1_gram9_run0 := by decide +kernel

private theorem box17156_1_gram9_run : box17156_1_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_1_gram9_run0 :=
  box17156_1_gram9_run0_eq

def box17156_1_gram9 : Tree 12 := .close 1 0x6021
private theorem box17156_1_gram9_checked : box17156_1_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram9_run (by decide +kernel)

def box17156_1_gram3 : Tree 12 := .split 0 0x0 1 2 (45643412762096) box17156_1_gram4 box17156_1_gram9
private theorem box17156_1_gram3_checked : box17156_1_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram3_run box17156_1_gram3_left_eq box17156_1_gram3_right_eq box17156_1_gram4_checked box17156_1_gram9_checked

private theorem box17156_1_gram10_run : box17156_1_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_1_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_1_gram2_right

private def box17156_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram2_right 0 0 1 2 (45643412762096) false).map Grid.toRows)
private def box17156_1_gram10_left : Option (Grid 12) := box17156_1_gram10_leftRows.map Grid.ofRows
private theorem box17156_1_gram10_left_eq : splitChild? row17156Orientation.signs box17156_1_gram2_right 0 0 1 2 (45643412762096) false = box17156_1_gram10_left := by decide +kernel

private def box17156_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram2_right 0 0 1 2 (45643412762096) true).map Grid.toRows)
private def box17156_1_gram10_right : Option (Grid 12) := box17156_1_gram10_rightRows.map Grid.ofRows
private theorem box17156_1_gram10_right_eq : splitChild? row17156Orientation.signs box17156_1_gram2_right 0 0 1 2 (45643412762096) true = box17156_1_gram10_right := by decide +kernel

private def box17156_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram10_left.bind (run row17156Orientation.signs 6 0x716474969460403143213210))).map Grid.toRows)
private def box17156_1_gram11_run0 : Option (Grid 12) := box17156_1_gram11_run0Rows.map Grid.ofRows
private theorem box17156_1_gram11_run0_eq : (box17156_1_gram10_left.bind (run row17156Orientation.signs 6 0x716474969460403143213210)) = box17156_1_gram11_run0 := by decide +kernel

private theorem box17156_1_gram11_run : box17156_1_gram10_left.bind (run row17156Orientation.signs 6 0x716474969460403143213210) = box17156_1_gram11_run0 :=
  box17156_1_gram11_run0_eq

private def box17156_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram11_run0 0 0 1 6 (-135135560875758) false).map Grid.toRows)
private def box17156_1_gram11_left : Option (Grid 12) := box17156_1_gram11_leftRows.map Grid.ofRows
private theorem box17156_1_gram11_left_eq : splitChild? row17156Orientation.signs box17156_1_gram11_run0 0 0 1 6 (-135135560875758) false = box17156_1_gram11_left := by decide +kernel

private def box17156_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram11_run0 0 0 1 6 (-135135560875758) true).map Grid.toRows)
private def box17156_1_gram11_right : Option (Grid 12) := box17156_1_gram11_rightRows.map Grid.ofRows
private theorem box17156_1_gram11_right_eq : splitChild? row17156Orientation.signs box17156_1_gram11_run0 0 0 1 6 (-135135560875758) true = box17156_1_gram11_right := by decide +kernel

private def box17156_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram11_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_1_gram12_run0 : Option (Grid 12) := box17156_1_gram12_run0Rows.map Grid.ofRows
private theorem box17156_1_gram12_run0_eq : (box17156_1_gram11_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_1_gram12_run0 := by decide +kernel

private theorem box17156_1_gram12_run : box17156_1_gram11_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_1_gram12_run0 :=
  box17156_1_gram12_run0_eq

private def box17156_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram12_run0 0 0 1 2 (30162073495868) false).map Grid.toRows)
private def box17156_1_gram12_left : Option (Grid 12) := box17156_1_gram12_leftRows.map Grid.ofRows
private theorem box17156_1_gram12_left_eq : splitChild? row17156Orientation.signs box17156_1_gram12_run0 0 0 1 2 (30162073495868) false = box17156_1_gram12_left := by decide +kernel

private def box17156_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram12_run0 0 0 1 2 (30162073495868) true).map Grid.toRows)
private def box17156_1_gram12_right : Option (Grid 12) := box17156_1_gram12_rightRows.map Grid.ofRows
private theorem box17156_1_gram12_right_eq : splitChild? row17156Orientation.signs box17156_1_gram12_run0 0 0 1 2 (30162073495868) true = box17156_1_gram12_right := by decide +kernel

private def box17156_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram12_left.bind (run row17156Orientation.signs 9 0xa672a281a62182a7a14287a1a27171628210))).map Grid.toRows)
private def box17156_1_gram13_run0 : Option (Grid 12) := box17156_1_gram13_run0Rows.map Grid.ofRows
private theorem box17156_1_gram13_run0_eq : (box17156_1_gram12_left.bind (run row17156Orientation.signs 9 0xa672a281a62182a7a14287a1a27171628210)) = box17156_1_gram13_run0 := by decide +kernel

private theorem box17156_1_gram13_run : box17156_1_gram12_left.bind (run row17156Orientation.signs 9 0xa672a281a62182a7a14287a1a27171628210) = box17156_1_gram13_run0 :=
  box17156_1_gram13_run0_eq

def box17156_1_gram13 : Tree 12 := .close 9 0xa672a281a62182a7a14287a1a27171628210
private theorem box17156_1_gram13_checked : box17156_1_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box17156_1_gram13_run (by decide +kernel)

private def box17156_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram12_right.bind (run row17156Orientation.signs 30 0x82b5b28382a18571a271712051977164a142703287a1a2717421716482b3b2439143736274909460b3a873a8ba437162a342a2716341432140213210))).map Grid.toRows)
private def box17156_1_gram14_run0 : Option (Grid 12) := box17156_1_gram14_run0Rows.map Grid.ofRows
private theorem box17156_1_gram14_run0_eq : (box17156_1_gram12_right.bind (run row17156Orientation.signs 30 0x82b5b28382a18571a271712051977164a142703287a1a2717421716482b3b2439143736274909460b3a873a8ba437162a342a2716341432140213210)) = box17156_1_gram14_run0 := by decide +kernel

private theorem box17156_1_gram14_run : box17156_1_gram12_right.bind (run row17156Orientation.signs 30 0x82b5b28382a18571a271712051977164a142703287a1a2717421716482b3b2439143736274909460b3a873a8ba437162a342a2716341432140213210) = box17156_1_gram14_run0 :=
  box17156_1_gram14_run0_eq

def box17156_1_gram14 : Tree 12 := .close 30 0x82b5b28382a18571a271712051977164a142703287a1a2717421716482b3b2439143736274909460b3a873a8ba437162a342a2716341432140213210
private theorem box17156_1_gram14_checked : box17156_1_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram14_run (by decide +kernel)

def box17156_1_gram12 : Tree 12 := .split 1 0x7162 1 2 (30162073495868) box17156_1_gram13 box17156_1_gram14
private theorem box17156_1_gram12_checked : box17156_1_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram12_run box17156_1_gram12_left_eq box17156_1_gram12_right_eq box17156_1_gram13_checked box17156_1_gram14_checked

private def box17156_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram11_right.bind (run row17156Orientation.signs 9 0x62a7a621a276a672a671a271a2767162a641))).map Grid.toRows)
private def box17156_1_gram15_run0 : Option (Grid 12) := box17156_1_gram15_run0Rows.map Grid.ofRows
private theorem box17156_1_gram15_run0_eq : (box17156_1_gram11_right.bind (run row17156Orientation.signs 9 0x62a7a621a276a672a671a271a2767162a641)) = box17156_1_gram15_run0 := by decide +kernel

private theorem box17156_1_gram15_run : box17156_1_gram11_right.bind (run row17156Orientation.signs 9 0x62a7a621a276a672a671a271a2767162a641) = box17156_1_gram15_run0 :=
  box17156_1_gram15_run0_eq

def box17156_1_gram15 : Tree 12 := .close 9 0x62a7a621a276a672a671a271a2767162a641
private theorem box17156_1_gram15_checked : box17156_1_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram15_run (by decide +kernel)

def box17156_1_gram11 : Tree 12 := .split 6 0x716474969460403143213210 1 6 (-135135560875758) box17156_1_gram12 box17156_1_gram15
private theorem box17156_1_gram11_checked : box17156_1_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram11_run box17156_1_gram11_left_eq box17156_1_gram11_right_eq box17156_1_gram12_checked box17156_1_gram15_checked

private def box17156_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram10_right.bind (run row17156Orientation.signs 32 0x21b5b2a4ba64a26451a2a672a271a251a521a5b871a851a7859751979187518787959875a5b88597987598718571a52151979187ba43a572a34287a1a27171207094716474909460432140213210))).map Grid.toRows)
private def box17156_1_gram16_run0 : Option (Grid 12) := box17156_1_gram16_run0Rows.map Grid.ofRows
private theorem box17156_1_gram16_run0_eq : (box17156_1_gram10_right.bind (run row17156Orientation.signs 32 0x21b5b2a4ba64a26451a2a672a271a251a521a5b871a851a7859751979187518787959875a5b88597987598718571a52151979187ba43a572a34287a1a27171207094716474909460432140213210)) = box17156_1_gram16_run0 := by decide +kernel

private def box17156_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram16_run0.bind (run row17156Orientation.signs 7 0x21b5b2a4ba64a26451a2a672a271))).map Grid.toRows)
private def box17156_1_gram16_run32 : Option (Grid 12) := box17156_1_gram16_run32Rows.map Grid.ofRows
private theorem box17156_1_gram16_run32_eq : (box17156_1_gram16_run0.bind (run row17156Orientation.signs 7 0x21b5b2a4ba64a26451a2a672a271)) = box17156_1_gram16_run32 := by decide +kernel

private theorem box17156_1_gram16_run : box17156_1_gram10_right.bind (run row17156Orientation.signs 39 0x21b5b2a4ba64a26451a2a672a271a251a521a5b871a851a7859751979187518787959875a5b88597987598718571a52151979187ba43a572a34287a1a27171207094716474909460432140213210) = box17156_1_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x21b5b2a4ba64a26451a2a672a271a251a521a5b871a851a7859751979187518787959875a5b88597987598718571a52151979187ba43a572a34287a1a27171207094716474909460432140213210 box17156_1_gram16_run0_eq (box17156_1_gram16_run32_eq)

def box17156_1_gram16 : Tree 12 := .close 39 0x21b5b2a4ba64a26451a2a672a271a251a521a5b871a851a7859751979187518787959875a5b88597987598718571a52151979187ba43a572a34287a1a27171207094716474909460432140213210
private theorem box17156_1_gram16_checked : box17156_1_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram16_run (by decide +kernel)

def box17156_1_gram10 : Tree 12 := .split 0 0x0 1 2 (45643412762096) box17156_1_gram11 box17156_1_gram16
private theorem box17156_1_gram10_checked : box17156_1_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_1_gram10_run box17156_1_gram10_left_eq box17156_1_gram10_right_eq box17156_1_gram11_checked box17156_1_gram16_checked

def box17156_1_gram2 : Tree 12 := .split 0 0x0 1 6 (-158265958901298) box17156_1_gram3 box17156_1_gram10
private theorem box17156_1_gram2_checked : box17156_1_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram2_run box17156_1_gram2_left_eq box17156_1_gram2_right_eq box17156_1_gram3_checked box17156_1_gram10_checked

private def box17156_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram1_right.bind (run row17156Orientation.signs 32 0xa1878795978571859875716481936172915287a198718571712051979187518771649243617287a1987194602130742071203210716470646142432140217490946021303210402121303210))).map Grid.toRows)
private def box17156_1_gram17_run0 : Option (Grid 12) := box17156_1_gram17_run0Rows.map Grid.ofRows
private theorem box17156_1_gram17_run0_eq : (box17156_1_gram1_right.bind (run row17156Orientation.signs 32 0xa1878795978571859875716481936172915287a198718571712051979187518771649243617287a1987194602130742071203210716470646142432140217490946021303210402121303210)) = box17156_1_gram17_run0 := by decide +kernel

private def box17156_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram17_run0.bind (run row17156Orientation.signs 6 0xa18787959785718598757164))).map Grid.toRows)
private def box17156_1_gram17_run32 : Option (Grid 12) := box17156_1_gram17_run32Rows.map Grid.ofRows
private theorem box17156_1_gram17_run32_eq : (box17156_1_gram17_run0.bind (run row17156Orientation.signs 6 0xa18787959785718598757164)) = box17156_1_gram17_run32 := by decide +kernel

private theorem box17156_1_gram17_run : box17156_1_gram1_right.bind (run row17156Orientation.signs 38 0xa1878795978571859875716481936172915287a198718571712051979187518771649243617287a1987194602130742071203210716470646142432140217490946021303210402121303210) = box17156_1_gram17_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0xa1878795978571859875716481936172915287a198718571712051979187518771649243617287a1987194602130742071203210716470646142432140217490946021303210402121303210 box17156_1_gram17_run0_eq (box17156_1_gram17_run32_eq)

def box17156_1_gram17 : Tree 12 := .close 38 0xa1878795978571859875716481936172915287a198718571712051979187518771649243617287a1987194602130742071203210716470646142432140217490946021303210402121303210
private theorem box17156_1_gram17_checked : box17156_1_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram17_run (by decide +kernel)

def box17156_1_gram1 : Tree 12 := .split 2 0xa276a642 1 2 (76606091294552) box17156_1_gram2 box17156_1_gram17
private theorem box17156_1_gram1_checked : box17156_1_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram1_run box17156_1_gram1_left_eq box17156_1_gram1_right_eq box17156_1_gram2_checked box17156_1_gram17_checked

private def box17156_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram0_right.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276b164a641))).map Grid.toRows)
private def box17156_1_gram18_run0 : Option (Grid 12) := box17156_1_gram18_run0Rows.map Grid.ofRows
private theorem box17156_1_gram18_run0_eq : (box17156_1_gram0_right.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276b164a641)) = box17156_1_gram18_run0 := by decide +kernel

private theorem box17156_1_gram18_run : box17156_1_gram0_right.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276b164a641) = box17156_1_gram18_run0 :=
  box17156_1_gram18_run0_eq

private def box17156_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram18_run0 0 0 1 2 (77004252270090) false).map Grid.toRows)
private def box17156_1_gram18_left : Option (Grid 12) := box17156_1_gram18_leftRows.map Grid.ofRows
private theorem box17156_1_gram18_left_eq : splitChild? row17156Orientation.signs box17156_1_gram18_run0 0 0 1 2 (77004252270090) false = box17156_1_gram18_left := by decide +kernel

private def box17156_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram18_run0 0 0 1 2 (77004252270090) true).map Grid.toRows)
private def box17156_1_gram18_right : Option (Grid 12) := box17156_1_gram18_rightRows.map Grid.ofRows
private theorem box17156_1_gram18_right_eq : splitChild? row17156Orientation.signs box17156_1_gram18_run0 0 0 1 2 (77004252270090) true = box17156_1_gram18_right := by decide +kernel

private def box17156_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram18_left.bind (run row17156Orientation.signs 16 0xa276a672a641a27661a4a672a276a672a641a27661a4a6724310a276a6724021))).map Grid.toRows)
private def box17156_1_gram19_run0 : Option (Grid 12) := box17156_1_gram19_run0Rows.map Grid.ofRows
private theorem box17156_1_gram19_run0_eq : (box17156_1_gram18_left.bind (run row17156Orientation.signs 16 0xa276a672a641a27661a4a672a276a672a641a27661a4a6724310a276a6724021)) = box17156_1_gram19_run0 := by decide +kernel

private theorem box17156_1_gram19_run : box17156_1_gram18_left.bind (run row17156Orientation.signs 16 0xa276a672a641a27661a4a672a276a672a641a27661a4a6724310a276a6724021) = box17156_1_gram19_run0 :=
  box17156_1_gram19_run0_eq

private def box17156_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram19_run0 0 0 1 6 (-70895383344982) false).map Grid.toRows)
private def box17156_1_gram19_left : Option (Grid 12) := box17156_1_gram19_leftRows.map Grid.ofRows
private theorem box17156_1_gram19_left_eq : splitChild? row17156Orientation.signs box17156_1_gram19_run0 0 0 1 6 (-70895383344982) false = box17156_1_gram19_left := by decide +kernel

private def box17156_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_1_gram19_run0 0 0 1 6 (-70895383344982) true).map Grid.toRows)
private def box17156_1_gram19_right : Option (Grid 12) := box17156_1_gram19_rightRows.map Grid.ofRows
private theorem box17156_1_gram19_right_eq : splitChild? row17156Orientation.signs box17156_1_gram19_run0 0 0 1 6 (-70895383344982) true = box17156_1_gram19_right := by decide +kernel

private def box17156_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram19_left.bind (run row17156Orientation.signs 27 0x6321613063103210219692b5b96391639243914363416031432194603240b3a863414031a321432132b6a276b2a4ba614361a6416310))).map Grid.toRows)
private def box17156_1_gram20_run0 : Option (Grid 12) := box17156_1_gram20_run0Rows.map Grid.ofRows
private theorem box17156_1_gram20_run0_eq : (box17156_1_gram19_left.bind (run row17156Orientation.signs 27 0x6321613063103210219692b5b96391639243914363416031432194603240b3a863414031a321432132b6a276b2a4ba614361a6416310)) = box17156_1_gram20_run0 := by decide +kernel

private theorem box17156_1_gram20_run : box17156_1_gram19_left.bind (run row17156Orientation.signs 27 0x6321613063103210219692b5b96391639243914363416031432194603240b3a863414031a321432132b6a276b2a4ba614361a6416310) = box17156_1_gram20_run0 :=
  box17156_1_gram20_run0_eq

def box17156_1_gram20 : Tree 12 := .close 27 0x6321613063103210219692b5b96391639243914363416031432194603240b3a863414031a321432132b6a276b2a4ba614361a6416310
private theorem box17156_1_gram20_checked : box17156_1_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_1_gram20_run (by decide +kernel)

private def box17156_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram19_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_1_gram21_run0 : Option (Grid 12) := box17156_1_gram21_run0Rows.map Grid.ofRows
private theorem box17156_1_gram21_run0_eq : (box17156_1_gram19_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_1_gram21_run0 := by decide +kernel

private theorem box17156_1_gram21_run : box17156_1_gram19_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_1_gram21_run0 :=
  box17156_1_gram21_run0_eq

def box17156_1_gram21 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_1_gram21_checked : box17156_1_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram21_run (by decide +kernel)

def box17156_1_gram19 : Tree 12 := .split 16 0xa276a672a641a27661a4a672a276a672a641a27661a4a6724310a276a6724021 1 6 (-70895383344982) box17156_1_gram20 box17156_1_gram21
private theorem box17156_1_gram19_checked : box17156_1_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box17156_1_gram19_run box17156_1_gram19_left_eq box17156_1_gram19_right_eq box17156_1_gram20_checked box17156_1_gram21_checked

private def box17156_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_1_gram18_right.bind (run row17156Orientation.signs 24 0x9163639191606310918761a4716487a1a671742071209164716470644021749094602130321061a4a672402121303210))).map Grid.toRows)
private def box17156_1_gram22_run0 : Option (Grid 12) := box17156_1_gram22_run0Rows.map Grid.ofRows
private theorem box17156_1_gram22_run0_eq : (box17156_1_gram18_right.bind (run row17156Orientation.signs 24 0x9163639191606310918761a4716487a1a671742071209164716470644021749094602130321061a4a672402121303210)) = box17156_1_gram22_run0 := by decide +kernel

private theorem box17156_1_gram22_run : box17156_1_gram18_right.bind (run row17156Orientation.signs 24 0x9163639191606310918761a4716487a1a671742071209164716470644021749094602130321061a4a672402121303210) = box17156_1_gram22_run0 :=
  box17156_1_gram22_run0_eq

def box17156_1_gram22 : Tree 12 := .close 24 0x9163639191606310918761a4716487a1a671742071209164716470644021749094602130321061a4a672402121303210
private theorem box17156_1_gram22_checked : box17156_1_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box17156_1_gram22_run (by decide +kernel)

def box17156_1_gram18 : Tree 12 := .split 9 0xa276a672a276a672a276a672a276b164a641 1 2 (77004252270090) box17156_1_gram19 box17156_1_gram22
private theorem box17156_1_gram18_checked : box17156_1_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_1_gram18_run box17156_1_gram18_left_eq box17156_1_gram18_right_eq box17156_1_gram19_checked box17156_1_gram22_checked

def box17156_1_gram0 : Tree 12 := .split 4 0xa276a64251422140 1 6 (-112005162850217) box17156_1_gram1 box17156_1_gram18
private theorem box17156_1_gram0_checked : box17156_1_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_1_start = true :=
  Tree.checkToFrom_split_eq box17156_1_gram0_run box17156_1_gram0_left_eq box17156_1_gram0_right_eq box17156_1_gram1_checked box17156_1_gram18_checked

def box17156_1 : CoherenceTree 12 := .box box17156_1_gram0

theorem box17156_1_checked : box17156_1.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box17156_1_gram0)
    box17156_1_start_eq box17156_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
