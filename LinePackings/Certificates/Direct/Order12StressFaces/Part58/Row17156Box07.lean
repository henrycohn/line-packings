module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17156_7_start : Option (Grid 12) := box17156_7_startRows.map Grid.ofRows
private theorem box17156_7_start_eq : (some (angleStart row17156Pattern row17156Cuts (206373934487043, 206743370393976))) = box17156_7_start := by decide +kernel

private def box17156_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_start.bind (run row17156Orientation.signs 3 0x735251422140))).map Grid.toRows)
private def box17156_7_gram0_run0 : Option (Grid 12) := box17156_7_gram0_run0Rows.map Grid.ofRows
private theorem box17156_7_gram0_run0_eq : (box17156_7_start.bind (run row17156Orientation.signs 3 0x735251422140)) = box17156_7_gram0_run0 := by decide +kernel

private theorem box17156_7_gram0_run : box17156_7_start.bind (run row17156Orientation.signs 3 0x735251422140) = box17156_7_gram0_run0 :=
  box17156_7_gram0_run0_eq

private def box17156_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram0_run0 0 0 1 6 (-116139792878994) false).map Grid.toRows)
private def box17156_7_gram0_left : Option (Grid 12) := box17156_7_gram0_leftRows.map Grid.ofRows
private theorem box17156_7_gram0_left_eq : splitChild? row17156Orientation.signs box17156_7_gram0_run0 0 0 1 6 (-116139792878994) false = box17156_7_gram0_left := by decide +kernel

private def box17156_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram0_run0 0 0 1 6 (-116139792878994) true).map Grid.toRows)
private def box17156_7_gram0_right : Option (Grid 12) := box17156_7_gram0_rightRows.map Grid.ofRows
private theorem box17156_7_gram0_right_eq : splitChild? row17156Orientation.signs box17156_7_gram0_run0 0 0 1 6 (-116139792878994) true = box17156_7_gram0_right := by decide +kernel

private def box17156_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642))).map Grid.toRows)
private def box17156_7_gram1_run0 : Option (Grid 12) := box17156_7_gram1_run0Rows.map Grid.ofRows
private theorem box17156_7_gram1_run0_eq : (box17156_7_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642)) = box17156_7_gram1_run0 := by decide +kernel

private theorem box17156_7_gram1_run : box17156_7_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642) = box17156_7_gram1_run0 :=
  box17156_7_gram1_run0_eq

private def box17156_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_run0 0 0 1 2 (77024599450168) false).map Grid.toRows)
private def box17156_7_gram1_left : Option (Grid 12) := box17156_7_gram1_leftRows.map Grid.ofRows
private theorem box17156_7_gram1_left_eq : splitChild? row17156Orientation.signs box17156_7_gram1_run0 0 0 1 2 (77024599450168) false = box17156_7_gram1_left := by decide +kernel

private def box17156_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_run0 0 0 1 2 (77024599450168) true).map Grid.toRows)
private def box17156_7_gram1_right : Option (Grid 12) := box17156_7_gram1_rightRows.map Grid.ofRows
private theorem box17156_7_gram1_right_eq : splitChild? row17156Orientation.signs box17156_7_gram1_run0 0 0 1 2 (77024599450168) true = box17156_7_gram1_right := by decide +kernel

private theorem box17156_7_gram2_run : box17156_7_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram1_left

private def box17156_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_left 0 0 1 6 (-161441581636485) false).map Grid.toRows)
private def box17156_7_gram2_left : Option (Grid 12) := box17156_7_gram2_leftRows.map Grid.ofRows
private theorem box17156_7_gram2_left_eq : splitChild? row17156Orientation.signs box17156_7_gram1_left 0 0 1 6 (-161441581636485) false = box17156_7_gram2_left := by decide +kernel

private def box17156_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_left 0 0 1 6 (-161441581636485) true).map Grid.toRows)
private def box17156_7_gram2_right : Option (Grid 12) := box17156_7_gram2_rightRows.map Grid.ofRows
private theorem box17156_7_gram2_right_eq : splitChild? row17156Orientation.signs box17156_7_gram1_left 0 0 1 6 (-161441581636485) true = box17156_7_gram2_right := by decide +kernel

private theorem box17156_7_gram3_run : box17156_7_gram2_left.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram2_left :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram2_left

private def box17156_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram2_left 0 0 1 2 (47430555502447) false).map Grid.toRows)
private def box17156_7_gram3_left : Option (Grid 12) := box17156_7_gram3_leftRows.map Grid.ofRows
private theorem box17156_7_gram3_left_eq : splitChild? row17156Orientation.signs box17156_7_gram2_left 0 0 1 2 (47430555502447) false = box17156_7_gram3_left := by decide +kernel

private def box17156_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram2_left 0 0 1 2 (47430555502447) true).map Grid.toRows)
private def box17156_7_gram3_right : Option (Grid 12) := box17156_7_gram3_rightRows.map Grid.ofRows
private theorem box17156_7_gram3_right_eq : splitChild? row17156Orientation.signs box17156_7_gram2_left 0 0 1 2 (47430555502447) true = box17156_7_gram3_right := by decide +kernel

private theorem box17156_7_gram4_run : box17156_7_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram3_left

private def box17156_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram3_left 0 0 1 6 (-184092476015231) false).map Grid.toRows)
private def box17156_7_gram4_left : Option (Grid 12) := box17156_7_gram4_leftRows.map Grid.ofRows
private theorem box17156_7_gram4_left_eq : splitChild? row17156Orientation.signs box17156_7_gram3_left 0 0 1 6 (-184092476015231) false = box17156_7_gram4_left := by decide +kernel

private def box17156_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram3_left 0 0 1 6 (-184092476015231) true).map Grid.toRows)
private def box17156_7_gram4_right : Option (Grid 12) := box17156_7_gram4_rightRows.map Grid.ofRows
private theorem box17156_7_gram4_right_eq : splitChild? row17156Orientation.signs box17156_7_gram3_left 0 0 1 6 (-184092476015231) true = box17156_7_gram4_right := by decide +kernel

private def box17156_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_7_gram5_run0 : Option (Grid 12) := box17156_7_gram5_run0Rows.map Grid.ofRows
private theorem box17156_7_gram5_run0_eq : (box17156_7_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_7_gram5_run0 := by decide +kernel

private theorem box17156_7_gram5_run : box17156_7_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_7_gram5_run0 :=
  box17156_7_gram5_run0_eq

def box17156_7_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_7_gram5_checked : box17156_7_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram5_run (by decide +kernel)

private def box17156_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram4_right.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_7_gram6_run0 : Option (Grid 12) := box17156_7_gram6_run0Rows.map Grid.ofRows
private theorem box17156_7_gram6_run0_eq : (box17156_7_gram4_right.bind (run row17156Orientation.signs 1 0x7162)) = box17156_7_gram6_run0 := by decide +kernel

private theorem box17156_7_gram6_run : box17156_7_gram4_right.bind (run row17156Orientation.signs 1 0x7162) = box17156_7_gram6_run0 :=
  box17156_7_gram6_run0_eq

private def box17156_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram6_run0 0 0 1 2 (34288578487613) false).map Grid.toRows)
private def box17156_7_gram6_left : Option (Grid 12) := box17156_7_gram6_leftRows.map Grid.ofRows
private theorem box17156_7_gram6_left_eq : splitChild? row17156Orientation.signs box17156_7_gram6_run0 0 0 1 2 (34288578487613) false = box17156_7_gram6_left := by decide +kernel

private def box17156_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram6_run0 0 0 1 2 (34288578487613) true).map Grid.toRows)
private def box17156_7_gram6_right : Option (Grid 12) := box17156_7_gram6_rightRows.map Grid.ofRows
private theorem box17156_7_gram6_right_eq : splitChild? row17156Orientation.signs box17156_7_gram6_run0 0 0 1 2 (34288578487613) true = box17156_7_gram6_right := by decide +kernel

private def box17156_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210))).map Grid.toRows)
private def box17156_7_gram7_run0 : Option (Grid 12) := box17156_7_gram7_run0Rows.map Grid.ofRows
private theorem box17156_7_gram7_run0_eq : (box17156_7_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210)) = box17156_7_gram7_run0 := by decide +kernel

private theorem box17156_7_gram7_run : box17156_7_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210) = box17156_7_gram7_run0 :=
  box17156_7_gram7_run0_eq

private def box17156_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram7_run0 0 0 1 6 (-172767028825858) false).map Grid.toRows)
private def box17156_7_gram7_left : Option (Grid 12) := box17156_7_gram7_leftRows.map Grid.ofRows
private theorem box17156_7_gram7_left_eq : splitChild? row17156Orientation.signs box17156_7_gram7_run0 0 0 1 6 (-172767028825858) false = box17156_7_gram7_left := by decide +kernel

private def box17156_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram7_run0 0 0 1 6 (-172767028825858) true).map Grid.toRows)
private def box17156_7_gram7_right : Option (Grid 12) := box17156_7_gram7_rightRows.map Grid.ofRows
private theorem box17156_7_gram7_right_eq : splitChild? row17156Orientation.signs box17156_7_gram7_run0 0 0 1 6 (-172767028825858) true = box17156_7_gram7_right := by decide +kernel

private def box17156_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram7_left.bind (run row17156Orientation.signs 31 0x10b8b0978097908770b6b975b7838073b743b043b06287a198717321b3a8736471647064ba437462a342a142a27140217490716270624261634160219160))).map Grid.toRows)
private def box17156_7_gram8_run0 : Option (Grid 12) := box17156_7_gram8_run0Rows.map Grid.ofRows
private theorem box17156_7_gram8_run0_eq : (box17156_7_gram7_left.bind (run row17156Orientation.signs 31 0x10b8b0978097908770b6b975b7838073b743b043b06287a198717321b3a8736471647064ba437462a342a142a27140217490716270624261634160219160)) = box17156_7_gram8_run0 := by decide +kernel

private theorem box17156_7_gram8_run : box17156_7_gram7_left.bind (run row17156Orientation.signs 31 0x10b8b0978097908770b6b975b7838073b743b043b06287a198717321b3a8736471647064ba437462a342a142a27140217490716270624261634160219160) = box17156_7_gram8_run0 :=
  box17156_7_gram8_run0_eq

def box17156_7_gram8 : Tree 12 := .close 31 0x10b8b0978097908770b6b975b7838073b743b043b06287a198717321b3a8736471647064ba437462a342a142a27140217490716270624261634160219160
private theorem box17156_7_gram8_checked : box17156_7_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram8_run (by decide +kernel)

private def box17156_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram7_right.bind (run row17156Orientation.signs 28 0x215454b3519391835182813282a1987154215321b3a882a7519791875187ba43a342a14287a1a27171647421a32174a6a672a142a2717164))).map Grid.toRows)
private def box17156_7_gram9_run0 : Option (Grid 12) := box17156_7_gram9_run0Rows.map Grid.ofRows
private theorem box17156_7_gram9_run0_eq : (box17156_7_gram7_right.bind (run row17156Orientation.signs 28 0x215454b3519391835182813282a1987154215321b3a882a7519791875187ba43a342a14287a1a27171647421a32174a6a672a142a2717164)) = box17156_7_gram9_run0 := by decide +kernel

private theorem box17156_7_gram9_run : box17156_7_gram7_right.bind (run row17156Orientation.signs 28 0x215454b3519391835182813282a1987154215321b3a882a7519791875187ba43a342a14287a1a27171647421a32174a6a672a142a2717164) = box17156_7_gram9_run0 :=
  box17156_7_gram9_run0_eq

def box17156_7_gram9 : Tree 12 := .close 28 0x215454b3519391835182813282a1987154215321b3a882a7519791875187ba43a342a14287a1a27171647421a32174a6a672a142a2717164
private theorem box17156_7_gram9_checked : box17156_7_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram9_run (by decide +kernel)

def box17156_7_gram7 : Tree 12 := .split 8 0x74969460716240314321602182103210 1 6 (-172767028825858) box17156_7_gram8 box17156_7_gram9
private theorem box17156_7_gram7_checked : box17156_7_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram7_run box17156_7_gram7_left_eq box17156_7_gram7_right_eq box17156_7_gram8_checked box17156_7_gram9_checked

private def box17156_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram6_right.bind (run row17156Orientation.signs 26 0xb15454b3b15254215321b3a8519791875187b2a487a19871a2717164ba43a342a142a27174217164716274324261732143213210))).map Grid.toRows)
private def box17156_7_gram10_run0 : Option (Grid 12) := box17156_7_gram10_run0Rows.map Grid.ofRows
private theorem box17156_7_gram10_run0_eq : (box17156_7_gram6_right.bind (run row17156Orientation.signs 26 0xb15454b3b15254215321b3a8519791875187b2a487a19871a2717164ba43a342a142a27174217164716274324261732143213210)) = box17156_7_gram10_run0 := by decide +kernel

private theorem box17156_7_gram10_run : box17156_7_gram6_right.bind (run row17156Orientation.signs 26 0xb15454b3b15254215321b3a8519791875187b2a487a19871a2717164ba43a342a142a27174217164716274324261732143213210) = box17156_7_gram10_run0 :=
  box17156_7_gram10_run0_eq

def box17156_7_gram10 : Tree 12 := .close 26 0xb15454b3b15254215321b3a8519791875187b2a487a19871a2717164ba43a342a142a27174217164716274324261732143213210
private theorem box17156_7_gram10_checked : box17156_7_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram10_run (by decide +kernel)

def box17156_7_gram6 : Tree 12 := .split 1 0x7162 1 2 (34288578487613) box17156_7_gram7 box17156_7_gram10
private theorem box17156_7_gram6_checked : box17156_7_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram6_run box17156_7_gram6_left_eq box17156_7_gram6_right_eq box17156_7_gram7_checked box17156_7_gram10_checked

def box17156_7_gram4 : Tree 12 := .split 0 0x0 1 6 (-184092476015231) box17156_7_gram5 box17156_7_gram6
private theorem box17156_7_gram4_checked : box17156_7_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram4_run box17156_7_gram4_left_eq box17156_7_gram4_right_eq box17156_7_gram5_checked box17156_7_gram6_checked

private def box17156_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_7_gram11_run0 : Option (Grid 12) := box17156_7_gram11_run0Rows.map Grid.ofRows
private theorem box17156_7_gram11_run0_eq : (box17156_7_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_7_gram11_run0 := by decide +kernel

private theorem box17156_7_gram11_run : box17156_7_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_7_gram11_run0 :=
  box17156_7_gram11_run0_eq

def box17156_7_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_7_gram11_checked : box17156_7_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram11_run (by decide +kernel)

def box17156_7_gram3 : Tree 12 := .split 0 0x0 1 2 (47430555502447) box17156_7_gram4 box17156_7_gram11
private theorem box17156_7_gram3_checked : box17156_7_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram3_run box17156_7_gram3_left_eq box17156_7_gram3_right_eq box17156_7_gram4_checked box17156_7_gram11_checked

private theorem box17156_7_gram12_run : box17156_7_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram2_right

private def box17156_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram2_right 0 0 1 2 (49085600461474) false).map Grid.toRows)
private def box17156_7_gram12_left : Option (Grid 12) := box17156_7_gram12_leftRows.map Grid.ofRows
private theorem box17156_7_gram12_left_eq : splitChild? row17156Orientation.signs box17156_7_gram2_right 0 0 1 2 (49085600461474) false = box17156_7_gram12_left := by decide +kernel

private def box17156_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram2_right 0 0 1 2 (49085600461474) true).map Grid.toRows)
private def box17156_7_gram12_right : Option (Grid 12) := box17156_7_gram12_rightRows.map Grid.ofRows
private theorem box17156_7_gram12_right_eq : splitChild? row17156Orientation.signs box17156_7_gram2_right 0 0 1 2 (49085600461474) true = box17156_7_gram12_right := by decide +kernel

private theorem box17156_7_gram13_run : box17156_7_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram12_left

private def box17156_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram12_left 0 0 1 6 (-138790687257740) false).map Grid.toRows)
private def box17156_7_gram13_left : Option (Grid 12) := box17156_7_gram13_leftRows.map Grid.ofRows
private theorem box17156_7_gram13_left_eq : splitChild? row17156Orientation.signs box17156_7_gram12_left 0 0 1 6 (-138790687257740) false = box17156_7_gram13_left := by decide +kernel

private def box17156_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram12_left 0 0 1 6 (-138790687257740) true).map Grid.toRows)
private def box17156_7_gram13_right : Option (Grid 12) := box17156_7_gram13_rightRows.map Grid.ofRows
private theorem box17156_7_gram13_right_eq : splitChild? row17156Orientation.signs box17156_7_gram12_left 0 0 1 6 (-138790687257740) true = box17156_7_gram13_right := by decide +kernel

private theorem box17156_7_gram14_run : box17156_7_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram13_left

private def box17156_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram13_left 0 0 1 2 (35116100967127) false).map Grid.toRows)
private def box17156_7_gram14_left : Option (Grid 12) := box17156_7_gram14_leftRows.map Grid.ofRows
private theorem box17156_7_gram14_left_eq : splitChild? row17156Orientation.signs box17156_7_gram13_left 0 0 1 2 (35116100967127) false = box17156_7_gram14_left := by decide +kernel

private def box17156_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram13_left 0 0 1 2 (35116100967127) true).map Grid.toRows)
private def box17156_7_gram14_right : Option (Grid 12) := box17156_7_gram14_rightRows.map Grid.ofRows
private theorem box17156_7_gram14_right_eq : splitChild? row17156Orientation.signs box17156_7_gram13_left 0 0 1 2 (35116100967127) true = box17156_7_gram14_right := by decide +kernel

private def box17156_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram14_left.bind (run row17156Orientation.signs 4 0x9143513243213210))).map Grid.toRows)
private def box17156_7_gram15_run0 : Option (Grid 12) := box17156_7_gram15_run0Rows.map Grid.ofRows
private theorem box17156_7_gram15_run0_eq : (box17156_7_gram14_left.bind (run row17156Orientation.signs 4 0x9143513243213210)) = box17156_7_gram15_run0 := by decide +kernel

private theorem box17156_7_gram15_run : box17156_7_gram14_left.bind (run row17156Orientation.signs 4 0x9143513243213210) = box17156_7_gram15_run0 :=
  box17156_7_gram15_run0_eq

private def box17156_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram15_run0 0 0 1 6 (-150116134447113) false).map Grid.toRows)
private def box17156_7_gram15_left : Option (Grid 12) := box17156_7_gram15_leftRows.map Grid.ofRows
private theorem box17156_7_gram15_left_eq : splitChild? row17156Orientation.signs box17156_7_gram15_run0 0 0 1 6 (-150116134447113) false = box17156_7_gram15_left := by decide +kernel

private def box17156_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram15_run0 0 0 1 6 (-150116134447113) true).map Grid.toRows)
private def box17156_7_gram15_right : Option (Grid 12) := box17156_7_gram15_rightRows.map Grid.ofRows
private theorem box17156_7_gram15_right_eq : splitChild? row17156Orientation.signs box17156_7_gram15_run0 0 0 1 6 (-150116134447113) true = box17156_7_gram15_right := by decide +kernel

private def box17156_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram15_left.bind (run row17156Orientation.signs 32 0xa5b4ba8454b38432543282a13281a2718271a52154215321b3a882a751877162a342a14287a1a271a3217164ba43a142a2717421a32174a6a672a572a142a27151977164749671629461))).map Grid.toRows)
private def box17156_7_gram16_run0 : Option (Grid 12) := box17156_7_gram16_run0Rows.map Grid.ofRows
private theorem box17156_7_gram16_run0_eq : (box17156_7_gram15_left.bind (run row17156Orientation.signs 32 0xa5b4ba8454b38432543282a13281a2718271a52154215321b3a882a751877162a342a14287a1a271a3217164ba43a142a2717421a32174a6a672a572a142a27151977164749671629461)) = box17156_7_gram16_run0 := by decide +kernel

private def box17156_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram16_run0.bind (run row17156Orientation.signs 5 0xa5b4ba8454b384325432))).map Grid.toRows)
private def box17156_7_gram16_run32 : Option (Grid 12) := box17156_7_gram16_run32Rows.map Grid.ofRows
private theorem box17156_7_gram16_run32_eq : (box17156_7_gram16_run0.bind (run row17156Orientation.signs 5 0xa5b4ba8454b384325432)) = box17156_7_gram16_run32 := by decide +kernel

private theorem box17156_7_gram16_run : box17156_7_gram15_left.bind (run row17156Orientation.signs 37 0xa5b4ba8454b38432543282a13281a2718271a52154215321b3a882a751877162a342a14287a1a271a3217164ba43a142a2717421a32174a6a672a572a142a27151977164749671629461) = box17156_7_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0xa5b4ba8454b38432543282a13281a2718271a52154215321b3a882a751877162a342a14287a1a271a3217164ba43a142a2717421a32174a6a672a572a142a27151977164749671629461 box17156_7_gram16_run0_eq (box17156_7_gram16_run32_eq)

def box17156_7_gram16 : Tree 12 := .close 37 0xa5b4ba8454b38432543282a13281a2718271a52154215321b3a882a751877162a342a14287a1a271a3217164ba43a142a2717421a32174a6a672a572a142a27151977164749671629461
private theorem box17156_7_gram16_checked : box17156_7_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram16_run (by decide +kernel)

private def box17156_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram15_right.bind (run row17156Orientation.signs 18 0xa672a281a62182a782b5b2a4ba43a342a14287a18571a27171627164b243749694614261))).map Grid.toRows)
private def box17156_7_gram17_run0 : Option (Grid 12) := box17156_7_gram17_run0Rows.map Grid.ofRows
private theorem box17156_7_gram17_run0_eq : (box17156_7_gram15_right.bind (run row17156Orientation.signs 18 0xa672a281a62182a782b5b2a4ba43a342a14287a18571a27171627164b243749694614261)) = box17156_7_gram17_run0 := by decide +kernel

private theorem box17156_7_gram17_run : box17156_7_gram15_right.bind (run row17156Orientation.signs 18 0xa672a281a62182a782b5b2a4ba43a342a14287a18571a27171627164b243749694614261) = box17156_7_gram17_run0 :=
  box17156_7_gram17_run0_eq

def box17156_7_gram17 : Tree 12 := .close 18 0xa672a281a62182a782b5b2a4ba43a342a14287a18571a27171627164b243749694614261
private theorem box17156_7_gram17_checked : box17156_7_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram17_run (by decide +kernel)

def box17156_7_gram15 : Tree 12 := .split 4 0x9143513243213210 1 6 (-150116134447113) box17156_7_gram16 box17156_7_gram17
private theorem box17156_7_gram15_checked : box17156_7_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram15_run box17156_7_gram15_left_eq box17156_7_gram15_right_eq box17156_7_gram16_checked box17156_7_gram17_checked

private def box17156_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram14_right.bind (run row17156Orientation.signs 8 0x74969460b24371625132432140213210))).map Grid.toRows)
private def box17156_7_gram18_run0 : Option (Grid 12) := box17156_7_gram18_run0Rows.map Grid.ofRows
private theorem box17156_7_gram18_run0_eq : (box17156_7_gram14_right.bind (run row17156Orientation.signs 8 0x74969460b24371625132432140213210)) = box17156_7_gram18_run0 := by decide +kernel

private theorem box17156_7_gram18_run : box17156_7_gram14_right.bind (run row17156Orientation.signs 8 0x74969460b24371625132432140213210) = box17156_7_gram18_run0 :=
  box17156_7_gram18_run0_eq

private def box17156_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram18_run0 0 0 1 6 (-150116134447113) false).map Grid.toRows)
private def box17156_7_gram18_left : Option (Grid 12) := box17156_7_gram18_leftRows.map Grid.ofRows
private theorem box17156_7_gram18_left_eq : splitChild? row17156Orientation.signs box17156_7_gram18_run0 0 0 1 6 (-150116134447113) false = box17156_7_gram18_left := by decide +kernel

private def box17156_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram18_run0 0 0 1 6 (-150116134447113) true).map Grid.toRows)
private def box17156_7_gram18_right : Option (Grid 12) := box17156_7_gram18_rightRows.map Grid.ofRows
private theorem box17156_7_gram18_right_eq : splitChild? row17156Orientation.signs box17156_7_gram18_run0 0 0 1 6 (-150116134447113) true = box17156_7_gram18_right := by decide +kernel

private def box17156_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram18_left.bind (run row17156Orientation.signs 25 0x82b5b28382a18571a271b3a871648273a342a142ba3287a1a27174217321b3a873a87164ba43a3427432a271732171647162))).map Grid.toRows)
private def box17156_7_gram19_run0 : Option (Grid 12) := box17156_7_gram19_run0Rows.map Grid.ofRows
private theorem box17156_7_gram19_run0_eq : (box17156_7_gram18_left.bind (run row17156Orientation.signs 25 0x82b5b28382a18571a271b3a871648273a342a142ba3287a1a27174217321b3a873a87164ba43a3427432a271732171647162)) = box17156_7_gram19_run0 := by decide +kernel

private theorem box17156_7_gram19_run : box17156_7_gram18_left.bind (run row17156Orientation.signs 25 0x82b5b28382a18571a271b3a871648273a342a142ba3287a1a27174217321b3a873a87164ba43a3427432a271732171647162) = box17156_7_gram19_run0 :=
  box17156_7_gram19_run0_eq

def box17156_7_gram19 : Tree 12 := .close 25 0x82b5b28382a18571a271b3a871648273a342a142ba3287a1a27174217321b3a873a87164ba43a3427432a271732171647162
private theorem box17156_7_gram19_checked : box17156_7_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram19_run (by decide +kernel)

private def box17156_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram18_right.bind (run row17156Orientation.signs 31 0x32a882b5b28382a18571a271a321b3a85197a164a6727162a342a142ba3287a1a271b3a8716482b3ba437421a321b3a874a6b2a4ba43a672a342a2717164))).map Grid.toRows)
private def box17156_7_gram20_run0 : Option (Grid 12) := box17156_7_gram20_run0Rows.map Grid.ofRows
private theorem box17156_7_gram20_run0_eq : (box17156_7_gram18_right.bind (run row17156Orientation.signs 31 0x32a882b5b28382a18571a271a321b3a85197a164a6727162a342a142ba3287a1a271b3a8716482b3ba437421a321b3a874a6b2a4ba43a672a342a2717164)) = box17156_7_gram20_run0 := by decide +kernel

private theorem box17156_7_gram20_run : box17156_7_gram18_right.bind (run row17156Orientation.signs 31 0x32a882b5b28382a18571a271a321b3a85197a164a6727162a342a142ba3287a1a271b3a8716482b3ba437421a321b3a874a6b2a4ba43a672a342a2717164) = box17156_7_gram20_run0 :=
  box17156_7_gram20_run0_eq

def box17156_7_gram20 : Tree 12 := .close 31 0x32a882b5b28382a18571a271a321b3a85197a164a6727162a342a142ba3287a1a271b3a8716482b3ba437421a321b3a874a6b2a4ba43a672a342a2717164
private theorem box17156_7_gram20_checked : box17156_7_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram20_run (by decide +kernel)

def box17156_7_gram18 : Tree 12 := .split 8 0x74969460b24371625132432140213210 1 6 (-150116134447113) box17156_7_gram19 box17156_7_gram20
private theorem box17156_7_gram18_checked : box17156_7_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram18_run box17156_7_gram18_left_eq box17156_7_gram18_right_eq box17156_7_gram19_checked box17156_7_gram20_checked

def box17156_7_gram14 : Tree 12 := .split 0 0x0 1 2 (35116100967127) box17156_7_gram15 box17156_7_gram18
private theorem box17156_7_gram14_checked : box17156_7_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram14_run box17156_7_gram14_left_eq box17156_7_gram14_right_eq box17156_7_gram15_checked box17156_7_gram18_checked

private def box17156_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram13_right.bind (run row17156Orientation.signs 1 0x9461))).map Grid.toRows)
private def box17156_7_gram21_run0 : Option (Grid 12) := box17156_7_gram21_run0Rows.map Grid.ofRows
private theorem box17156_7_gram21_run0_eq : (box17156_7_gram13_right.bind (run row17156Orientation.signs 1 0x9461)) = box17156_7_gram21_run0 := by decide +kernel

private theorem box17156_7_gram21_run : box17156_7_gram13_right.bind (run row17156Orientation.signs 1 0x9461) = box17156_7_gram21_run0 :=
  box17156_7_gram21_run0_eq

private def box17156_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram21_run0 0 0 1 2 (35116100967127) false).map Grid.toRows)
private def box17156_7_gram21_left : Option (Grid 12) := box17156_7_gram21_leftRows.map Grid.ofRows
private theorem box17156_7_gram21_left_eq : splitChild? row17156Orientation.signs box17156_7_gram21_run0 0 0 1 2 (35116100967127) false = box17156_7_gram21_left := by decide +kernel

private def box17156_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram21_run0 0 0 1 2 (35116100967127) true).map Grid.toRows)
private def box17156_7_gram21_right : Option (Grid 12) := box17156_7_gram21_rightRows.map Grid.ofRows
private theorem box17156_7_gram21_right_eq : splitChild? row17156Orientation.signs box17156_7_gram21_run0 0 0 1 2 (35116100967127) true = box17156_7_gram21_right := by decide +kernel

private def box17156_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram21_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210))).map Grid.toRows)
private def box17156_7_gram22_run0 : Option (Grid 12) := box17156_7_gram22_run0Rows.map Grid.ofRows
private theorem box17156_7_gram22_run0_eq : (box17156_7_gram21_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210)) = box17156_7_gram22_run0 := by decide +kernel

private theorem box17156_7_gram22_run : box17156_7_gram21_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210) = box17156_7_gram22_run0 :=
  box17156_7_gram22_run0_eq

def box17156_7_gram22 : Tree 12 := .close 12 0x62a7a621a276a67171627164749694604031432140213210
private theorem box17156_7_gram22_checked : box17156_7_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram22_run (by decide +kernel)

private def box17156_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram21_right.bind (run row17156Orientation.signs 31 0xa172a162a281a271827182b5b2a4ba43b243a672a342a14287a18571a2717120519771625142713270324321712070934263916373626321634143213210))).map Grid.toRows)
private def box17156_7_gram23_run0 : Option (Grid 12) := box17156_7_gram23_run0Rows.map Grid.ofRows
private theorem box17156_7_gram23_run0_eq : (box17156_7_gram21_right.bind (run row17156Orientation.signs 31 0xa172a162a281a271827182b5b2a4ba43b243a672a342a14287a18571a2717120519771625142713270324321712070934263916373626321634143213210)) = box17156_7_gram23_run0 := by decide +kernel

private theorem box17156_7_gram23_run : box17156_7_gram21_right.bind (run row17156Orientation.signs 31 0xa172a162a281a271827182b5b2a4ba43b243a672a342a14287a18571a2717120519771625142713270324321712070934263916373626321634143213210) = box17156_7_gram23_run0 :=
  box17156_7_gram23_run0_eq

def box17156_7_gram23 : Tree 12 := .close 31 0xa172a162a281a271827182b5b2a4ba43b243a672a342a14287a18571a2717120519771625142713270324321712070934263916373626321634143213210
private theorem box17156_7_gram23_checked : box17156_7_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram23_run (by decide +kernel)

def box17156_7_gram21 : Tree 12 := .split 1 0x9461 1 2 (35116100967127) box17156_7_gram22 box17156_7_gram23
private theorem box17156_7_gram21_checked : box17156_7_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram21_run box17156_7_gram21_left_eq box17156_7_gram21_right_eq box17156_7_gram22_checked box17156_7_gram23_checked

def box17156_7_gram13 : Tree 12 := .split 0 0x0 1 6 (-138790687257740) box17156_7_gram14 box17156_7_gram21
private theorem box17156_7_gram13_checked : box17156_7_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram13_run box17156_7_gram13_left_eq box17156_7_gram13_right_eq box17156_7_gram14_checked box17156_7_gram21_checked

private def box17156_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021))).map Grid.toRows)
private def box17156_7_gram24_run0 : Option (Grid 12) := box17156_7_gram24_run0Rows.map Grid.ofRows
private theorem box17156_7_gram24_run0_eq : (box17156_7_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021)) = box17156_7_gram24_run0 := by decide +kernel

private theorem box17156_7_gram24_run : box17156_7_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021) = box17156_7_gram24_run0 :=
  box17156_7_gram24_run0_eq

private def box17156_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram24_run0 0 0 1 6 (-138790687257740) false).map Grid.toRows)
private def box17156_7_gram24_left : Option (Grid 12) := box17156_7_gram24_leftRows.map Grid.ofRows
private theorem box17156_7_gram24_left_eq : splitChild? row17156Orientation.signs box17156_7_gram24_run0 0 0 1 6 (-138790687257740) false = box17156_7_gram24_left := by decide +kernel

private def box17156_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram24_run0 0 0 1 6 (-138790687257740) true).map Grid.toRows)
private def box17156_7_gram24_right : Option (Grid 12) := box17156_7_gram24_rightRows.map Grid.ofRows
private theorem box17156_7_gram24_right_eq : splitChild? row17156Orientation.signs box17156_7_gram24_run0 0 0 1 6 (-138790687257740) true = box17156_7_gram24_right := by decide +kernel

private def box17156_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram24_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_7_gram25_run0 : Option (Grid 12) := box17156_7_gram25_run0Rows.map Grid.ofRows
private theorem box17156_7_gram25_run0_eq : (box17156_7_gram24_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_7_gram25_run0 := by decide +kernel

private theorem box17156_7_gram25_run : box17156_7_gram24_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_7_gram25_run0 :=
  box17156_7_gram25_run0_eq

private def box17156_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram25_run0 0 0 1 2 (63055099955821) false).map Grid.toRows)
private def box17156_7_gram25_left : Option (Grid 12) := box17156_7_gram25_leftRows.map Grid.ofRows
private theorem box17156_7_gram25_left_eq : splitChild? row17156Orientation.signs box17156_7_gram25_run0 0 0 1 2 (63055099955821) false = box17156_7_gram25_left := by decide +kernel

private def box17156_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram25_run0 0 0 1 2 (63055099955821) true).map Grid.toRows)
private def box17156_7_gram25_right : Option (Grid 12) := box17156_7_gram25_rightRows.map Grid.ofRows
private theorem box17156_7_gram25_right_eq : splitChild? row17156Orientation.signs box17156_7_gram25_run0 0 0 1 2 (63055099955821) true = box17156_7_gram25_right := by decide +kernel

private def box17156_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram25_left.bind (run row17156Orientation.signs 32 0x51a2a1525132a281a521a5b832a88597518782b59875b2a4a342ba3298718571a271b3a87164ba43a34287a1a27174217164b2439143716274325132a321732143213210))).map Grid.toRows)
private def box17156_7_gram26_run0 : Option (Grid 12) := box17156_7_gram26_run0Rows.map Grid.ofRows
private theorem box17156_7_gram26_run0_eq : (box17156_7_gram25_left.bind (run row17156Orientation.signs 32 0x51a2a1525132a281a521a5b832a88597518782b59875b2a4a342ba3298718571a271b3a87164ba43a34287a1a27174217164b2439143716274325132a321732143213210)) = box17156_7_gram26_run0 := by decide +kernel

private def box17156_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram26_run0.bind (run row17156Orientation.signs 2 0x51a2a152))).map Grid.toRows)
private def box17156_7_gram26_run32 : Option (Grid 12) := box17156_7_gram26_run32Rows.map Grid.ofRows
private theorem box17156_7_gram26_run32_eq : (box17156_7_gram26_run0.bind (run row17156Orientation.signs 2 0x51a2a152)) = box17156_7_gram26_run32 := by decide +kernel

private theorem box17156_7_gram26_run : box17156_7_gram25_left.bind (run row17156Orientation.signs 34 0x51a2a1525132a281a521a5b832a88597518782b59875b2a4a342ba3298718571a271b3a87164ba43a34287a1a27174217164b2439143716274325132a321732143213210) = box17156_7_gram26_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0x51a2a1525132a281a521a5b832a88597518782b59875b2a4a342ba3298718571a271b3a87164ba43a34287a1a27174217164b2439143716274325132a321732143213210 box17156_7_gram26_run0_eq (box17156_7_gram26_run32_eq)

def box17156_7_gram26 : Tree 12 := .close 34 0x51a2a1525132a281a521a5b832a88597518782b59875b2a4a342ba3298718571a271b3a87164ba43a34287a1a27174217164b2439143716274325132a321732143213210
private theorem box17156_7_gram26_checked : box17156_7_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram26_run (by decide +kernel)

private def box17156_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram25_right.bind (run row17156Orientation.signs 29 0x8271825182318521719881975197918751877164827391636372743287a198717321732071647064716274324261632143214021823073203210))).map Grid.toRows)
private def box17156_7_gram27_run0 : Option (Grid 12) := box17156_7_gram27_run0Rows.map Grid.ofRows
private theorem box17156_7_gram27_run0_eq : (box17156_7_gram25_right.bind (run row17156Orientation.signs 29 0x8271825182318521719881975197918751877164827391636372743287a198717321732071647064716274324261632143214021823073203210)) = box17156_7_gram27_run0 := by decide +kernel

private theorem box17156_7_gram27_run : box17156_7_gram25_right.bind (run row17156Orientation.signs 29 0x8271825182318521719881975197918751877164827391636372743287a198717321732071647064716274324261632143214021823073203210) = box17156_7_gram27_run0 :=
  box17156_7_gram27_run0_eq

def box17156_7_gram27 : Tree 12 := .close 29 0x8271825182318521719881975197918751877164827391636372743287a198717321732071647064716274324261632143214021823073203210
private theorem box17156_7_gram27_checked : box17156_7_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram27_run (by decide +kernel)

def box17156_7_gram25 : Tree 12 := .split 1 0x7162 1 2 (63055099955821) box17156_7_gram26 box17156_7_gram27
private theorem box17156_7_gram25_checked : box17156_7_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram25_run box17156_7_gram25_left_eq box17156_7_gram25_right_eq box17156_7_gram26_checked box17156_7_gram27_checked

private def box17156_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram24_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_7_gram28_run0 : Option (Grid 12) := box17156_7_gram28_run0Rows.map Grid.ofRows
private theorem box17156_7_gram28_run0_eq : (box17156_7_gram24_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_7_gram28_run0 := by decide +kernel

private theorem box17156_7_gram28_run : box17156_7_gram24_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_7_gram28_run0 :=
  box17156_7_gram28_run0_eq

private def box17156_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram28_run0 0 0 1 2 (63055099955821) false).map Grid.toRows)
private def box17156_7_gram28_left : Option (Grid 12) := box17156_7_gram28_leftRows.map Grid.ofRows
private theorem box17156_7_gram28_left_eq : splitChild? row17156Orientation.signs box17156_7_gram28_run0 0 0 1 2 (63055099955821) false = box17156_7_gram28_left := by decide +kernel

private def box17156_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram28_run0 0 0 1 2 (63055099955821) true).map Grid.toRows)
private def box17156_7_gram28_right : Option (Grid 12) := box17156_7_gram28_rightRows.map Grid.ofRows
private theorem box17156_7_gram28_right_eq : splitChild? row17156Orientation.signs box17156_7_gram28_run0 0 0 1 2 (63055099955821) true = box17156_7_gram28_right := by decide +kernel

private def box17156_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram28_left.bind (run row17156Orientation.signs 32 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a471648273a342703287a1a271ba617421712071647064a67273627421712073a874967094a572a342a2719460712070947164b2437432513263414321402173203210))).map Grid.toRows)
private def box17156_7_gram29_run0 : Option (Grid 12) := box17156_7_gram29_run0Rows.map Grid.ofRows
private theorem box17156_7_gram29_run0_eq : (box17156_7_gram28_left.bind (run row17156Orientation.signs 32 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a471648273a342703287a1a271ba617421712071647064a67273627421712073a874967094a572a342a2719460712070947164b2437432513263414321402173203210)) = box17156_7_gram29_run0 := by decide +kernel

private def box17156_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram29_run0.bind (run row17156Orientation.signs 23 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a47164))).map Grid.toRows)
private def box17156_7_gram29_run32 : Option (Grid 12) := box17156_7_gram29_run32Rows.map Grid.ofRows
private theorem box17156_7_gram29_run32_eq : (box17156_7_gram29_run0.bind (run row17156Orientation.signs 23 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a47164)) = box17156_7_gram29_run32 := by decide +kernel

private theorem box17156_7_gram29_run : box17156_7_gram28_left.bind (run row17156Orientation.signs 55 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a471648273a342703287a1a271ba617421712071647064a67273627421712073a874967094a572a342a2719460712070947164b2437432513263414321402173203210) = box17156_7_gram29_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a471648273a342703287a1a271ba617421712071647064a67273627421712073a874967094a572a342a2719460712070947164b2437432513263414321402173203210 box17156_7_gram29_run0_eq (box17156_7_gram29_run32_eq)

def box17156_7_gram29 : Tree 12 := .close 55 0x51a2a152a142a281a271a521a5b8518782b5b2a4a1647164a672ba3287a18571a2717421a3217120b3a8b2a471648273a342703287a1a271ba617421712071647064a67273627421712073a874967094a572a342a2719460712070947164b2437432513263414321402173203210
private theorem box17156_7_gram29_checked : box17156_7_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram28_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram29_run (by decide +kernel)

private def box17156_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram28_right.bind (run row17156Orientation.signs 32 0x51a2a152a5b88597519791875187987587a198718571a271ba61a5217120b1a6a16471647064a672a57287a1a2717421712071647064743251324321402173203210))).map Grid.toRows)
private def box17156_7_gram30_run0 : Option (Grid 12) := box17156_7_gram30_run0Rows.map Grid.ofRows
private theorem box17156_7_gram30_run0_eq : (box17156_7_gram28_right.bind (run row17156Orientation.signs 32 0x51a2a152a5b88597519791875187987587a198718571a271ba61a5217120b1a6a16471647064a672a57287a1a2717421712071647064743251324321402173203210)) = box17156_7_gram30_run0 := by decide +kernel

private def box17156_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram30_run0.bind (run row17156Orientation.signs 1 0x51a2))).map Grid.toRows)
private def box17156_7_gram30_run32 : Option (Grid 12) := box17156_7_gram30_run32Rows.map Grid.ofRows
private theorem box17156_7_gram30_run32_eq : (box17156_7_gram30_run0.bind (run row17156Orientation.signs 1 0x51a2)) = box17156_7_gram30_run32 := by decide +kernel

private theorem box17156_7_gram30_run : box17156_7_gram28_right.bind (run row17156Orientation.signs 33 0x51a2a152a5b88597519791875187987587a198718571a271ba61a5217120b1a6a16471647064a672a57287a1a2717421712071647064743251324321402173203210) = box17156_7_gram30_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0x51a2a152a5b88597519791875187987587a198718571a271ba61a5217120b1a6a16471647064a672a57287a1a2717421712071647064743251324321402173203210 box17156_7_gram30_run0_eq (box17156_7_gram30_run32_eq)

def box17156_7_gram30 : Tree 12 := .close 33 0x51a2a152a5b88597519791875187987587a198718571a271ba61a5217120b1a6a16471647064a672a57287a1a2717421712071647064743251324321402173203210
private theorem box17156_7_gram30_checked : box17156_7_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram30_run (by decide +kernel)

def box17156_7_gram28 : Tree 12 := .split 2 0xa276a641 1 2 (63055099955821) box17156_7_gram29 box17156_7_gram30
private theorem box17156_7_gram28_checked : box17156_7_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram28_run box17156_7_gram28_left_eq box17156_7_gram28_right_eq box17156_7_gram29_checked box17156_7_gram30_checked

def box17156_7_gram24 : Tree 12 := .split 3 0x946051424021 1 6 (-138790687257740) box17156_7_gram25 box17156_7_gram28
private theorem box17156_7_gram24_checked : box17156_7_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram24_run box17156_7_gram24_left_eq box17156_7_gram24_right_eq box17156_7_gram25_checked box17156_7_gram28_checked

def box17156_7_gram12 : Tree 12 := .split 0 0x0 1 2 (49085600461474) box17156_7_gram13 box17156_7_gram24
private theorem box17156_7_gram12_checked : box17156_7_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram12_run box17156_7_gram12_left_eq box17156_7_gram12_right_eq box17156_7_gram13_checked box17156_7_gram24_checked

def box17156_7_gram2 : Tree 12 := .split 0 0x0 1 6 (-161441581636485) box17156_7_gram3 box17156_7_gram12
private theorem box17156_7_gram2_checked : box17156_7_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram2_run box17156_7_gram2_left_eq box17156_7_gram2_right_eq box17156_7_gram3_checked box17156_7_gram12_checked

private theorem box17156_7_gram31_run : box17156_7_gram1_right.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram1_right :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram1_right

private def box17156_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_right 0 0 1 6 (-148401310776342) false).map Grid.toRows)
private def box17156_7_gram31_left : Option (Grid 12) := box17156_7_gram31_leftRows.map Grid.ofRows
private theorem box17156_7_gram31_left_eq : splitChild? row17156Orientation.signs box17156_7_gram1_right 0 0 1 6 (-148401310776342) false = box17156_7_gram31_left := by decide +kernel

private def box17156_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram1_right 0 0 1 6 (-148401310776342) true).map Grid.toRows)
private def box17156_7_gram31_right : Option (Grid 12) := box17156_7_gram31_rightRows.map Grid.ofRows
private theorem box17156_7_gram31_right_eq : splitChild? row17156Orientation.signs box17156_7_gram1_right 0 0 1 6 (-148401310776342) true = box17156_7_gram31_right := by decide +kernel

private def box17156_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram31_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_7_gram32_run0 : Option (Grid 12) := box17156_7_gram32_run0Rows.map Grid.ofRows
private theorem box17156_7_gram32_run0_eq : (box17156_7_gram31_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_7_gram32_run0 := by decide +kernel

private theorem box17156_7_gram32_run : box17156_7_gram31_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_7_gram32_run0 :=
  box17156_7_gram32_run0_eq

def box17156_7_gram32 : Tree 12 := .close 1 0x6021
private theorem box17156_7_gram32_checked : box17156_7_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram32_run (by decide +kernel)

private theorem box17156_7_gram33_run : box17156_7_gram31_right.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram31_right :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram31_right

private def box17156_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram31_right 0 0 1 6 (-132270551827668) false).map Grid.toRows)
private def box17156_7_gram33_left : Option (Grid 12) := box17156_7_gram33_leftRows.map Grid.ofRows
private theorem box17156_7_gram33_left_eq : splitChild? row17156Orientation.signs box17156_7_gram31_right 0 0 1 6 (-132270551827668) false = box17156_7_gram33_left := by decide +kernel

private def box17156_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram31_right 0 0 1 6 (-132270551827668) true).map Grid.toRows)
private def box17156_7_gram33_right : Option (Grid 12) := box17156_7_gram33_rightRows.map Grid.ofRows
private theorem box17156_7_gram33_right_eq : splitChild? row17156Orientation.signs box17156_7_gram31_right 0 0 1 6 (-132270551827668) true = box17156_7_gram33_right := by decide +kernel

private def box17156_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram33_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_7_gram34_run0 : Option (Grid 12) := box17156_7_gram34_run0Rows.map Grid.ofRows
private theorem box17156_7_gram34_run0_eq : (box17156_7_gram33_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_7_gram34_run0 := by decide +kernel

private theorem box17156_7_gram34_run : box17156_7_gram33_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_7_gram34_run0 :=
  box17156_7_gram34_run0_eq

def box17156_7_gram34 : Tree 12 := .close 1 0x6021
private theorem box17156_7_gram34_checked : box17156_7_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram34_run (by decide +kernel)

private theorem box17156_7_gram35_run : box17156_7_gram33_right.bind (run row17156Orientation.signs 0 0x0) = box17156_7_gram33_right :=
  run_from_zero row17156Orientation.signs 0 box17156_7_gram33_right

private def box17156_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram33_right 0 0 1 2 (90434470876695) false).map Grid.toRows)
private def box17156_7_gram35_left : Option (Grid 12) := box17156_7_gram35_leftRows.map Grid.ofRows
private theorem box17156_7_gram35_left_eq : splitChild? row17156Orientation.signs box17156_7_gram33_right 0 0 1 2 (90434470876695) false = box17156_7_gram35_left := by decide +kernel

private def box17156_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram33_right 0 0 1 2 (90434470876695) true).map Grid.toRows)
private def box17156_7_gram35_right : Option (Grid 12) := box17156_7_gram35_rightRows.map Grid.ofRows
private theorem box17156_7_gram35_right_eq : splitChild? row17156Orientation.signs box17156_7_gram33_right 0 0 1 2 (90434470876695) true = box17156_7_gram35_right := by decide +kernel

private def box17156_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram35_left.bind (run row17156Orientation.signs 26 0xa152a5b88571a271ba617120519791875187a1647164a672703287a1a27173217420732071207164706474324321402173203210))).map Grid.toRows)
private def box17156_7_gram36_run0 : Option (Grid 12) := box17156_7_gram36_run0Rows.map Grid.ofRows
private theorem box17156_7_gram36_run0_eq : (box17156_7_gram35_left.bind (run row17156Orientation.signs 26 0xa152a5b88571a271ba617120519791875187a1647164a672703287a1a27173217420732071207164706474324321402173203210)) = box17156_7_gram36_run0 := by decide +kernel

private theorem box17156_7_gram36_run : box17156_7_gram35_left.bind (run row17156Orientation.signs 26 0xa152a5b88571a271ba617120519791875187a1647164a672703287a1a27173217420732071207164706474324321402173203210) = box17156_7_gram36_run0 :=
  box17156_7_gram36_run0_eq

def box17156_7_gram36 : Tree 12 := .close 26 0xa152a5b88571a271ba617120519791875187a1647164a672703287a1a27173217420732071207164706474324321402173203210
private theorem box17156_7_gram36_checked : box17156_7_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram36_run (by decide +kernel)

private def box17156_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram35_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_7_gram37_run0 : Option (Grid 12) := box17156_7_gram37_run0Rows.map Grid.ofRows
private theorem box17156_7_gram37_run0_eq : (box17156_7_gram35_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_7_gram37_run0 := by decide +kernel

private theorem box17156_7_gram37_run : box17156_7_gram35_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_7_gram37_run0 :=
  box17156_7_gram37_run0_eq

def box17156_7_gram37 : Tree 12 := .close 1 0x6021
private theorem box17156_7_gram37_checked : box17156_7_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram37_run (by decide +kernel)

def box17156_7_gram35 : Tree 12 := .split 0 0x0 1 2 (90434470876695) box17156_7_gram36 box17156_7_gram37
private theorem box17156_7_gram35_checked : box17156_7_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram35_run box17156_7_gram35_left_eq box17156_7_gram35_right_eq box17156_7_gram36_checked box17156_7_gram37_checked

def box17156_7_gram33 : Tree 12 := .split 0 0x0 1 6 (-132270551827668) box17156_7_gram34 box17156_7_gram35
private theorem box17156_7_gram33_checked : box17156_7_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram33_run box17156_7_gram33_left_eq box17156_7_gram33_right_eq box17156_7_gram34_checked box17156_7_gram35_checked

def box17156_7_gram31 : Tree 12 := .split 0 0x0 1 6 (-148401310776342) box17156_7_gram32 box17156_7_gram33
private theorem box17156_7_gram31_checked : box17156_7_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram31_run box17156_7_gram31_left_eq box17156_7_gram31_right_eq box17156_7_gram32_checked box17156_7_gram33_checked

def box17156_7_gram1 : Tree 12 := .split 4 0xa276a642a276a642 1 2 (77024599450168) box17156_7_gram2 box17156_7_gram31
private theorem box17156_7_gram1_checked : box17156_7_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram1_run box17156_7_gram1_left_eq box17156_7_gram1_right_eq box17156_7_gram2_checked box17156_7_gram31_checked

private def box17156_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram0_right.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_7_gram38_run0 : Option (Grid 12) := box17156_7_gram38_run0Rows.map Grid.ofRows
private theorem box17156_7_gram38_run0_eq : (box17156_7_gram0_right.bind (run row17156Orientation.signs 1 0xa641)) = box17156_7_gram38_run0 := by decide +kernel

private theorem box17156_7_gram38_run : box17156_7_gram0_right.bind (run row17156Orientation.signs 1 0xa641) = box17156_7_gram38_run0 :=
  box17156_7_gram38_run0_eq

private def box17156_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram38_run0 0 0 1 2 (79629502855513) false).map Grid.toRows)
private def box17156_7_gram38_left : Option (Grid 12) := box17156_7_gram38_leftRows.map Grid.ofRows
private theorem box17156_7_gram38_left_eq : splitChild? row17156Orientation.signs box17156_7_gram38_run0 0 0 1 2 (79629502855513) false = box17156_7_gram38_left := by decide +kernel

private def box17156_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram38_run0 0 0 1 2 (79629502855513) true).map Grid.toRows)
private def box17156_7_gram38_right : Option (Grid 12) := box17156_7_gram38_rightRows.map Grid.ofRows
private theorem box17156_7_gram38_right_eq : splitChild? row17156Orientation.signs box17156_7_gram38_run0 0 0 1 2 (79629502855513) true = box17156_7_gram38_right := by decide +kernel

private def box17156_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram38_left.bind (run row17156Orientation.signs 5 0xa276a672a276a672a276))).map Grid.toRows)
private def box17156_7_gram39_run0 : Option (Grid 12) := box17156_7_gram39_run0Rows.map Grid.ofRows
private theorem box17156_7_gram39_run0_eq : (box17156_7_gram38_left.bind (run row17156Orientation.signs 5 0xa276a672a276a672a276)) = box17156_7_gram39_run0 := by decide +kernel

private theorem box17156_7_gram39_run : box17156_7_gram38_left.bind (run row17156Orientation.signs 5 0xa276a672a276a672a276) = box17156_7_gram39_run0 :=
  box17156_7_gram39_run0_eq

private def box17156_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram39_run0 0 0 1 6 (-70838004121503) false).map Grid.toRows)
private def box17156_7_gram39_left : Option (Grid 12) := box17156_7_gram39_leftRows.map Grid.ofRows
private theorem box17156_7_gram39_left_eq : splitChild? row17156Orientation.signs box17156_7_gram39_run0 0 0 1 6 (-70838004121503) false = box17156_7_gram39_left := by decide +kernel

private def box17156_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram39_run0 0 0 1 6 (-70838004121503) true).map Grid.toRows)
private def box17156_7_gram39_right : Option (Grid 12) := box17156_7_gram39_rightRows.map Grid.ofRows
private theorem box17156_7_gram39_right_eq : splitChild? row17156Orientation.signs box17156_7_gram39_run0 0 0 1 6 (-70838004121503) true = box17156_7_gram39_right := by decide +kernel

private def box17156_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram39_left.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276a672a641))).map Grid.toRows)
private def box17156_7_gram40_run0 : Option (Grid 12) := box17156_7_gram40_run0Rows.map Grid.ofRows
private theorem box17156_7_gram40_run0_eq : (box17156_7_gram39_left.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276a672a641)) = box17156_7_gram40_run0 := by decide +kernel

private theorem box17156_7_gram40_run : box17156_7_gram39_left.bind (run row17156Orientation.signs 9 0xa276a672a276a672a276a672a276a672a641) = box17156_7_gram40_run0 :=
  box17156_7_gram40_run0_eq

private def box17156_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram40_run0 0 0 1 2 (50388052164146) false).map Grid.toRows)
private def box17156_7_gram40_left : Option (Grid 12) := box17156_7_gram40_leftRows.map Grid.ofRows
private theorem box17156_7_gram40_left_eq : splitChild? row17156Orientation.signs box17156_7_gram40_run0 0 0 1 2 (50388052164146) false = box17156_7_gram40_left := by decide +kernel

private def box17156_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram40_run0 0 0 1 2 (50388052164146) true).map Grid.toRows)
private def box17156_7_gram40_right : Option (Grid 12) := box17156_7_gram40_rightRows.map Grid.ofRows
private theorem box17156_7_gram40_right_eq : splitChild? row17156Orientation.signs box17156_7_gram40_run0 0 0 1 2 (50388052164146) true = box17156_7_gram40_right := by decide +kernel

private def box17156_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram40_left.bind (run row17156Orientation.signs 6 0x21a6a16461a2a672a261a621))).map Grid.toRows)
private def box17156_7_gram41_run0 : Option (Grid 12) := box17156_7_gram41_run0Rows.map Grid.ofRows
private theorem box17156_7_gram41_run0_eq : (box17156_7_gram40_left.bind (run row17156Orientation.signs 6 0x21a6a16461a2a672a261a621)) = box17156_7_gram41_run0 := by decide +kernel

private theorem box17156_7_gram41_run : box17156_7_gram40_left.bind (run row17156Orientation.signs 6 0x21a6a16461a2a672a261a621) = box17156_7_gram41_run0 :=
  box17156_7_gram41_run0_eq

def box17156_7_gram41 : Tree 12 := .close 6 0x21a6a16461a2a672a261a621
private theorem box17156_7_gram41_checked : box17156_7_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram41_run (by decide +kernel)

private def box17156_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram40_right.bind (run row17156Orientation.signs 30 0x9871857187a187a2863282a1a271a16482b3b3a8b2a4ba61a321a671a271712070327362736471647432916373624361631060315132634143213210))).map Grid.toRows)
private def box17156_7_gram42_run0 : Option (Grid 12) := box17156_7_gram42_run0Rows.map Grid.ofRows
private theorem box17156_7_gram42_run0_eq : (box17156_7_gram40_right.bind (run row17156Orientation.signs 30 0x9871857187a187a2863282a1a271a16482b3b3a8b2a4ba61a321a671a271712070327362736471647432916373624361631060315132634143213210)) = box17156_7_gram42_run0 := by decide +kernel

private theorem box17156_7_gram42_run : box17156_7_gram40_right.bind (run row17156Orientation.signs 30 0x9871857187a187a2863282a1a271a16482b3b3a8b2a4ba61a321a671a271712070327362736471647432916373624361631060315132634143213210) = box17156_7_gram42_run0 :=
  box17156_7_gram42_run0_eq

private def box17156_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram42_run0 0 0 1 6 (-93488898500249) false).map Grid.toRows)
private def box17156_7_gram42_left : Option (Grid 12) := box17156_7_gram42_leftRows.map Grid.ofRows
private theorem box17156_7_gram42_left_eq : splitChild? row17156Orientation.signs box17156_7_gram42_run0 0 0 1 6 (-93488898500249) false = box17156_7_gram42_left := by decide +kernel

private def box17156_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram42_run0 0 0 1 6 (-93488898500249) true).map Grid.toRows)
private def box17156_7_gram42_right : Option (Grid 12) := box17156_7_gram42_rightRows.map Grid.ofRows
private theorem box17156_7_gram42_right_eq : splitChild? row17156Orientation.signs box17156_7_gram42_run0 0 0 1 6 (-93488898500249) true = box17156_7_gram42_right := by decide +kernel

private def box17156_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram42_left.bind (run row17156Orientation.signs 27 0xa152a271a521a5b851979187ba84916384a287627162843287a182a18571a27171206310718682b58693b243706286a1436160316310))).map Grid.toRows)
private def box17156_7_gram43_run0 : Option (Grid 12) := box17156_7_gram43_run0Rows.map Grid.ofRows
private theorem box17156_7_gram43_run0_eq : (box17156_7_gram42_left.bind (run row17156Orientation.signs 27 0xa152a271a521a5b851979187ba84916384a287627162843287a182a18571a27171206310718682b58693b243706286a1436160316310)) = box17156_7_gram43_run0 := by decide +kernel

private theorem box17156_7_gram43_run : box17156_7_gram42_left.bind (run row17156Orientation.signs 27 0xa152a271a521a5b851979187ba84916384a287627162843287a182a18571a27171206310718682b58693b243706286a1436160316310) = box17156_7_gram43_run0 :=
  box17156_7_gram43_run0_eq

def box17156_7_gram43 : Tree 12 := .close 27 0xa152a271a521a5b851979187ba84916384a287627162843287a182a18571a27171206310718682b58693b243706286a1436160316310
private theorem box17156_7_gram43_checked : box17156_7_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram43_run (by decide +kernel)

private def box17156_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram42_right.bind (run row17156Orientation.signs 2 0x64316321))).map Grid.toRows)
private def box17156_7_gram44_run0 : Option (Grid 12) := box17156_7_gram44_run0Rows.map Grid.ofRows
private theorem box17156_7_gram44_run0_eq : (box17156_7_gram42_right.bind (run row17156Orientation.signs 2 0x64316321)) = box17156_7_gram44_run0 := by decide +kernel

private theorem box17156_7_gram44_run : box17156_7_gram42_right.bind (run row17156Orientation.signs 2 0x64316321) = box17156_7_gram44_run0 :=
  box17156_7_gram44_run0_eq

def box17156_7_gram44 : Tree 12 := .close 2 0x64316321
private theorem box17156_7_gram44_checked : box17156_7_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram44_run (by decide +kernel)

def box17156_7_gram42 : Tree 12 := .split 30 0x9871857187a187a2863282a1a271a16482b3b3a8b2a4ba61a321a671a271712070327362736471647432916373624361631060315132634143213210 1 6 (-93488898500249) box17156_7_gram43 box17156_7_gram44
private theorem box17156_7_gram42_checked : box17156_7_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram42_run box17156_7_gram42_left_eq box17156_7_gram42_right_eq box17156_7_gram43_checked box17156_7_gram44_checked

def box17156_7_gram40 : Tree 12 := .split 9 0xa276a672a276a672a276a672a276a672a641 1 2 (50388052164146) box17156_7_gram41 box17156_7_gram42
private theorem box17156_7_gram40_checked : box17156_7_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram40_run box17156_7_gram40_left_eq box17156_7_gram40_right_eq box17156_7_gram41_checked box17156_7_gram42_checked

private def box17156_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram39_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621))).map Grid.toRows)
private def box17156_7_gram45_run0 : Option (Grid 12) := box17156_7_gram45_run0Rows.map Grid.ofRows
private theorem box17156_7_gram45_run0_eq : (box17156_7_gram39_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621)) = box17156_7_gram45_run0 := by decide +kernel

private theorem box17156_7_gram45_run : box17156_7_gram39_right.bind (run row17156Orientation.signs 4 0x61a2a672a261a621) = box17156_7_gram45_run0 :=
  box17156_7_gram45_run0_eq

def box17156_7_gram45 : Tree 12 := .close 4 0x61a2a672a261a621
private theorem box17156_7_gram45_checked : box17156_7_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram39_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram45_run (by decide +kernel)

def box17156_7_gram39 : Tree 12 := .split 5 0xa276a672a276a672a276 1 6 (-70838004121503) box17156_7_gram40 box17156_7_gram45
private theorem box17156_7_gram39_checked : box17156_7_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram38_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram39_run box17156_7_gram39_left_eq box17156_7_gram39_right_eq box17156_7_gram40_checked box17156_7_gram45_checked

private def box17156_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram38_right.bind (run row17156Orientation.signs 21 0x3210a276a6724321402121303210a276a67221303210709491644021946021303210a276402121303210))).map Grid.toRows)
private def box17156_7_gram46_run0 : Option (Grid 12) := box17156_7_gram46_run0Rows.map Grid.ofRows
private theorem box17156_7_gram46_run0_eq : (box17156_7_gram38_right.bind (run row17156Orientation.signs 21 0x3210a276a6724321402121303210a276a67221303210709491644021946021303210a276402121303210)) = box17156_7_gram46_run0 := by decide +kernel

private theorem box17156_7_gram46_run : box17156_7_gram38_right.bind (run row17156Orientation.signs 21 0x3210a276a6724321402121303210a276a67221303210709491644021946021303210a276402121303210) = box17156_7_gram46_run0 :=
  box17156_7_gram46_run0_eq

private def box17156_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram46_run0 0 0 1 6 (-70838004121503) false).map Grid.toRows)
private def box17156_7_gram46_left : Option (Grid 12) := box17156_7_gram46_leftRows.map Grid.ofRows
private theorem box17156_7_gram46_left_eq : splitChild? row17156Orientation.signs box17156_7_gram46_run0 0 0 1 6 (-70838004121503) false = box17156_7_gram46_left := by decide +kernel

private def box17156_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram46_run0 0 0 1 6 (-70838004121503) true).map Grid.toRows)
private def box17156_7_gram46_right : Option (Grid 12) := box17156_7_gram46_rightRows.map Grid.ofRows
private theorem box17156_7_gram46_right_eq : splitChild? row17156Orientation.signs box17156_7_gram46_run0 0 0 1 6 (-70838004121503) true = box17156_7_gram46_right := by decide +kernel

private def box17156_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram46_left.bind (run row17156Orientation.signs 11 0xa671712071647064b0427432a6727362a032a3216310))).map Grid.toRows)
private def box17156_7_gram47_run0 : Option (Grid 12) := box17156_7_gram47_run0Rows.map Grid.ofRows
private theorem box17156_7_gram47_run0_eq : (box17156_7_gram46_left.bind (run row17156Orientation.signs 11 0xa671712071647064b0427432a6727362a032a3216310)) = box17156_7_gram47_run0 := by decide +kernel

private theorem box17156_7_gram47_run : box17156_7_gram46_left.bind (run row17156Orientation.signs 11 0xa671712071647064b0427432a6727362a032a3216310) = box17156_7_gram47_run0 :=
  box17156_7_gram47_run0_eq

private def box17156_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram47_run0 0 0 1 6 (-93488898500249) false).map Grid.toRows)
private def box17156_7_gram47_left : Option (Grid 12) := box17156_7_gram47_leftRows.map Grid.ofRows
private theorem box17156_7_gram47_left_eq : splitChild? row17156Orientation.signs box17156_7_gram47_run0 0 0 1 6 (-93488898500249) false = box17156_7_gram47_left := by decide +kernel

private def box17156_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_7_gram47_run0 0 0 1 6 (-93488898500249) true).map Grid.toRows)
private def box17156_7_gram47_right : Option (Grid 12) := box17156_7_gram47_rightRows.map Grid.ofRows
private theorem box17156_7_gram47_right_eq : splitChild? row17156Orientation.signs box17156_7_gram47_run0 0 0 1 6 (-93488898500249) true = box17156_7_gram47_right := by decide +kernel

private def box17156_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram47_left.bind (run row17156Orientation.signs 32 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba6171205197918774a6716470649871a641918774a6a164a57287a19871a671a271a6417120a16471647064743287a173a1a671a321a276a16471647362a6416310))).map Grid.toRows)
private def box17156_7_gram48_run0 : Option (Grid 12) := box17156_7_gram48_run0Rows.map Grid.ofRows
private theorem box17156_7_gram48_run0_eq : (box17156_7_gram47_left.bind (run row17156Orientation.signs 32 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba6171205197918774a6716470649871a641918774a6a164a57287a19871a671a271a6417120a16471647064743287a173a1a671a321a276a16471647362a6416310)) = box17156_7_gram48_run0 := by decide +kernel

private def box17156_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram48_run0.bind (run row17156Orientation.signs 21 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba61))).map Grid.toRows)
private def box17156_7_gram48_run32 : Option (Grid 12) := box17156_7_gram48_run32Rows.map Grid.ofRows
private theorem box17156_7_gram48_run32_eq : (box17156_7_gram48_run0.bind (run row17156Orientation.signs 21 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba61)) = box17156_7_gram48_run32 := by decide +kernel

private theorem box17156_7_gram48_run : box17156_7_gram47_left.bind (run row17156Orientation.signs 53 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba6171205197918774a6716470649871a641918774a6a164a57287a19871a671a271a6417120a16471647064743287a173a1a671a321a276a16471647362a6416310) = box17156_7_gram48_run32 :=
  run_from_eq row17156Orientation.signs 32 21 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba6171205197918774a6716470649871a641918774a6a164a57287a19871a671a271a6417120a16471647064743287a173a1a671a321a276a16471647362a6416310 box17156_7_gram48_run0_eq (box17156_7_gram48_run32_eq)

def box17156_7_gram48 : Tree 12 := .close 53 0xa152a271a251a521712051a75197918751877164706487a1a5717120a5b8519774a67064a6718571ba6171205197918774a6716470649871a641918774a6a164a57287a19871a671a271a6417120a16471647064743287a173a1a671a321a276a16471647362a6416310
private theorem box17156_7_gram48_checked : box17156_7_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box17156_7_gram48_run (by decide +kernel)

private def box17156_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram47_right.bind (run row17156Orientation.signs 32 0xb975b7a4b9a37462a34297a1a981a971ba61a9619861a261b3414231a621a321b960712074a6b1a671a6b0a6a2767094a964a164a0649463916386a1a6714361a061a6416341863163216310))).map Grid.toRows)
private def box17156_7_gram49_run0 : Option (Grid 12) := box17156_7_gram49_run0Rows.map Grid.ofRows
private theorem box17156_7_gram49_run0_eq : (box17156_7_gram47_right.bind (run row17156Orientation.signs 32 0xb975b7a4b9a37462a34297a1a981a971ba61a9619861a261b3414231a621a321b960712074a6b1a671a6b0a6a2767094a964a164a0649463916386a1a6714361a061a6416341863163216310)) = box17156_7_gram49_run0 := by decide +kernel

private def box17156_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram49_run0.bind (run row17156Orientation.signs 6 0xb975b7a4b9a37462a34297a1))).map Grid.toRows)
private def box17156_7_gram49_run32 : Option (Grid 12) := box17156_7_gram49_run32Rows.map Grid.ofRows
private theorem box17156_7_gram49_run32_eq : (box17156_7_gram49_run0.bind (run row17156Orientation.signs 6 0xb975b7a4b9a37462a34297a1)) = box17156_7_gram49_run32 := by decide +kernel

private theorem box17156_7_gram49_run : box17156_7_gram47_right.bind (run row17156Orientation.signs 38 0xb975b7a4b9a37462a34297a1a981a971ba61a9619861a261b3414231a621a321b960712074a6b1a671a6b0a6a2767094a964a164a0649463916386a1a6714361a061a6416341863163216310) = box17156_7_gram49_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0xb975b7a4b9a37462a34297a1a981a971ba61a9619861a261b3414231a621a321b960712074a6b1a671a6b0a6a2767094a964a164a0649463916386a1a6714361a061a6416341863163216310 box17156_7_gram49_run0_eq (box17156_7_gram49_run32_eq)

def box17156_7_gram49 : Tree 12 := .close 38 0xb975b7a4b9a37462a34297a1a981a971ba61a9619861a261b3414231a621a321b960712074a6b1a671a6b0a6a2767094a964a164a0649463916386a1a6714361a061a6416341863163216310
private theorem box17156_7_gram49_checked : box17156_7_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram49_run (by decide +kernel)

def box17156_7_gram47 : Tree 12 := .split 11 0xa671712071647064b0427432a6727362a032a3216310 1 6 (-93488898500249) box17156_7_gram48 box17156_7_gram49
private theorem box17156_7_gram47_checked : box17156_7_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box17156_7_gram47_run box17156_7_gram47_left_eq box17156_7_gram47_right_eq box17156_7_gram48_checked box17156_7_gram49_checked

private def box17156_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_7_gram46_right.bind (run row17156Orientation.signs 3 0x326163416310))).map Grid.toRows)
private def box17156_7_gram50_run0 : Option (Grid 12) := box17156_7_gram50_run0Rows.map Grid.ofRows
private theorem box17156_7_gram50_run0_eq : (box17156_7_gram46_right.bind (run row17156Orientation.signs 3 0x326163416310)) = box17156_7_gram50_run0 := by decide +kernel

private theorem box17156_7_gram50_run : box17156_7_gram46_right.bind (run row17156Orientation.signs 3 0x326163416310) = box17156_7_gram50_run0 :=
  box17156_7_gram50_run0_eq

def box17156_7_gram50 : Tree 12 := .close 3 0x326163416310
private theorem box17156_7_gram50_checked : box17156_7_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box17156_7_gram50_run (by decide +kernel)

def box17156_7_gram46 : Tree 12 := .split 21 0x3210a276a6724321402121303210a276a67221303210709491644021946021303210a276402121303210 1 6 (-70838004121503) box17156_7_gram47 box17156_7_gram50
private theorem box17156_7_gram46_checked : box17156_7_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram46_run box17156_7_gram46_left_eq box17156_7_gram46_right_eq box17156_7_gram47_checked box17156_7_gram50_checked

def box17156_7_gram38 : Tree 12 := .split 1 0xa641 1 2 (79629502855513) box17156_7_gram39 box17156_7_gram46
private theorem box17156_7_gram38_checked : box17156_7_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_7_gram38_run box17156_7_gram38_left_eq box17156_7_gram38_right_eq box17156_7_gram39_checked box17156_7_gram46_checked

def box17156_7_gram0 : Tree 12 := .split 3 0x735251422140 1 6 (-116139792878994) box17156_7_gram1 box17156_7_gram38
private theorem box17156_7_gram0_checked : box17156_7_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_7_start = true :=
  Tree.checkToFrom_split_eq box17156_7_gram0_run box17156_7_gram0_left_eq box17156_7_gram0_right_eq box17156_7_gram1_checked box17156_7_gram38_checked

def box17156_7 : CoherenceTree 12 := .box box17156_7_gram0

theorem box17156_7_checked : box17156_7.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17156_7_gram0)
    box17156_7_start_eq box17156_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
