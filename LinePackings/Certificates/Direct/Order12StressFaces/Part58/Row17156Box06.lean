module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17156_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box17156_6_start : Option (Grid 12) := box17156_6_startRows.map Grid.ofRows
private theorem box17156_6_start_eq : (some (angleStart row17156Pattern row17156Cuts (206004498580110, 206373934487043))) = box17156_6_start := by decide +kernel

private def box17156_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_start.bind (run row17156Orientation.signs 2 0x73525142))).map Grid.toRows)
private def box17156_6_gram0_run0 : Option (Grid 12) := box17156_6_gram0_run0Rows.map Grid.ofRows
private theorem box17156_6_gram0_run0_eq : (box17156_6_start.bind (run row17156Orientation.signs 2 0x73525142)) = box17156_6_gram0_run0 := by decide +kernel

private theorem box17156_6_gram0_run : box17156_6_start.bind (run row17156Orientation.signs 2 0x73525142) = box17156_6_gram0_run0 :=
  box17156_6_gram0_run0_eq

private def box17156_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram0_run0 0 0 1 6 (-115447380884958) false).map Grid.toRows)
private def box17156_6_gram0_left : Option (Grid 12) := box17156_6_gram0_leftRows.map Grid.ofRows
private theorem box17156_6_gram0_left_eq : splitChild? row17156Orientation.signs box17156_6_gram0_run0 0 0 1 6 (-115447380884958) false = box17156_6_gram0_left := by decide +kernel

private def box17156_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram0_run0 0 0 1 6 (-115447380884958) true).map Grid.toRows)
private def box17156_6_gram0_right : Option (Grid 12) := box17156_6_gram0_rightRows.map Grid.ofRows
private theorem box17156_6_gram0_right_eq : splitChild? row17156Orientation.signs box17156_6_gram0_run0 0 0 1 6 (-115447380884958) true = box17156_6_gram0_right := by decide +kernel

private def box17156_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram0_left.bind (run row17156Orientation.signs 6 0xa276a642a276a642a2762160))).map Grid.toRows)
private def box17156_6_gram1_run0 : Option (Grid 12) := box17156_6_gram1_run0Rows.map Grid.ofRows
private theorem box17156_6_gram1_run0_eq : (box17156_6_gram0_left.bind (run row17156Orientation.signs 6 0xa276a642a276a642a2762160)) = box17156_6_gram1_run0 := by decide +kernel

private theorem box17156_6_gram1_run : box17156_6_gram0_left.bind (run row17156Orientation.signs 6 0xa276a642a276a642a2762160) = box17156_6_gram1_run0 :=
  box17156_6_gram1_run0_eq

private def box17156_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram1_run0 0 0 1 2 (76974812011838) false).map Grid.toRows)
private def box17156_6_gram1_left : Option (Grid 12) := box17156_6_gram1_leftRows.map Grid.ofRows
private theorem box17156_6_gram1_left_eq : splitChild? row17156Orientation.signs box17156_6_gram1_run0 0 0 1 2 (76974812011838) false = box17156_6_gram1_left := by decide +kernel

private def box17156_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram1_run0 0 0 1 2 (76974812011838) true).map Grid.toRows)
private def box17156_6_gram1_right : Option (Grid 12) := box17156_6_gram1_rightRows.map Grid.ofRows
private theorem box17156_6_gram1_right_eq : splitChild? row17156Orientation.signs box17156_6_gram1_run0 0 0 1 2 (76974812011838) true = box17156_6_gram1_right := by decide +kernel

private theorem box17156_6_gram2_run : box17156_6_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram1_left

private def box17156_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram1_left 0 0 1 6 (-160910657686001) false).map Grid.toRows)
private def box17156_6_gram2_left : Option (Grid 12) := box17156_6_gram2_leftRows.map Grid.ofRows
private theorem box17156_6_gram2_left_eq : splitChild? row17156Orientation.signs box17156_6_gram1_left 0 0 1 6 (-160910657686001) false = box17156_6_gram2_left := by decide +kernel

private def box17156_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram1_left 0 0 1 6 (-160910657686001) true).map Grid.toRows)
private def box17156_6_gram2_right : Option (Grid 12) := box17156_6_gram2_rightRows.map Grid.ofRows
private theorem box17156_6_gram2_right_eq : splitChild? row17156Orientation.signs box17156_6_gram1_left 0 0 1 6 (-160910657686001) true = box17156_6_gram2_right := by decide +kernel

private def box17156_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_6_gram3_run0 : Option (Grid 12) := box17156_6_gram3_run0Rows.map Grid.ofRows
private theorem box17156_6_gram3_run0_eq : (box17156_6_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_6_gram3_run0 := by decide +kernel

private theorem box17156_6_gram3_run : box17156_6_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_6_gram3_run0 :=
  box17156_6_gram3_run0_eq

private def box17156_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram3_run0 0 0 1 2 (47467471174093) false).map Grid.toRows)
private def box17156_6_gram3_left : Option (Grid 12) := box17156_6_gram3_leftRows.map Grid.ofRows
private theorem box17156_6_gram3_left_eq : splitChild? row17156Orientation.signs box17156_6_gram3_run0 0 0 1 2 (47467471174093) false = box17156_6_gram3_left := by decide +kernel

private def box17156_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram3_run0 0 0 1 2 (47467471174093) true).map Grid.toRows)
private def box17156_6_gram3_right : Option (Grid 12) := box17156_6_gram3_rightRows.map Grid.ofRows
private theorem box17156_6_gram3_right_eq : splitChild? row17156Orientation.signs box17156_6_gram3_run0 0 0 1 2 (47467471174093) true = box17156_6_gram3_right := by decide +kernel

private theorem box17156_6_gram4_run : box17156_6_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram3_left

private def box17156_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram3_left 0 0 1 6 (-183642296086522) false).map Grid.toRows)
private def box17156_6_gram4_left : Option (Grid 12) := box17156_6_gram4_leftRows.map Grid.ofRows
private theorem box17156_6_gram4_left_eq : splitChild? row17156Orientation.signs box17156_6_gram3_left 0 0 1 6 (-183642296086522) false = box17156_6_gram4_left := by decide +kernel

private def box17156_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram3_left 0 0 1 6 (-183642296086522) true).map Grid.toRows)
private def box17156_6_gram4_right : Option (Grid 12) := box17156_6_gram4_rightRows.map Grid.ofRows
private theorem box17156_6_gram4_right_eq : splitChild? row17156Orientation.signs box17156_6_gram3_left 0 0 1 6 (-183642296086522) true = box17156_6_gram4_right := by decide +kernel

private def box17156_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_6_gram5_run0 : Option (Grid 12) := box17156_6_gram5_run0Rows.map Grid.ofRows
private theorem box17156_6_gram5_run0_eq : (box17156_6_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_6_gram5_run0 := by decide +kernel

private theorem box17156_6_gram5_run : box17156_6_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_6_gram5_run0 :=
  box17156_6_gram5_run0_eq

def box17156_6_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_6_gram5_checked : box17156_6_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram5_run (by decide +kernel)

private theorem box17156_6_gram6_run : box17156_6_gram4_right.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram4_right :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram4_right

private def box17156_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram4_right 0 0 1 2 (33765789630035) false).map Grid.toRows)
private def box17156_6_gram6_left : Option (Grid 12) := box17156_6_gram6_leftRows.map Grid.ofRows
private theorem box17156_6_gram6_left_eq : splitChild? row17156Orientation.signs box17156_6_gram4_right 0 0 1 2 (33765789630035) false = box17156_6_gram6_left := by decide +kernel

private def box17156_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram4_right 0 0 1 2 (33765789630035) true).map Grid.toRows)
private def box17156_6_gram6_right : Option (Grid 12) := box17156_6_gram6_rightRows.map Grid.ofRows
private theorem box17156_6_gram6_right_eq : splitChild? row17156Orientation.signs box17156_6_gram4_right 0 0 1 2 (33765789630035) true = box17156_6_gram6_right := by decide +kernel

private def box17156_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210))).map Grid.toRows)
private def box17156_6_gram7_run0 : Option (Grid 12) := box17156_6_gram7_run0Rows.map Grid.ofRows
private theorem box17156_6_gram7_run0_eq : (box17156_6_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210)) = box17156_6_gram7_run0 := by decide +kernel

private theorem box17156_6_gram7_run : box17156_6_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210) = box17156_6_gram7_run0 :=
  box17156_6_gram7_run0_eq

private def box17156_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram7_run0 0 0 1 6 (-172276476886262) false).map Grid.toRows)
private def box17156_6_gram7_left : Option (Grid 12) := box17156_6_gram7_leftRows.map Grid.ofRows
private theorem box17156_6_gram7_left_eq : splitChild? row17156Orientation.signs box17156_6_gram7_run0 0 0 1 6 (-172276476886262) false = box17156_6_gram7_left := by decide +kernel

private def box17156_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram7_run0 0 0 1 6 (-172276476886262) true).map Grid.toRows)
private def box17156_6_gram7_right : Option (Grid 12) := box17156_6_gram7_rightRows.map Grid.ofRows
private theorem box17156_6_gram7_right_eq : splitChild? row17156Orientation.signs box17156_6_gram7_run0 0 0 1 6 (-172276476886262) true = box17156_6_gram7_right := by decide +kernel

private def box17156_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram7_left.bind (run row17156Orientation.signs 20 0xa281a2718251852182a751979187518787a1987171647462a142a271749071627062946142616021))).map Grid.toRows)
private def box17156_6_gram8_run0 : Option (Grid 12) := box17156_6_gram8_run0Rows.map Grid.ofRows
private theorem box17156_6_gram8_run0_eq : (box17156_6_gram7_left.bind (run row17156Orientation.signs 20 0xa281a2718251852182a751979187518787a1987171647462a142a271749071627062946142616021)) = box17156_6_gram8_run0 := by decide +kernel

private theorem box17156_6_gram8_run : box17156_6_gram7_left.bind (run row17156Orientation.signs 20 0xa281a2718251852182a751979187518787a1987171647462a142a271749071627062946142616021) = box17156_6_gram8_run0 :=
  box17156_6_gram8_run0_eq

def box17156_6_gram8 : Tree 12 := .close 20 0xa281a2718251852182a751979187518787a1987171647462a142a271749071627062946142616021
private theorem box17156_6_gram8_checked : box17156_6_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram8_run (by decide +kernel)

private def box17156_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram7_right.bind (run row17156Orientation.signs 32 0x215454b3549351939183984384a251828432813282a19871a27154215321b3a882a751877164ba43a14287a1a2717421a3217164a142a2715197749671649461))).map Grid.toRows)
private def box17156_6_gram9_run0 : Option (Grid 12) := box17156_6_gram9_run0Rows.map Grid.ofRows
private theorem box17156_6_gram9_run0_eq : (box17156_6_gram7_right.bind (run row17156Orientation.signs 32 0x215454b3549351939183984384a251828432813282a19871a27154215321b3a882a751877164ba43a14287a1a2717421a3217164a142a2715197749671649461)) = box17156_6_gram9_run0 := by decide +kernel

private theorem box17156_6_gram9_run : box17156_6_gram7_right.bind (run row17156Orientation.signs 32 0x215454b3549351939183984384a251828432813282a19871a27154215321b3a882a751877164ba43a14287a1a2717421a3217164a142a2715197749671649461) = box17156_6_gram9_run0 :=
  box17156_6_gram9_run0_eq

def box17156_6_gram9 : Tree 12 := .close 32 0x215454b3549351939183984384a251828432813282a19871a27154215321b3a882a751877164ba43a14287a1a2717421a3217164a142a2715197749671649461
private theorem box17156_6_gram9_checked : box17156_6_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram9_run (by decide +kernel)

def box17156_6_gram7 : Tree 12 := .split 8 0x74969460716240314321602182103210 1 6 (-172276476886262) box17156_6_gram8 box17156_6_gram9
private theorem box17156_6_gram7_checked : box17156_6_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram7_run box17156_6_gram7_left_eq box17156_6_gram7_right_eq box17156_6_gram8_checked box17156_6_gram9_checked

private def box17156_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram6_right.bind (run row17156Orientation.signs 31 0xb15454b3b15254215321b3a8519791875187b2a47164a342ba3287a19871a2717421a321b3a8b2a47164ba43a3427432a2717321b2437162a32143213210))).map Grid.toRows)
private def box17156_6_gram10_run0 : Option (Grid 12) := box17156_6_gram10_run0Rows.map Grid.ofRows
private theorem box17156_6_gram10_run0_eq : (box17156_6_gram6_right.bind (run row17156Orientation.signs 31 0xb15454b3b15254215321b3a8519791875187b2a47164a342ba3287a19871a2717421a321b3a8b2a47164ba43a3427432a2717321b2437162a32143213210)) = box17156_6_gram10_run0 := by decide +kernel

private theorem box17156_6_gram10_run : box17156_6_gram6_right.bind (run row17156Orientation.signs 31 0xb15454b3b15254215321b3a8519791875187b2a47164a342ba3287a19871a2717421a321b3a8b2a47164ba43a3427432a2717321b2437162a32143213210) = box17156_6_gram10_run0 :=
  box17156_6_gram10_run0_eq

def box17156_6_gram10 : Tree 12 := .close 31 0xb15454b3b15254215321b3a8519791875187b2a47164a342ba3287a19871a2717421a321b3a8b2a47164ba43a3427432a2717321b2437162a32143213210
private theorem box17156_6_gram10_checked : box17156_6_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram10_run (by decide +kernel)

def box17156_6_gram6 : Tree 12 := .split 0 0x0 1 2 (33765789630035) box17156_6_gram7 box17156_6_gram10
private theorem box17156_6_gram6_checked : box17156_6_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram6_run box17156_6_gram6_left_eq box17156_6_gram6_right_eq box17156_6_gram7_checked box17156_6_gram10_checked

def box17156_6_gram4 : Tree 12 := .split 0 0x0 1 6 (-183642296086522) box17156_6_gram5 box17156_6_gram6
private theorem box17156_6_gram4_checked : box17156_6_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram4_run box17156_6_gram4_left_eq box17156_6_gram4_right_eq box17156_6_gram5_checked box17156_6_gram6_checked

private def box17156_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_6_gram11_run0 : Option (Grid 12) := box17156_6_gram11_run0Rows.map Grid.ofRows
private theorem box17156_6_gram11_run0_eq : (box17156_6_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_6_gram11_run0 := by decide +kernel

private theorem box17156_6_gram11_run : box17156_6_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_6_gram11_run0 :=
  box17156_6_gram11_run0_eq

def box17156_6_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_6_gram11_checked : box17156_6_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram11_run (by decide +kernel)

def box17156_6_gram3 : Tree 12 := .split 1 0x9160 1 2 (47467471174093) box17156_6_gram4 box17156_6_gram11
private theorem box17156_6_gram3_checked : box17156_6_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram3_run box17156_6_gram3_left_eq box17156_6_gram3_right_eq box17156_6_gram4_checked box17156_6_gram11_checked

private theorem box17156_6_gram12_run : box17156_6_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram2_right

private def box17156_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram2_right 0 0 1 2 (48519460048908) false).map Grid.toRows)
private def box17156_6_gram12_left : Option (Grid 12) := box17156_6_gram12_leftRows.map Grid.ofRows
private theorem box17156_6_gram12_left_eq : splitChild? row17156Orientation.signs box17156_6_gram2_right 0 0 1 2 (48519460048908) false = box17156_6_gram12_left := by decide +kernel

private def box17156_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram2_right 0 0 1 2 (48519460048908) true).map Grid.toRows)
private def box17156_6_gram12_right : Option (Grid 12) := box17156_6_gram12_rightRows.map Grid.ofRows
private theorem box17156_6_gram12_right_eq : splitChild? row17156Orientation.signs box17156_6_gram2_right 0 0 1 2 (48519460048908) true = box17156_6_gram12_right := by decide +kernel

private theorem box17156_6_gram13_run : box17156_6_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram12_left

private def box17156_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram12_left 0 0 1 6 (-138179019285480) false).map Grid.toRows)
private def box17156_6_gram13_left : Option (Grid 12) := box17156_6_gram13_leftRows.map Grid.ofRows
private theorem box17156_6_gram13_left_eq : splitChild? row17156Orientation.signs box17156_6_gram12_left 0 0 1 6 (-138179019285480) false = box17156_6_gram13_left := by decide +kernel

private def box17156_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram12_left 0 0 1 6 (-138179019285480) true).map Grid.toRows)
private def box17156_6_gram13_right : Option (Grid 12) := box17156_6_gram13_rightRows.map Grid.ofRows
private theorem box17156_6_gram13_right_eq : splitChild? row17156Orientation.signs box17156_6_gram12_left 0 0 1 6 (-138179019285480) true = box17156_6_gram13_right := by decide +kernel

private theorem box17156_6_gram14_run : box17156_6_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_6_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_6_gram13_left

private def box17156_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram13_left 0 0 1 2 (34291784067443) false).map Grid.toRows)
private def box17156_6_gram14_left : Option (Grid 12) := box17156_6_gram14_leftRows.map Grid.ofRows
private theorem box17156_6_gram14_left_eq : splitChild? row17156Orientation.signs box17156_6_gram13_left 0 0 1 2 (34291784067443) false = box17156_6_gram14_left := by decide +kernel

private def box17156_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram13_left 0 0 1 2 (34291784067443) true).map Grid.toRows)
private def box17156_6_gram14_right : Option (Grid 12) := box17156_6_gram14_rightRows.map Grid.ofRows
private theorem box17156_6_gram14_right_eq : splitChild? row17156Orientation.signs box17156_6_gram13_left 0 0 1 2 (34291784067443) true = box17156_6_gram14_right := by decide +kernel

private def box17156_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram14_left.bind (run row17156Orientation.signs 8 0x74969143946040314321402182103210))).map Grid.toRows)
private def box17156_6_gram15_run0 : Option (Grid 12) := box17156_6_gram15_run0Rows.map Grid.ofRows
private theorem box17156_6_gram15_run0_eq : (box17156_6_gram14_left.bind (run row17156Orientation.signs 8 0x74969143946040314321402182103210)) = box17156_6_gram15_run0 := by decide +kernel

private theorem box17156_6_gram15_run : box17156_6_gram14_left.bind (run row17156Orientation.signs 8 0x74969143946040314321402182103210) = box17156_6_gram15_run0 :=
  box17156_6_gram15_run0_eq

private def box17156_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram15_run0 0 0 1 6 (-149544838485741) false).map Grid.toRows)
private def box17156_6_gram15_left : Option (Grid 12) := box17156_6_gram15_leftRows.map Grid.ofRows
private theorem box17156_6_gram15_left_eq : splitChild? row17156Orientation.signs box17156_6_gram15_run0 0 0 1 6 (-149544838485741) false = box17156_6_gram15_left := by decide +kernel

private def box17156_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram15_run0 0 0 1 6 (-149544838485741) true).map Grid.toRows)
private def box17156_6_gram15_right : Option (Grid 12) := box17156_6_gram15_rightRows.map Grid.ofRows
private theorem box17156_6_gram15_right_eq : splitChild? row17156Orientation.signs box17156_6_gram15_run0 0 0 1 6 (-149544838485741) true = box17156_6_gram15_right := by decide +kernel

private def box17156_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram15_left.bind (run row17156Orientation.signs 32 0x215454b3549351939183984384a251828432813282a132819871a271827154215321b3a882a791875187ba437162a14287a1a271a3217164a142a271742151977164749671629461))).map Grid.toRows)
private def box17156_6_gram16_run0 : Option (Grid 12) := box17156_6_gram16_run0Rows.map Grid.ofRows
private theorem box17156_6_gram16_run0_eq : (box17156_6_gram15_left.bind (run row17156Orientation.signs 32 0x215454b3549351939183984384a251828432813282a132819871a271827154215321b3a882a791875187ba437162a14287a1a271a3217164a142a271742151977164749671629461)) = box17156_6_gram16_run0 := by decide +kernel

private def box17156_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram16_run0.bind (run row17156Orientation.signs 4 0x215454b354935193))).map Grid.toRows)
private def box17156_6_gram16_run32 : Option (Grid 12) := box17156_6_gram16_run32Rows.map Grid.ofRows
private theorem box17156_6_gram16_run32_eq : (box17156_6_gram16_run0.bind (run row17156Orientation.signs 4 0x215454b354935193)) = box17156_6_gram16_run32 := by decide +kernel

private theorem box17156_6_gram16_run : box17156_6_gram15_left.bind (run row17156Orientation.signs 36 0x215454b3549351939183984384a251828432813282a132819871a271827154215321b3a882a791875187ba437162a14287a1a271a3217164a142a271742151977164749671629461) = box17156_6_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x215454b3549351939183984384a251828432813282a132819871a271827154215321b3a882a791875187ba437162a14287a1a271a3217164a142a271742151977164749671629461 box17156_6_gram16_run0_eq (box17156_6_gram16_run32_eq)

def box17156_6_gram16 : Tree 12 := .close 36 0x215454b3549351939183984384a251828432813282a132819871a271827154215321b3a882a791875187ba437162a14287a1a271a3217164a142a271742151977164749671629461
private theorem box17156_6_gram16_checked : box17156_6_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram16_run (by decide +kernel)

private def box17156_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram15_right.bind (run row17156Orientation.signs 11 0xa672a281a261a62182a7a672a14287a1a27171627164))).map Grid.toRows)
private def box17156_6_gram17_run0 : Option (Grid 12) := box17156_6_gram17_run0Rows.map Grid.ofRows
private theorem box17156_6_gram17_run0_eq : (box17156_6_gram15_right.bind (run row17156Orientation.signs 11 0xa672a281a261a62182a7a672a14287a1a27171627164)) = box17156_6_gram17_run0 := by decide +kernel

private theorem box17156_6_gram17_run : box17156_6_gram15_right.bind (run row17156Orientation.signs 11 0xa672a281a261a62182a7a672a14287a1a27171627164) = box17156_6_gram17_run0 :=
  box17156_6_gram17_run0_eq

def box17156_6_gram17 : Tree 12 := .close 11 0xa672a281a261a62182a7a672a14287a1a27171627164
private theorem box17156_6_gram17_checked : box17156_6_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram17_run (by decide +kernel)

def box17156_6_gram15 : Tree 12 := .split 8 0x74969143946040314321402182103210 1 6 (-149544838485741) box17156_6_gram16 box17156_6_gram17
private theorem box17156_6_gram15_checked : box17156_6_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram15_run box17156_6_gram15_left_eq box17156_6_gram15_right_eq box17156_6_gram16_checked box17156_6_gram17_checked

private def box17156_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram14_right.bind (run row17156Orientation.signs 32 0xa672a642a281a27682b5b2a4ba64a264a672a642a28182b5852182b5857187a1872182a182b3b243b3a8ba43a321a271716474969460716251425132432140213210))).map Grid.toRows)
private def box17156_6_gram18_run0 : Option (Grid 12) := box17156_6_gram18_run0Rows.map Grid.ofRows
private theorem box17156_6_gram18_run0_eq : (box17156_6_gram14_right.bind (run row17156Orientation.signs 32 0xa672a642a281a27682b5b2a4ba64a264a672a642a28182b5852182b5857187a1872182a182b3b243b3a8ba43a321a271716474969460716251425132432140213210)) = box17156_6_gram18_run0 := by decide +kernel

private def box17156_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram18_run0.bind (run row17156Orientation.signs 1 0xa672))).map Grid.toRows)
private def box17156_6_gram18_run32 : Option (Grid 12) := box17156_6_gram18_run32Rows.map Grid.ofRows
private theorem box17156_6_gram18_run32_eq : (box17156_6_gram18_run0.bind (run row17156Orientation.signs 1 0xa672)) = box17156_6_gram18_run32 := by decide +kernel

private theorem box17156_6_gram18_run : box17156_6_gram14_right.bind (run row17156Orientation.signs 33 0xa672a642a281a27682b5b2a4ba64a264a672a642a28182b5852182b5857187a1872182a182b3b243b3a8ba43a321a271716474969460716251425132432140213210) = box17156_6_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0xa672a642a281a27682b5b2a4ba64a264a672a642a28182b5852182b5857187a1872182a182b3b243b3a8ba43a321a271716474969460716251425132432140213210 box17156_6_gram18_run0_eq (box17156_6_gram18_run32_eq)

def box17156_6_gram18 : Tree 12 := .close 33 0xa672a642a281a27682b5b2a4ba64a264a672a642a28182b5852182b5857187a1872182a182b3b243b3a8ba43a321a271716474969460716251425132432140213210
private theorem box17156_6_gram18_checked : box17156_6_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram18_run (by decide +kernel)

def box17156_6_gram14 : Tree 12 := .split 0 0x0 1 2 (34291784067443) box17156_6_gram15 box17156_6_gram18
private theorem box17156_6_gram14_checked : box17156_6_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram14_run box17156_6_gram14_left_eq box17156_6_gram14_right_eq box17156_6_gram15_checked box17156_6_gram18_checked

private def box17156_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram13_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_6_gram19_run0 : Option (Grid 12) := box17156_6_gram19_run0Rows.map Grid.ofRows
private theorem box17156_6_gram19_run0_eq : (box17156_6_gram13_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_6_gram19_run0 := by decide +kernel

private theorem box17156_6_gram19_run : box17156_6_gram13_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_6_gram19_run0 :=
  box17156_6_gram19_run0_eq

private def box17156_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram19_run0 0 0 1 2 (34291784067443) false).map Grid.toRows)
private def box17156_6_gram19_left : Option (Grid 12) := box17156_6_gram19_leftRows.map Grid.ofRows
private theorem box17156_6_gram19_left_eq : splitChild? row17156Orientation.signs box17156_6_gram19_run0 0 0 1 2 (34291784067443) false = box17156_6_gram19_left := by decide +kernel

private def box17156_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram19_run0 0 0 1 2 (34291784067443) true).map Grid.toRows)
private def box17156_6_gram19_right : Option (Grid 12) := box17156_6_gram19_rightRows.map Grid.ofRows
private theorem box17156_6_gram19_right_eq : splitChild? row17156Orientation.signs box17156_6_gram19_run0 0 0 1 2 (34291784067443) true = box17156_6_gram19_right := by decide +kernel

private def box17156_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram19_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210))).map Grid.toRows)
private def box17156_6_gram20_run0 : Option (Grid 12) := box17156_6_gram20_run0Rows.map Grid.ofRows
private theorem box17156_6_gram20_run0_eq : (box17156_6_gram19_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210)) = box17156_6_gram20_run0 := by decide +kernel

private theorem box17156_6_gram20_run : box17156_6_gram19_left.bind (run row17156Orientation.signs 12 0x62a7a621a276a67171627164749694604031432140213210) = box17156_6_gram20_run0 :=
  box17156_6_gram20_run0_eq

def box17156_6_gram20 : Tree 12 := .close 12 0x62a7a621a276a67171627164749694604031432140213210
private theorem box17156_6_gram20_checked : box17156_6_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram20_run (by decide +kernel)

private def box17156_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram19_right.bind (run row17156Orientation.signs 31 0x21a882b5b2a4a142ba328571a2717120b3a85197ba43b2437162a342a1427032a27143217120716470934263916373626321749094606341432140213210))).map Grid.toRows)
private def box17156_6_gram21_run0 : Option (Grid 12) := box17156_6_gram21_run0Rows.map Grid.ofRows
private theorem box17156_6_gram21_run0_eq : (box17156_6_gram19_right.bind (run row17156Orientation.signs 31 0x21a882b5b2a4a142ba328571a2717120b3a85197ba43b2437162a342a1427032a27143217120716470934263916373626321749094606341432140213210)) = box17156_6_gram21_run0 := by decide +kernel

private theorem box17156_6_gram21_run : box17156_6_gram19_right.bind (run row17156Orientation.signs 31 0x21a882b5b2a4a142ba328571a2717120b3a85197ba43b2437162a342a1427032a27143217120716470934263916373626321749094606341432140213210) = box17156_6_gram21_run0 :=
  box17156_6_gram21_run0_eq

def box17156_6_gram21 : Tree 12 := .close 31 0x21a882b5b2a4a142ba328571a2717120b3a85197ba43b2437162a342a1427032a27143217120716470934263916373626321749094606341432140213210
private theorem box17156_6_gram21_checked : box17156_6_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram21_run (by decide +kernel)

def box17156_6_gram19 : Tree 12 := .split 2 0xa276a641 1 2 (34291784067443) box17156_6_gram20 box17156_6_gram21
private theorem box17156_6_gram19_checked : box17156_6_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram19_run box17156_6_gram19_left_eq box17156_6_gram19_right_eq box17156_6_gram20_checked box17156_6_gram21_checked

def box17156_6_gram13 : Tree 12 := .split 0 0x0 1 6 (-138179019285480) box17156_6_gram14 box17156_6_gram19
private theorem box17156_6_gram13_checked : box17156_6_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram13_run box17156_6_gram13_left_eq box17156_6_gram13_right_eq box17156_6_gram14_checked box17156_6_gram19_checked

private def box17156_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021))).map Grid.toRows)
private def box17156_6_gram22_run0 : Option (Grid 12) := box17156_6_gram22_run0Rows.map Grid.ofRows
private theorem box17156_6_gram22_run0_eq : (box17156_6_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021)) = box17156_6_gram22_run0 := by decide +kernel

private theorem box17156_6_gram22_run : box17156_6_gram12_right.bind (run row17156Orientation.signs 3 0x946051424021) = box17156_6_gram22_run0 :=
  box17156_6_gram22_run0_eq

private def box17156_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram22_run0 0 0 1 6 (-138179019285480) false).map Grid.toRows)
private def box17156_6_gram22_left : Option (Grid 12) := box17156_6_gram22_leftRows.map Grid.ofRows
private theorem box17156_6_gram22_left_eq : splitChild? row17156Orientation.signs box17156_6_gram22_run0 0 0 1 6 (-138179019285480) false = box17156_6_gram22_left := by decide +kernel

private def box17156_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram22_run0 0 0 1 6 (-138179019285480) true).map Grid.toRows)
private def box17156_6_gram22_right : Option (Grid 12) := box17156_6_gram22_rightRows.map Grid.ofRows
private theorem box17156_6_gram22_right_eq : splitChild? row17156Orientation.signs box17156_6_gram22_run0 0 0 1 6 (-138179019285480) true = box17156_6_gram22_right := by decide +kernel

private def box17156_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram22_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_6_gram23_run0 : Option (Grid 12) := box17156_6_gram23_run0Rows.map Grid.ofRows
private theorem box17156_6_gram23_run0_eq : (box17156_6_gram22_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_6_gram23_run0 := by decide +kernel

private theorem box17156_6_gram23_run : box17156_6_gram22_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_6_gram23_run0 :=
  box17156_6_gram23_run0_eq

private def box17156_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram23_run0 0 0 1 2 (62747136030373) false).map Grid.toRows)
private def box17156_6_gram23_left : Option (Grid 12) := box17156_6_gram23_leftRows.map Grid.ofRows
private theorem box17156_6_gram23_left_eq : splitChild? row17156Orientation.signs box17156_6_gram23_run0 0 0 1 2 (62747136030373) false = box17156_6_gram23_left := by decide +kernel

private def box17156_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram23_run0 0 0 1 2 (62747136030373) true).map Grid.toRows)
private def box17156_6_gram23_right : Option (Grid 12) := box17156_6_gram23_rightRows.map Grid.ofRows
private theorem box17156_6_gram23_right_eq : splitChild? row17156Orientation.signs box17156_6_gram23_run0 0 0 1 2 (62747136030373) true = box17156_6_gram23_right := by decide +kernel

private def box17156_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram23_left.bind (run row17156Orientation.signs 32 0x105353a251a2a382a281a2718271a5b8518782b5b2a47164a342ba328571a271a5217421a321b3a85187b2a47164ba43a572a342743287a1a27173217164b243716274325132732143213210))).map Grid.toRows)
private def box17156_6_gram24_run0 : Option (Grid 12) := box17156_6_gram24_run0Rows.map Grid.ofRows
private theorem box17156_6_gram24_run0_eq : (box17156_6_gram23_left.bind (run row17156Orientation.signs 32 0x105353a251a2a382a281a2718271a5b8518782b5b2a47164a342ba328571a271a5217421a321b3a85187b2a47164ba43a572a342743287a1a27173217164b243716274325132732143213210)) = box17156_6_gram24_run0 := by decide +kernel

private def box17156_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram24_run0.bind (run row17156Orientation.signs 6 0x105353a251a2a382a281a271))).map Grid.toRows)
private def box17156_6_gram24_run32 : Option (Grid 12) := box17156_6_gram24_run32Rows.map Grid.ofRows
private theorem box17156_6_gram24_run32_eq : (box17156_6_gram24_run0.bind (run row17156Orientation.signs 6 0x105353a251a2a382a281a271)) = box17156_6_gram24_run32 := by decide +kernel

private theorem box17156_6_gram24_run : box17156_6_gram23_left.bind (run row17156Orientation.signs 38 0x105353a251a2a382a281a2718271a5b8518782b5b2a47164a342ba328571a271a5217421a321b3a85187b2a47164ba43a572a342743287a1a27173217164b243716274325132732143213210) = box17156_6_gram24_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0x105353a251a2a382a281a2718271a5b8518782b5b2a47164a342ba328571a271a5217421a321b3a85187b2a47164ba43a572a342743287a1a27173217164b243716274325132732143213210 box17156_6_gram24_run0_eq (box17156_6_gram24_run32_eq)

def box17156_6_gram24 : Tree 12 := .close 38 0x105353a251a2a382a281a2718271a5b8518782b5b2a47164a342ba328571a271a5217421a321b3a85187b2a47164ba43a572a342743287a1a27173217164b243716274325132732143213210
private theorem box17156_6_gram24_checked : box17156_6_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram24_run (by decide +kernel)

private def box17156_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram23_right.bind (run row17156Orientation.signs 32 0xb2959285b975b7a4b2a4b983b952ba3298718571a271827187519231b3a8819751979187b2a471649163ba436372a34287a19871a27174217321732071647064b24371627432632143214021823073203210))).map Grid.toRows)
private def box17156_6_gram25_run0 : Option (Grid 12) := box17156_6_gram25_run0Rows.map Grid.ofRows
private theorem box17156_6_gram25_run0_eq : (box17156_6_gram23_right.bind (run row17156Orientation.signs 32 0xb2959285b975b7a4b2a4b983b952ba3298718571a271827187519231b3a8819751979187b2a471649163ba436372a34287a19871a27174217321732071647064b24371627432632143214021823073203210)) = box17156_6_gram25_run0 := by decide +kernel

private def box17156_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram25_run0.bind (run row17156Orientation.signs 9 0xb2959285b975b7a4b2a4b983b952ba329871))).map Grid.toRows)
private def box17156_6_gram25_run32 : Option (Grid 12) := box17156_6_gram25_run32Rows.map Grid.ofRows
private theorem box17156_6_gram25_run32_eq : (box17156_6_gram25_run0.bind (run row17156Orientation.signs 9 0xb2959285b975b7a4b2a4b983b952ba329871)) = box17156_6_gram25_run32 := by decide +kernel

private theorem box17156_6_gram25_run : box17156_6_gram23_right.bind (run row17156Orientation.signs 41 0xb2959285b975b7a4b2a4b983b952ba3298718571a271827187519231b3a8819751979187b2a471649163ba436372a34287a19871a27174217321732071647064b24371627432632143214021823073203210) = box17156_6_gram25_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0xb2959285b975b7a4b2a4b983b952ba3298718571a271827187519231b3a8819751979187b2a471649163ba436372a34287a19871a27174217321732071647064b24371627432632143214021823073203210 box17156_6_gram25_run0_eq (box17156_6_gram25_run32_eq)

def box17156_6_gram25 : Tree 12 := .close 41 0xb2959285b975b7a4b2a4b983b952ba3298718571a271827187519231b3a8819751979187b2a471649163ba436372a34287a19871a27174217321732071647064b24371627432632143214021823073203210
private theorem box17156_6_gram25_checked : box17156_6_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram25_run (by decide +kernel)

def box17156_6_gram23 : Tree 12 := .split 1 0x7162 1 2 (62747136030373) box17156_6_gram24 box17156_6_gram25
private theorem box17156_6_gram23_checked : box17156_6_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram23_run box17156_6_gram23_left_eq box17156_6_gram23_right_eq box17156_6_gram24_checked box17156_6_gram25_checked

private def box17156_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram22_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_6_gram26_run0 : Option (Grid 12) := box17156_6_gram26_run0Rows.map Grid.ofRows
private theorem box17156_6_gram26_run0_eq : (box17156_6_gram22_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_6_gram26_run0 := by decide +kernel

private theorem box17156_6_gram26_run : box17156_6_gram22_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_6_gram26_run0 :=
  box17156_6_gram26_run0_eq

private def box17156_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram26_run0 0 0 1 2 (62747136030373) false).map Grid.toRows)
private def box17156_6_gram26_left : Option (Grid 12) := box17156_6_gram26_leftRows.map Grid.ofRows
private theorem box17156_6_gram26_left_eq : splitChild? row17156Orientation.signs box17156_6_gram26_run0 0 0 1 2 (62747136030373) false = box17156_6_gram26_left := by decide +kernel

private def box17156_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram26_run0 0 0 1 2 (62747136030373) true).map Grid.toRows)
private def box17156_6_gram26_right : Option (Grid 12) := box17156_6_gram26_rightRows.map Grid.ofRows
private theorem box17156_6_gram26_right_eq : splitChild? row17156Orientation.signs box17156_6_gram26_run0 0 0 1 2 (62747136030373) true = box17156_6_gram26_right := by decide +kernel

private def box17156_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram26_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a342ba328571a2717120b3a87164703287a1ba617421a321712071647064a6727362a27174217120709473647164b2437432513263414321402173203210))).map Grid.toRows)
private def box17156_6_gram27_run0 : Option (Grid 12) := box17156_6_gram27_run0Rows.map Grid.ofRows
private theorem box17156_6_gram27_run0_eq : (box17156_6_gram26_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a4a342ba328571a2717120b3a87164703287a1ba617421a321712071647064a6727362a27174217120709473647164b2437432513263414321402173203210)) = box17156_6_gram27_run0 := by decide +kernel

private def box17156_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram27_run0.bind (run row17156Orientation.signs 3 0x312032a882b5))).map Grid.toRows)
private def box17156_6_gram27_run32 : Option (Grid 12) := box17156_6_gram27_run32Rows.map Grid.ofRows
private theorem box17156_6_gram27_run32_eq : (box17156_6_gram27_run0.bind (run row17156Orientation.signs 3 0x312032a882b5)) = box17156_6_gram27_run32 := by decide +kernel

private theorem box17156_6_gram27_run : box17156_6_gram26_left.bind (run row17156Orientation.signs 35 0x312032a882b5b2a4a342ba328571a2717120b3a87164703287a1ba617421a321712071647064a6727362a27174217120709473647164b2437432513263414321402173203210) = box17156_6_gram27_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x312032a882b5b2a4a342ba328571a2717120b3a87164703287a1ba617421a321712071647064a6727362a27174217120709473647164b2437432513263414321402173203210 box17156_6_gram27_run0_eq (box17156_6_gram27_run32_eq)

def box17156_6_gram27 : Tree 12 := .close 35 0x312032a882b5b2a4a342ba328571a2717120b3a87164703287a1ba617421a321712071647064a6727362a27174217120709473647164b2437432513263414321402173203210
private theorem box17156_6_gram27_checked : box17156_6_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram27_run (by decide +kernel)

private def box17156_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram26_right.bind (run row17156Orientation.signs 28 0x312032a882b5b2a4ba328571a271a3217120b3a85197918771647064ba43a34287a1a2717421712071647064b24374324321402173203210))).map Grid.toRows)
private def box17156_6_gram28_run0 : Option (Grid 12) := box17156_6_gram28_run0Rows.map Grid.ofRows
private theorem box17156_6_gram28_run0_eq : (box17156_6_gram26_right.bind (run row17156Orientation.signs 28 0x312032a882b5b2a4ba328571a271a3217120b3a85197918771647064ba43a34287a1a2717421712071647064b24374324321402173203210)) = box17156_6_gram28_run0 := by decide +kernel

private theorem box17156_6_gram28_run : box17156_6_gram26_right.bind (run row17156Orientation.signs 28 0x312032a882b5b2a4ba328571a271a3217120b3a85197918771647064ba43a34287a1a2717421712071647064b24374324321402173203210) = box17156_6_gram28_run0 :=
  box17156_6_gram28_run0_eq

def box17156_6_gram28 : Tree 12 := .close 28 0x312032a882b5b2a4ba328571a271a3217120b3a85197918771647064ba43a34287a1a2717421712071647064b24374324321402173203210
private theorem box17156_6_gram28_checked : box17156_6_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram28_run (by decide +kernel)

def box17156_6_gram26 : Tree 12 := .split 2 0xa276a641 1 2 (62747136030373) box17156_6_gram27 box17156_6_gram28
private theorem box17156_6_gram26_checked : box17156_6_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram26_run box17156_6_gram26_left_eq box17156_6_gram26_right_eq box17156_6_gram27_checked box17156_6_gram28_checked

def box17156_6_gram22 : Tree 12 := .split 3 0x946051424021 1 6 (-138179019285480) box17156_6_gram23 box17156_6_gram26
private theorem box17156_6_gram22_checked : box17156_6_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram22_run box17156_6_gram22_left_eq box17156_6_gram22_right_eq box17156_6_gram23_checked box17156_6_gram26_checked

def box17156_6_gram12 : Tree 12 := .split 0 0x0 1 2 (48519460048908) box17156_6_gram13 box17156_6_gram22
private theorem box17156_6_gram12_checked : box17156_6_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram12_run box17156_6_gram12_left_eq box17156_6_gram12_right_eq box17156_6_gram13_checked box17156_6_gram22_checked

def box17156_6_gram2 : Tree 12 := .split 0 0x0 1 6 (-160910657686001) box17156_6_gram3 box17156_6_gram12
private theorem box17156_6_gram2_checked : box17156_6_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram2_run box17156_6_gram2_left_eq box17156_6_gram2_right_eq box17156_6_gram3_checked box17156_6_gram12_checked

private def box17156_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram1_right.bind (run row17156Orientation.signs 15 0x712070644021749094602130321070944021946021303210402121303210))).map Grid.toRows)
private def box17156_6_gram29_run0 : Option (Grid 12) := box17156_6_gram29_run0Rows.map Grid.ofRows
private theorem box17156_6_gram29_run0_eq : (box17156_6_gram1_right.bind (run row17156Orientation.signs 15 0x712070644021749094602130321070944021946021303210402121303210)) = box17156_6_gram29_run0 := by decide +kernel

private theorem box17156_6_gram29_run : box17156_6_gram1_right.bind (run row17156Orientation.signs 15 0x712070644021749094602130321070944021946021303210402121303210) = box17156_6_gram29_run0 :=
  box17156_6_gram29_run0_eq

private def box17156_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram29_run0 0 0 1 6 (-148014156854556) false).map Grid.toRows)
private def box17156_6_gram29_left : Option (Grid 12) := box17156_6_gram29_leftRows.map Grid.ofRows
private theorem box17156_6_gram29_left_eq : splitChild? row17156Orientation.signs box17156_6_gram29_run0 0 0 1 6 (-148014156854556) false = box17156_6_gram29_left := by decide +kernel

private def box17156_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram29_run0 0 0 1 6 (-148014156854556) true).map Grid.toRows)
private def box17156_6_gram29_right : Option (Grid 12) := box17156_6_gram29_rightRows.map Grid.ofRows
private theorem box17156_6_gram29_right_eq : splitChild? row17156Orientation.signs box17156_6_gram29_run0 0 0 1 6 (-148014156854556) true = box17156_6_gram29_right := by decide +kernel

private def box17156_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram29_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_6_gram30_run0 : Option (Grid 12) := box17156_6_gram30_run0Rows.map Grid.ofRows
private theorem box17156_6_gram30_run0_eq : (box17156_6_gram29_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_6_gram30_run0 := by decide +kernel

private theorem box17156_6_gram30_run : box17156_6_gram29_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_6_gram30_run0 :=
  box17156_6_gram30_run0_eq

def box17156_6_gram30 : Tree 12 := .close 1 0x6021
private theorem box17156_6_gram30_checked : box17156_6_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram30_run (by decide +kernel)

private def box17156_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram29_right.bind (run row17156Orientation.signs 2 0x87a17164))).map Grid.toRows)
private def box17156_6_gram31_run0 : Option (Grid 12) := box17156_6_gram31_run0Rows.map Grid.ofRows
private theorem box17156_6_gram31_run0_eq : (box17156_6_gram29_right.bind (run row17156Orientation.signs 2 0x87a17164)) = box17156_6_gram31_run0 := by decide +kernel

private theorem box17156_6_gram31_run : box17156_6_gram29_right.bind (run row17156Orientation.signs 2 0x87a17164) = box17156_6_gram31_run0 :=
  box17156_6_gram31_run0_eq

private def box17156_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram31_run0 0 0 1 6 (-131730768869757) false).map Grid.toRows)
private def box17156_6_gram31_left : Option (Grid 12) := box17156_6_gram31_leftRows.map Grid.ofRows
private theorem box17156_6_gram31_left_eq : splitChild? row17156Orientation.signs box17156_6_gram31_run0 0 0 1 6 (-131730768869757) false = box17156_6_gram31_left := by decide +kernel

private def box17156_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram31_run0 0 0 1 6 (-131730768869757) true).map Grid.toRows)
private def box17156_6_gram31_right : Option (Grid 12) := box17156_6_gram31_rightRows.map Grid.ofRows
private theorem box17156_6_gram31_right_eq : splitChild? row17156Orientation.signs box17156_6_gram31_run0 0 0 1 6 (-131730768869757) true = box17156_6_gram31_right := by decide +kernel

private def box17156_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram31_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_6_gram32_run0 : Option (Grid 12) := box17156_6_gram32_run0Rows.map Grid.ofRows
private theorem box17156_6_gram32_run0_eq : (box17156_6_gram31_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_6_gram32_run0 := by decide +kernel

private theorem box17156_6_gram32_run : box17156_6_gram31_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_6_gram32_run0 :=
  box17156_6_gram32_run0_eq

def box17156_6_gram32 : Tree 12 := .close 1 0x6021
private theorem box17156_6_gram32_checked : box17156_6_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram32_run (by decide +kernel)

private def box17156_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram31_right.bind (run row17156Orientation.signs 8 0xba61a672a27151979187a2767164a641))).map Grid.toRows)
private def box17156_6_gram33_run0 : Option (Grid 12) := box17156_6_gram33_run0Rows.map Grid.ofRows
private theorem box17156_6_gram33_run0_eq : (box17156_6_gram31_right.bind (run row17156Orientation.signs 8 0xba61a672a27151979187a2767164a641)) = box17156_6_gram33_run0 := by decide +kernel

private theorem box17156_6_gram33_run : box17156_6_gram31_right.bind (run row17156Orientation.signs 8 0xba61a672a27151979187a2767164a641) = box17156_6_gram33_run0 :=
  box17156_6_gram33_run0_eq

private def box17156_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram33_run0 0 0 1 2 (89935199175744) false).map Grid.toRows)
private def box17156_6_gram33_left : Option (Grid 12) := box17156_6_gram33_leftRows.map Grid.ofRows
private theorem box17156_6_gram33_left_eq : splitChild? row17156Orientation.signs box17156_6_gram33_run0 0 0 1 2 (89935199175744) false = box17156_6_gram33_left := by decide +kernel

private def box17156_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram33_run0 0 0 1 2 (89935199175744) true).map Grid.toRows)
private def box17156_6_gram33_right : Option (Grid 12) := box17156_6_gram33_rightRows.map Grid.ofRows
private theorem box17156_6_gram33_right_eq : splitChild? row17156Orientation.signs box17156_6_gram33_run0 0 0 1 2 (89935199175744) true = box17156_6_gram33_right := by decide +kernel

private def box17156_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram33_left.bind (run row17156Orientation.signs 32 0xa521a5b885975197918751879875ba84a164716484a28432813287a182a19871a6718571a271742071205197918782b5b2a4a16471647064b243a672743287a18571a271823173214321402171203210))).map Grid.toRows)
private def box17156_6_gram34_run0 : Option (Grid 12) := box17156_6_gram34_run0Rows.map Grid.ofRows
private theorem box17156_6_gram34_run0_eq : (box17156_6_gram33_left.bind (run row17156Orientation.signs 32 0xa521a5b885975197918751879875ba84a164716484a28432813287a182a19871a6718571a271742071205197918782b5b2a4a16471647064b243a672743287a18571a271823173214321402171203210)) = box17156_6_gram34_run0 := by decide +kernel

private def box17156_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram34_run0.bind (run row17156Orientation.signs 8 0xa521a5b885975197918751879875ba84))).map Grid.toRows)
private def box17156_6_gram34_run32 : Option (Grid 12) := box17156_6_gram34_run32Rows.map Grid.ofRows
private theorem box17156_6_gram34_run32_eq : (box17156_6_gram34_run0.bind (run row17156Orientation.signs 8 0xa521a5b885975197918751879875ba84)) = box17156_6_gram34_run32 := by decide +kernel

private theorem box17156_6_gram34_run : box17156_6_gram33_left.bind (run row17156Orientation.signs 40 0xa521a5b885975197918751879875ba84a164716484a28432813287a182a19871a6718571a271742071205197918782b5b2a4a16471647064b243a672743287a18571a271823173214321402171203210) = box17156_6_gram34_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0xa521a5b885975197918751879875ba84a164716484a28432813287a182a19871a6718571a271742071205197918782b5b2a4a16471647064b243a672743287a18571a271823173214321402171203210 box17156_6_gram34_run0_eq (box17156_6_gram34_run32_eq)

def box17156_6_gram34 : Tree 12 := .close 40 0xa521a5b885975197918751879875ba84a164716484a28432813287a182a19871a6718571a271742071205197918782b5b2a4a16471647064b243a672743287a18571a271823173214321402171203210
private theorem box17156_6_gram34_checked : box17156_6_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram34_run (by decide +kernel)

private def box17156_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram33_right.bind (run row17156Orientation.signs 8 0x81979163716287a16321213071203210))).map Grid.toRows)
private def box17156_6_gram35_run0 : Option (Grid 12) := box17156_6_gram35_run0Rows.map Grid.ofRows
private theorem box17156_6_gram35_run0_eq : (box17156_6_gram33_right.bind (run row17156Orientation.signs 8 0x81979163716287a16321213071203210)) = box17156_6_gram35_run0 := by decide +kernel

private theorem box17156_6_gram35_run : box17156_6_gram33_right.bind (run row17156Orientation.signs 8 0x81979163716287a16321213071203210) = box17156_6_gram35_run0 :=
  box17156_6_gram35_run0_eq

def box17156_6_gram35 : Tree 12 := .close 8 0x81979163716287a16321213071203210
private theorem box17156_6_gram35_checked : box17156_6_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram35_run (by decide +kernel)

def box17156_6_gram33 : Tree 12 := .split 8 0xba61a672a27151979187a2767164a641 1 2 (89935199175744) box17156_6_gram34 box17156_6_gram35
private theorem box17156_6_gram33_checked : box17156_6_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram33_run box17156_6_gram33_left_eq box17156_6_gram33_right_eq box17156_6_gram34_checked box17156_6_gram35_checked

def box17156_6_gram31 : Tree 12 := .split 2 0x87a17164 1 6 (-131730768869757) box17156_6_gram32 box17156_6_gram33
private theorem box17156_6_gram31_checked : box17156_6_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram31_run box17156_6_gram31_left_eq box17156_6_gram31_right_eq box17156_6_gram32_checked box17156_6_gram33_checked

def box17156_6_gram29 : Tree 12 := .split 15 0x712070644021749094602130321070944021946021303210402121303210 1 6 (-148014156854556) box17156_6_gram30 box17156_6_gram31
private theorem box17156_6_gram29_checked : box17156_6_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram29_run box17156_6_gram29_left_eq box17156_6_gram29_right_eq box17156_6_gram30_checked box17156_6_gram31_checked

def box17156_6_gram1 : Tree 12 := .split 6 0xa276a642a276a642a2762160 1 2 (76974812011838) box17156_6_gram2 box17156_6_gram29
private theorem box17156_6_gram1_checked : box17156_6_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram1_run box17156_6_gram1_left_eq box17156_6_gram1_right_eq box17156_6_gram2_checked box17156_6_gram29_checked

private def box17156_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram0_right.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_6_gram36_run0 : Option (Grid 12) := box17156_6_gram36_run0Rows.map Grid.ofRows
private theorem box17156_6_gram36_run0_eq : (box17156_6_gram0_right.bind (run row17156Orientation.signs 1 0xa641)) = box17156_6_gram36_run0 := by decide +kernel

private theorem box17156_6_gram36_run : box17156_6_gram0_right.bind (run row17156Orientation.signs 1 0xa641) = box17156_6_gram36_run0 :=
  box17156_6_gram36_run0_eq

private def box17156_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram36_run0 0 0 1 2 (79199230761408) false).map Grid.toRows)
private def box17156_6_gram36_left : Option (Grid 12) := box17156_6_gram36_leftRows.map Grid.ofRows
private theorem box17156_6_gram36_left_eq : splitChild? row17156Orientation.signs box17156_6_gram36_run0 0 0 1 2 (79199230761408) false = box17156_6_gram36_left := by decide +kernel

private def box17156_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram36_run0 0 0 1 2 (79199230761408) true).map Grid.toRows)
private def box17156_6_gram36_right : Option (Grid 12) := box17156_6_gram36_rightRows.map Grid.ofRows
private theorem box17156_6_gram36_right_eq : splitChild? row17156Orientation.signs box17156_6_gram36_run0 0 0 1 2 (79199230761408) true = box17156_6_gram36_right := by decide +kernel

private def box17156_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram36_left.bind (run row17156Orientation.signs 8 0xa672a276a672a276a672a276a672a276))).map Grid.toRows)
private def box17156_6_gram37_run0 : Option (Grid 12) := box17156_6_gram37_run0Rows.map Grid.ofRows
private theorem box17156_6_gram37_run0_eq : (box17156_6_gram36_left.bind (run row17156Orientation.signs 8 0xa672a276a672a276a672a276a672a276)) = box17156_6_gram37_run0 := by decide +kernel

private theorem box17156_6_gram37_run : box17156_6_gram36_left.bind (run row17156Orientation.signs 8 0xa672a276a672a276a672a276a672a276) = box17156_6_gram37_run0 :=
  box17156_6_gram37_run0_eq

private def box17156_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram37_run0 0 0 1 6 (-69984104083916) false).map Grid.toRows)
private def box17156_6_gram37_left : Option (Grid 12) := box17156_6_gram37_leftRows.map Grid.ofRows
private theorem box17156_6_gram37_left_eq : splitChild? row17156Orientation.signs box17156_6_gram37_run0 0 0 1 6 (-69984104083916) false = box17156_6_gram37_left := by decide +kernel

private def box17156_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram37_run0 0 0 1 6 (-69984104083916) true).map Grid.toRows)
private def box17156_6_gram37_right : Option (Grid 12) := box17156_6_gram37_rightRows.map Grid.ofRows
private theorem box17156_6_gram37_right_eq : splitChild? row17156Orientation.signs box17156_6_gram37_run0 0 0 1 6 (-69984104083916) true = box17156_6_gram37_right := by decide +kernel

private def box17156_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram37_left.bind (run row17156Orientation.signs 4 0xa672a276a6416310))).map Grid.toRows)
private def box17156_6_gram38_run0 : Option (Grid 12) := box17156_6_gram38_run0Rows.map Grid.ofRows
private theorem box17156_6_gram38_run0_eq : (box17156_6_gram37_left.bind (run row17156Orientation.signs 4 0xa672a276a6416310)) = box17156_6_gram38_run0 := by decide +kernel

private theorem box17156_6_gram38_run : box17156_6_gram37_left.bind (run row17156Orientation.signs 4 0xa672a276a6416310) = box17156_6_gram38_run0 :=
  box17156_6_gram38_run0_eq

private def box17156_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram38_run0 0 0 1 2 (49631669423693) false).map Grid.toRows)
private def box17156_6_gram38_left : Option (Grid 12) := box17156_6_gram38_leftRows.map Grid.ofRows
private theorem box17156_6_gram38_left_eq : splitChild? row17156Orientation.signs box17156_6_gram38_run0 0 0 1 2 (49631669423693) false = box17156_6_gram38_left := by decide +kernel

private def box17156_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram38_run0 0 0 1 2 (49631669423693) true).map Grid.toRows)
private def box17156_6_gram38_right : Option (Grid 12) := box17156_6_gram38_rightRows.map Grid.ofRows
private theorem box17156_6_gram38_right_eq : splitChild? row17156Orientation.signs box17156_6_gram38_run0 0 0 1 2 (49631669423693) true = box17156_6_gram38_right := by decide +kernel

private def box17156_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram38_left.bind (run row17156Orientation.signs 5 0x21a6a164a672a261a621))).map Grid.toRows)
private def box17156_6_gram39_run0 : Option (Grid 12) := box17156_6_gram39_run0Rows.map Grid.ofRows
private theorem box17156_6_gram39_run0_eq : (box17156_6_gram38_left.bind (run row17156Orientation.signs 5 0x21a6a164a672a261a621)) = box17156_6_gram39_run0 := by decide +kernel

private theorem box17156_6_gram39_run : box17156_6_gram38_left.bind (run row17156Orientation.signs 5 0x21a6a164a672a261a621) = box17156_6_gram39_run0 :=
  box17156_6_gram39_run0_eq

def box17156_6_gram39 : Tree 12 := .close 5 0x21a6a164a672a261a621
private theorem box17156_6_gram39_checked : box17156_6_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram39_run (by decide +kernel)

private def box17156_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram38_right.bind (run row17156Orientation.signs 32 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a164869386a19871a6718571a271ba6186a7a1647164a57287a1a671a271742171207164706274327032b243736243616310736474326031736251425132634143213210))).map Grid.toRows)
private def box17156_6_gram40_run0 : Option (Grid 12) := box17156_6_gram40_run0Rows.map Grid.ofRows
private theorem box17156_6_gram40_run0_eq : (box17156_6_gram38_right.bind (run row17156Orientation.signs 32 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a164869386a19871a6718571a271ba6186a7a1647164a57287a1a671a271742171207164706274327032b243736243616310736474326031736251425132634143213210)) = box17156_6_gram40_run0 := by decide +kernel

private def box17156_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram40_run0.bind (run row17156Orientation.signs 26 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a1648693))).map Grid.toRows)
private def box17156_6_gram40_run32 : Option (Grid 12) := box17156_6_gram40_run32Rows.map Grid.ofRows
private theorem box17156_6_gram40_run32_eq : (box17156_6_gram40_run0.bind (run row17156Orientation.signs 26 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a1648693)) = box17156_6_gram40_run32 := by decide +kernel

private theorem box17156_6_gram40_run : box17156_6_gram38_right.bind (run row17156Orientation.signs 58 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a164869386a19871a6718571a271ba6186a7a1647164a57287a1a671a271742171207164706274327032b243736243616310736474326031736251425132634143213210) = box17156_6_gram40_run32 :=
  run_from_eq row17156Orientation.signs 32 26 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a164869386a19871a6718571a271ba6186a7a1647164a57287a1a671a271742171207164706274327032b243736243616310736474326031736251425132634143213210 box17156_6_gram40_run0_eq (box17156_6_gram40_run32_eq)

def box17156_6_gram40 : Tree 12 := .close 58 0x51a75197518791a671a5a175a983a382a67261727162a342a6819871a571a2718271a5b8519791875187718682b5b2a4a164869386a19871a6718571a271ba6186a7a1647164a57287a1a671a271742171207164706274327032b243736243616310736474326031736251425132634143213210
private theorem box17156_6_gram40_checked : box17156_6_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram40_run (by decide +kernel)

def box17156_6_gram38 : Tree 12 := .split 4 0xa672a276a6416310 1 2 (49631669423693) box17156_6_gram39 box17156_6_gram40
private theorem box17156_6_gram38_checked : box17156_6_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram38_run box17156_6_gram38_left_eq box17156_6_gram38_right_eq box17156_6_gram39_checked box17156_6_gram40_checked

private def box17156_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram37_right.bind (run row17156Orientation.signs 3 0xa672a261a621))).map Grid.toRows)
private def box17156_6_gram41_run0 : Option (Grid 12) := box17156_6_gram41_run0Rows.map Grid.ofRows
private theorem box17156_6_gram41_run0_eq : (box17156_6_gram37_right.bind (run row17156Orientation.signs 3 0xa672a261a621)) = box17156_6_gram41_run0 := by decide +kernel

private theorem box17156_6_gram41_run : box17156_6_gram37_right.bind (run row17156Orientation.signs 3 0xa672a261a621) = box17156_6_gram41_run0 :=
  box17156_6_gram41_run0_eq

def box17156_6_gram41 : Tree 12 := .close 3 0xa672a261a621
private theorem box17156_6_gram41_checked : box17156_6_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram41_run (by decide +kernel)

def box17156_6_gram37 : Tree 12 := .split 8 0xa672a276a672a276a672a276a672a276 1 6 (-69984104083916) box17156_6_gram38 box17156_6_gram41
private theorem box17156_6_gram37_checked : box17156_6_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box17156_6_gram37_run box17156_6_gram37_left_eq box17156_6_gram37_right_eq box17156_6_gram38_checked box17156_6_gram41_checked

private def box17156_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram36_right.bind (run row17156Orientation.signs 32 0xa276706474207064924394607420706482314321402121307420321070642130742070647420321091647064402121307420321070642130742032107064402121303210749094602130321070944021946021303210402121303210))).map Grid.toRows)
private def box17156_6_gram42_run0 : Option (Grid 12) := box17156_6_gram42_run0Rows.map Grid.ofRows
private theorem box17156_6_gram42_run0_eq : (box17156_6_gram36_right.bind (run row17156Orientation.signs 32 0xa276706474207064924394607420706482314321402121307420321070642130742070647420321091647064402121307420321070642130742032107064402121303210749094602130321070944021946021303210402121303210)) = box17156_6_gram42_run0 := by decide +kernel

private def box17156_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram42_run0.bind (run row17156Orientation.signs 14 0xa2767064742070649243946074207064823143214021213074203210))).map Grid.toRows)
private def box17156_6_gram42_run32 : Option (Grid 12) := box17156_6_gram42_run32Rows.map Grid.ofRows
private theorem box17156_6_gram42_run32_eq : (box17156_6_gram42_run0.bind (run row17156Orientation.signs 14 0xa2767064742070649243946074207064823143214021213074203210)) = box17156_6_gram42_run32 := by decide +kernel

private theorem box17156_6_gram42_run : box17156_6_gram36_right.bind (run row17156Orientation.signs 46 0xa276706474207064924394607420706482314321402121307420321070642130742070647420321091647064402121307420321070642130742032107064402121303210749094602130321070944021946021303210402121303210) = box17156_6_gram42_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0xa276706474207064924394607420706482314321402121307420321070642130742070647420321091647064402121307420321070642130742032107064402121303210749094602130321070944021946021303210402121303210 box17156_6_gram42_run0_eq (box17156_6_gram42_run32_eq)

private def box17156_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram42_run32 0 0 1 6 (-69984104083916) false).map Grid.toRows)
private def box17156_6_gram42_left : Option (Grid 12) := box17156_6_gram42_leftRows.map Grid.ofRows
private theorem box17156_6_gram42_left_eq : splitChild? row17156Orientation.signs box17156_6_gram42_run32 0 0 1 6 (-69984104083916) false = box17156_6_gram42_left := by decide +kernel

private def box17156_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_6_gram42_run32 0 0 1 6 (-69984104083916) true).map Grid.toRows)
private def box17156_6_gram42_right : Option (Grid 12) := box17156_6_gram42_rightRows.map Grid.ofRows
private theorem box17156_6_gram42_right_eq : splitChild? row17156Orientation.signs box17156_6_gram42_run32 0 0 1 6 (-69984104083916) true = box17156_6_gram42_right := by decide +kernel

private def box17156_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram42_left.bind (run row17156Orientation.signs 32 0x71a5a175a164716475a17120a5b88597519791875187706487a19871a5718571ba6171205197918774a671647064a572983287a182a1a671a2717420712071647064a6727420))).map Grid.toRows)
private def box17156_6_gram43_run0 : Option (Grid 12) := box17156_6_gram43_run0Rows.map Grid.ofRows
private theorem box17156_6_gram43_run0_eq : (box17156_6_gram42_left.bind (run row17156Orientation.signs 32 0x71a5a175a164716475a17120a5b88597519791875187706487a19871a5718571ba6171205197918774a671647064a572983287a182a1a671a2717420712071647064a6727420)) = box17156_6_gram43_run0 := by decide +kernel

private def box17156_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram43_run0.bind (run row17156Orientation.signs 3 0x71a5a175a164))).map Grid.toRows)
private def box17156_6_gram43_run32 : Option (Grid 12) := box17156_6_gram43_run32Rows.map Grid.ofRows
private theorem box17156_6_gram43_run32_eq : (box17156_6_gram43_run0.bind (run row17156Orientation.signs 3 0x71a5a175a164)) = box17156_6_gram43_run32 := by decide +kernel

private theorem box17156_6_gram43_run : box17156_6_gram42_left.bind (run row17156Orientation.signs 35 0x71a5a175a164716475a17120a5b88597519791875187706487a19871a5718571ba6171205197918774a671647064a572983287a182a1a671a2717420712071647064a6727420) = box17156_6_gram43_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x71a5a175a164716475a17120a5b88597519791875187706487a19871a5718571ba6171205197918774a671647064a572983287a182a1a671a2717420712071647064a6727420 box17156_6_gram43_run0_eq (box17156_6_gram43_run32_eq)

def box17156_6_gram43 : Tree 12 := .close 35 0x71a5a175a164716475a17120a5b88597519791875187706487a19871a5718571ba6171205197918774a671647064a572983287a182a1a671a2717420712071647064a6727420
private theorem box17156_6_gram43_checked : box17156_6_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_6_gram43_run (by decide +kernel)

private def box17156_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_6_gram42_right.bind (run row17156Orientation.signs 3 0x643163216310))).map Grid.toRows)
private def box17156_6_gram44_run0 : Option (Grid 12) := box17156_6_gram44_run0Rows.map Grid.ofRows
private theorem box17156_6_gram44_run0_eq : (box17156_6_gram42_right.bind (run row17156Orientation.signs 3 0x643163216310)) = box17156_6_gram44_run0 := by decide +kernel

private theorem box17156_6_gram44_run : box17156_6_gram42_right.bind (run row17156Orientation.signs 3 0x643163216310) = box17156_6_gram44_run0 :=
  box17156_6_gram44_run0_eq

def box17156_6_gram44 : Tree 12 := .close 3 0x643163216310
private theorem box17156_6_gram44_checked : box17156_6_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box17156_6_gram44_run (by decide +kernel)

def box17156_6_gram42 : Tree 12 := .split 46 0xa276706474207064924394607420706482314321402121307420321070642130742070647420321091647064402121307420321070642130742032107064402121303210749094602130321070944021946021303210402121303210 1 6 (-69984104083916) box17156_6_gram43 box17156_6_gram44
private theorem box17156_6_gram42_checked : box17156_6_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram36_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram42_run box17156_6_gram42_left_eq box17156_6_gram42_right_eq box17156_6_gram43_checked box17156_6_gram44_checked

def box17156_6_gram36 : Tree 12 := .split 1 0xa641 1 2 (79199230761408) box17156_6_gram37 box17156_6_gram42
private theorem box17156_6_gram36_checked : box17156_6_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_6_gram36_run box17156_6_gram36_left_eq box17156_6_gram36_right_eq box17156_6_gram37_checked box17156_6_gram42_checked

def box17156_6_gram0 : Tree 12 := .split 2 0x73525142 1 6 (-115447380884958) box17156_6_gram1 box17156_6_gram36
private theorem box17156_6_gram0_checked : box17156_6_gram0.checkToFrom row17156Orientation.signs (fun _ => false) box17156_6_start = true :=
  Tree.checkToFrom_split_eq box17156_6_gram0_run box17156_6_gram0_left_eq box17156_6_gram0_right_eq box17156_6_gram1_checked box17156_6_gram36_checked

def box17156_6 : CoherenceTree 12 := .box box17156_6_gram0

theorem box17156_6_checked : box17156_6.withAngles row17156Pattern row17156Orientation.signs row17156Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17156Pattern) (s := row17156Orientation.signs) (cuts := row17156Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box17156_6_gram0)
    box17156_6_start_eq box17156_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
