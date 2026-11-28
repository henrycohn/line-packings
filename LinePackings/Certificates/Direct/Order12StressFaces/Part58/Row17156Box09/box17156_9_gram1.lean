module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box09.Bounds

/-! # Gram checks for row 17156 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642))).map Grid.toRows)
private def box17156_9_gram1_run0 : Option (Grid 12) := box17156_9_gram1_run0Rows.map Grid.ofRows
private theorem box17156_9_gram1_run0_eq : (box17156_9_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642)) = box17156_9_gram1_run0 := by decide +kernel

private theorem box17156_9_gram1_run : box17156_9_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642) = box17156_9_gram1_run0 :=
  box17156_9_gram1_run0_eq

private def box17156_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram1_run0 0 0 1 2 (77096513922736) false).map Grid.toRows)
private def box17156_9_gram1_left : Option (Grid 12) := box17156_9_gram1_leftRows.map Grid.ofRows
private theorem box17156_9_gram1_left_eq : splitChild? row17156Orientation.signs box17156_9_gram1_run0 0 0 1 2 (77096513922736) false = box17156_9_gram1_left := by decide +kernel

private def box17156_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram1_run0 0 0 1 2 (77096513922736) true).map Grid.toRows)
private def box17156_9_gram1_right : Option (Grid 12) := box17156_9_gram1_rightRows.map Grid.ofRows
private theorem box17156_9_gram1_right_eq : splitChild? row17156Orientation.signs box17156_9_gram1_run0 0 0 1 2 (77096513922736) true = box17156_9_gram1_right := by decide +kernel

private theorem box17156_9_gram2_run : box17156_9_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram1_left

private def box17156_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram1_left 0 0 1 6 (-162505405643905) false).map Grid.toRows)
private def box17156_9_gram2_left : Option (Grid 12) := box17156_9_gram2_leftRows.map Grid.ofRows
private theorem box17156_9_gram2_left_eq : splitChild? row17156Orientation.signs box17156_9_gram1_left 0 0 1 6 (-162505405643905) false = box17156_9_gram2_left := by decide +kernel

private def box17156_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram1_left 0 0 1 6 (-162505405643905) true).map Grid.toRows)
private def box17156_9_gram2_right : Option (Grid 12) := box17156_9_gram2_rightRows.map Grid.ofRows
private theorem box17156_9_gram2_right_eq : splitChild? row17156Orientation.signs box17156_9_gram1_left 0 0 1 6 (-162505405643905) true = box17156_9_gram2_right := by decide +kernel

private def box17156_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_9_gram3_run0 : Option (Grid 12) := box17156_9_gram3_run0Rows.map Grid.ofRows
private theorem box17156_9_gram3_run0_eq : (box17156_9_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_9_gram3_run0 := by decide +kernel

private theorem box17156_9_gram3_run : box17156_9_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_9_gram3_run0 :=
  box17156_9_gram3_run0_eq

private def box17156_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram3_run0 0 0 1 2 (47351474653384) false).map Grid.toRows)
private def box17156_9_gram3_left : Option (Grid 12) := box17156_9_gram3_leftRows.map Grid.ofRows
private theorem box17156_9_gram3_left_eq : splitChild? row17156Orientation.signs box17156_9_gram3_run0 0 0 1 2 (47351474653384) false = box17156_9_gram3_left := by decide +kernel

private def box17156_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram3_run0 0 0 1 2 (47351474653384) true).map Grid.toRows)
private def box17156_9_gram3_right : Option (Grid 12) := box17156_9_gram3_rightRows.map Grid.ofRows
private theorem box17156_9_gram3_right_eq : splitChild? row17156Orientation.signs box17156_9_gram3_run0 0 0 1 2 (47351474653384) true = box17156_9_gram3_right := by decide +kernel

private theorem box17156_9_gram4_run : box17156_9_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram3_left

private def box17156_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram3_left 0 0 1 6 (-184993823925873) false).map Grid.toRows)
private def box17156_9_gram4_left : Option (Grid 12) := box17156_9_gram4_leftRows.map Grid.ofRows
private theorem box17156_9_gram4_left_eq : splitChild? row17156Orientation.signs box17156_9_gram3_left 0 0 1 6 (-184993823925873) false = box17156_9_gram4_left := by decide +kernel

private def box17156_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram3_left 0 0 1 6 (-184993823925873) true).map Grid.toRows)
private def box17156_9_gram4_right : Option (Grid 12) := box17156_9_gram4_rightRows.map Grid.ofRows
private theorem box17156_9_gram4_right_eq : splitChild? row17156Orientation.signs box17156_9_gram3_left 0 0 1 6 (-184993823925873) true = box17156_9_gram4_right := by decide +kernel

private def box17156_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_9_gram5_run0 : Option (Grid 12) := box17156_9_gram5_run0Rows.map Grid.ofRows
private theorem box17156_9_gram5_run0_eq : (box17156_9_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_9_gram5_run0 := by decide +kernel

private theorem box17156_9_gram5_run : box17156_9_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_9_gram5_run0 :=
  box17156_9_gram5_run0_eq

def box17156_9_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_9_gram5_checked : box17156_9_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram5_run (by decide +kernel)

private def box17156_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram4_right.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_9_gram6_run0 : Option (Grid 12) := box17156_9_gram6_run0Rows.map Grid.ofRows
private theorem box17156_9_gram6_run0_eq : (box17156_9_gram4_right.bind (run row17156Orientation.signs 1 0x7162)) = box17156_9_gram6_run0 := by decide +kernel

private theorem box17156_9_gram6_run : box17156_9_gram4_right.bind (run row17156Orientation.signs 1 0x7162) = box17156_9_gram6_run0 :=
  box17156_9_gram6_run0_eq

private def box17156_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram6_run0 0 0 1 2 (35334440757649) false).map Grid.toRows)
private def box17156_9_gram6_left : Option (Grid 12) := box17156_9_gram6_leftRows.map Grid.ofRows
private theorem box17156_9_gram6_left_eq : splitChild? row17156Orientation.signs box17156_9_gram6_run0 0 0 1 2 (35334440757649) false = box17156_9_gram6_left := by decide +kernel

private def box17156_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram6_run0 0 0 1 2 (35334440757649) true).map Grid.toRows)
private def box17156_9_gram6_right : Option (Grid 12) := box17156_9_gram6_rightRows.map Grid.ofRows
private theorem box17156_9_gram6_right_eq : splitChild? row17156Orientation.signs box17156_9_gram6_run0 0 0 1 2 (35334440757649) true = box17156_9_gram6_right := by decide +kernel

private def box17156_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210))).map Grid.toRows)
private def box17156_9_gram7_run0 : Option (Grid 12) := box17156_9_gram7_run0Rows.map Grid.ofRows
private theorem box17156_9_gram7_run0_eq : (box17156_9_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210)) = box17156_9_gram7_run0 := by decide +kernel

private theorem box17156_9_gram7_run : box17156_9_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210) = box17156_9_gram7_run0 :=
  box17156_9_gram7_run0_eq

private def box17156_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram7_run0 0 0 1 6 (-173749614784889) false).map Grid.toRows)
private def box17156_9_gram7_left : Option (Grid 12) := box17156_9_gram7_leftRows.map Grid.ofRows
private theorem box17156_9_gram7_left_eq : splitChild? row17156Orientation.signs box17156_9_gram7_run0 0 0 1 6 (-173749614784889) false = box17156_9_gram7_left := by decide +kernel

private def box17156_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram7_run0 0 0 1 6 (-173749614784889) true).map Grid.toRows)
private def box17156_9_gram7_right : Option (Grid 12) := box17156_9_gram7_rightRows.map Grid.ofRows
private theorem box17156_9_gram7_right_eq : splitChild? row17156Orientation.signs box17156_9_gram7_run0 0 0 1 6 (-173749614784889) true = box17156_9_gram7_right := by decide +kernel

private def box17156_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram7_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_9_gram8_run0 : Option (Grid 12) := box17156_9_gram8_run0Rows.map Grid.ofRows
private theorem box17156_9_gram8_run0_eq : (box17156_9_gram7_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_9_gram8_run0 := by decide +kernel

private theorem box17156_9_gram8_run : box17156_9_gram7_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_9_gram8_run0 :=
  box17156_9_gram8_run0_eq

def box17156_9_gram8 : Tree 12 := .close 1 0x6210
private theorem box17156_9_gram8_checked : box17156_9_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram8_run (by decide +kernel)

private def box17156_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram7_right.bind (run row17156Orientation.signs 32 0x51b4b15454b351939183b152813282a19871a27154215321b3a882a7519791875187b2a47164ba43a14287a19871a2717421a3217164a142a271742174a67164a672a142a271749671649461))).map Grid.toRows)
private def box17156_9_gram9_run0 : Option (Grid 12) := box17156_9_gram9_run0Rows.map Grid.ofRows
private theorem box17156_9_gram9_run0_eq : (box17156_9_gram7_right.bind (run row17156Orientation.signs 32 0x51b4b15454b351939183b152813282a19871a27154215321b3a882a7519791875187b2a47164ba43a14287a19871a2717421a3217164a142a271742174a67164a672a142a271749671649461)) = box17156_9_gram9_run0 := by decide +kernel

private def box17156_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram9_run0.bind (run row17156Orientation.signs 6 0x51b4b15454b351939183b152))).map Grid.toRows)
private def box17156_9_gram9_run32 : Option (Grid 12) := box17156_9_gram9_run32Rows.map Grid.ofRows
private theorem box17156_9_gram9_run32_eq : (box17156_9_gram9_run0.bind (run row17156Orientation.signs 6 0x51b4b15454b351939183b152)) = box17156_9_gram9_run32 := by decide +kernel

private theorem box17156_9_gram9_run : box17156_9_gram7_right.bind (run row17156Orientation.signs 38 0x51b4b15454b351939183b152813282a19871a27154215321b3a882a7519791875187b2a47164ba43a14287a19871a2717421a3217164a142a271742174a67164a672a142a271749671649461) = box17156_9_gram9_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0x51b4b15454b351939183b152813282a19871a27154215321b3a882a7519791875187b2a47164ba43a14287a19871a2717421a3217164a142a271742174a67164a672a142a271749671649461 box17156_9_gram9_run0_eq (box17156_9_gram9_run32_eq)

def box17156_9_gram9 : Tree 12 := .close 38 0x51b4b15454b351939183b152813282a19871a27154215321b3a882a7519791875187b2a47164ba43a14287a19871a2717421a3217164a142a271742174a67164a672a142a271749671649461
private theorem box17156_9_gram9_checked : box17156_9_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram9_run (by decide +kernel)

def box17156_9_gram7 : Tree 12 := .split 8 0x74969460716240314321602182103210 1 6 (-173749614784889) box17156_9_gram8 box17156_9_gram9
private theorem box17156_9_gram7_checked : box17156_9_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram7_run box17156_9_gram7_left_eq box17156_9_gram7_right_eq box17156_9_gram8_checked box17156_9_gram9_checked

private def box17156_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram6_right.bind (run row17156Orientation.signs 32 0x87628652863287a182a18571a27182616521869098b75197918751879087b975b7a47164869382738073ba43b7436172a342a142703287a19871a27174217321b9607364716474627162b06270627432426173216321432160213210))).map Grid.toRows)
private def box17156_9_gram10_run0 : Option (Grid 12) := box17156_9_gram10_run0Rows.map Grid.ofRows
private theorem box17156_9_gram10_run0_eq : (box17156_9_gram6_right.bind (run row17156Orientation.signs 32 0x87628652863287a182a18571a27182616521869098b75197918751879087b975b7a47164869382738073ba43b7436172a342a142703287a19871a27174217321b9607364716474627162b06270627432426173216321432160213210)) = box17156_9_gram10_run0 := by decide +kernel

private def box17156_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram10_run0.bind (run row17156Orientation.signs 14 0x87628652863287a182a18571a27182616521869098b7519791875187))).map Grid.toRows)
private def box17156_9_gram10_run32 : Option (Grid 12) := box17156_9_gram10_run32Rows.map Grid.ofRows
private theorem box17156_9_gram10_run32_eq : (box17156_9_gram10_run0.bind (run row17156Orientation.signs 14 0x87628652863287a182a18571a27182616521869098b7519791875187)) = box17156_9_gram10_run32 := by decide +kernel

private theorem box17156_9_gram10_run : box17156_9_gram6_right.bind (run row17156Orientation.signs 46 0x87628652863287a182a18571a27182616521869098b75197918751879087b975b7a47164869382738073ba43b7436172a342a142703287a19871a27174217321b9607364716474627162b06270627432426173216321432160213210) = box17156_9_gram10_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0x87628652863287a182a18571a27182616521869098b75197918751879087b975b7a47164869382738073ba43b7436172a342a142703287a19871a27174217321b9607364716474627162b06270627432426173216321432160213210 box17156_9_gram10_run0_eq (box17156_9_gram10_run32_eq)

def box17156_9_gram10 : Tree 12 := .close 46 0x87628652863287a182a18571a27182616521869098b75197918751879087b975b7a47164869382738073ba43b7436172a342a142703287a19871a27174217321b9607364716474627162b06270627432426173216321432160213210
private theorem box17156_9_gram10_checked : box17156_9_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram10_run (by decide +kernel)

def box17156_9_gram6 : Tree 12 := .split 1 0x7162 1 2 (35334440757649) box17156_9_gram7 box17156_9_gram10
private theorem box17156_9_gram6_checked : box17156_9_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram6_run box17156_9_gram6_left_eq box17156_9_gram6_right_eq box17156_9_gram7_checked box17156_9_gram10_checked

def box17156_9_gram4 : Tree 12 := .split 0 0x0 1 6 (-184993823925873) box17156_9_gram5 box17156_9_gram6
private theorem box17156_9_gram4_checked : box17156_9_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram4_run box17156_9_gram4_left_eq box17156_9_gram4_right_eq box17156_9_gram5_checked box17156_9_gram6_checked

private def box17156_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_9_gram11_run0 : Option (Grid 12) := box17156_9_gram11_run0Rows.map Grid.ofRows
private theorem box17156_9_gram11_run0_eq : (box17156_9_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_9_gram11_run0 := by decide +kernel

private theorem box17156_9_gram11_run : box17156_9_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_9_gram11_run0 :=
  box17156_9_gram11_run0_eq

def box17156_9_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_9_gram11_checked : box17156_9_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram11_run (by decide +kernel)

def box17156_9_gram3 : Tree 12 := .split 1 0x9160 1 2 (47351474653384) box17156_9_gram4 box17156_9_gram11
private theorem box17156_9_gram3_checked : box17156_9_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram3_run box17156_9_gram3_left_eq box17156_9_gram3_right_eq box17156_9_gram4_checked box17156_9_gram11_checked

private theorem box17156_9_gram12_run : box17156_9_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram2_right

private def box17156_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram2_right 0 0 1 2 (50206960392325) false).map Grid.toRows)
private def box17156_9_gram12_left : Option (Grid 12) := box17156_9_gram12_leftRows.map Grid.ofRows
private theorem box17156_9_gram12_left_eq : splitChild? row17156Orientation.signs box17156_9_gram2_right 0 0 1 2 (50206960392325) false = box17156_9_gram12_left := by decide +kernel

private def box17156_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram2_right 0 0 1 2 (50206960392325) true).map Grid.toRows)
private def box17156_9_gram12_right : Option (Grid 12) := box17156_9_gram12_rightRows.map Grid.ofRows
private theorem box17156_9_gram12_right_eq : splitChild? row17156Orientation.signs box17156_9_gram2_right 0 0 1 2 (50206960392325) true = box17156_9_gram12_right := by decide +kernel

private theorem box17156_9_gram13_run : box17156_9_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram12_left

private def box17156_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram12_left 0 0 1 6 (-140016987361937) false).map Grid.toRows)
private def box17156_9_gram13_left : Option (Grid 12) := box17156_9_gram13_leftRows.map Grid.ofRows
private theorem box17156_9_gram13_left_eq : splitChild? row17156Orientation.signs box17156_9_gram12_left 0 0 1 6 (-140016987361937) false = box17156_9_gram13_left := by decide +kernel

private def box17156_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram12_left 0 0 1 6 (-140016987361937) true).map Grid.toRows)
private def box17156_9_gram13_right : Option (Grid 12) := box17156_9_gram13_rightRows.map Grid.ofRows
private theorem box17156_9_gram13_right_eq : splitChild? row17156Orientation.signs box17156_9_gram12_left 0 0 1 6 (-140016987361937) true = box17156_9_gram13_right := by decide +kernel

private theorem box17156_9_gram14_run : box17156_9_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram13_left

private def box17156_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram13_left 0 0 1 2 (36762183627119) false).map Grid.toRows)
private def box17156_9_gram14_left : Option (Grid 12) := box17156_9_gram14_leftRows.map Grid.ofRows
private theorem box17156_9_gram14_left_eq : splitChild? row17156Orientation.signs box17156_9_gram13_left 0 0 1 2 (36762183627119) false = box17156_9_gram14_left := by decide +kernel

private def box17156_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram13_left 0 0 1 2 (36762183627119) true).map Grid.toRows)
private def box17156_9_gram14_right : Option (Grid 12) := box17156_9_gram14_rightRows.map Grid.ofRows
private theorem box17156_9_gram14_right_eq : splitChild? row17156Orientation.signs box17156_9_gram13_left 0 0 1 2 (36762183627119) true = box17156_9_gram14_right := by decide +kernel

private def box17156_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram14_left.bind (run row17156Orientation.signs 7 0x91439460b2435132432140213210))).map Grid.toRows)
private def box17156_9_gram15_run0 : Option (Grid 12) := box17156_9_gram15_run0Rows.map Grid.ofRows
private theorem box17156_9_gram15_run0_eq : (box17156_9_gram14_left.bind (run row17156Orientation.signs 7 0x91439460b2435132432140213210)) = box17156_9_gram15_run0 := by decide +kernel

private theorem box17156_9_gram15_run : box17156_9_gram14_left.bind (run row17156Orientation.signs 7 0x91439460b2435132432140213210) = box17156_9_gram15_run0 :=
  box17156_9_gram15_run0_eq

private def box17156_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram15_run0 0 0 1 6 (-151261196502921) false).map Grid.toRows)
private def box17156_9_gram15_left : Option (Grid 12) := box17156_9_gram15_leftRows.map Grid.ofRows
private theorem box17156_9_gram15_left_eq : splitChild? row17156Orientation.signs box17156_9_gram15_run0 0 0 1 6 (-151261196502921) false = box17156_9_gram15_left := by decide +kernel

private def box17156_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram15_run0 0 0 1 6 (-151261196502921) true).map Grid.toRows)
private def box17156_9_gram15_right : Option (Grid 12) := box17156_9_gram15_rightRows.map Grid.ofRows
private theorem box17156_9_gram15_right_eq : splitChild? row17156Orientation.signs box17156_9_gram15_run0 0 0 1 6 (-151261196502921) true = box17156_9_gram15_right := by decide +kernel

private def box17156_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram15_left.bind (run row17156Orientation.signs 21 0x82b5b2a4ba4382a18571a271a32182a7a14287a1a2717164742174a6a672a142a2717164749671629461))).map Grid.toRows)
private def box17156_9_gram16_run0 : Option (Grid 12) := box17156_9_gram16_run0Rows.map Grid.ofRows
private theorem box17156_9_gram16_run0_eq : (box17156_9_gram15_left.bind (run row17156Orientation.signs 21 0x82b5b2a4ba4382a18571a271a32182a7a14287a1a2717164742174a6a672a142a2717164749671629461)) = box17156_9_gram16_run0 := by decide +kernel

private theorem box17156_9_gram16_run : box17156_9_gram15_left.bind (run row17156Orientation.signs 21 0x82b5b2a4ba4382a18571a271a32182a7a14287a1a2717164742174a6a672a142a2717164749671629461) = box17156_9_gram16_run0 :=
  box17156_9_gram16_run0_eq

def box17156_9_gram16 : Tree 12 := .close 21 0x82b5b2a4ba4382a18571a271a32182a7a14287a1a2717164742174a6a672a142a2717164749671629461
private theorem box17156_9_gram16_checked : box17156_9_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram16_run (by decide +kernel)

private def box17156_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram15_right.bind (run row17156Orientation.signs 28 0x42b5b2a4ba8484a25482843282a1a2818571a271842182a782b5b2a4ba43a342a14287a18571a271519771627164b2434321749694614261))).map Grid.toRows)
private def box17156_9_gram17_run0 : Option (Grid 12) := box17156_9_gram17_run0Rows.map Grid.ofRows
private theorem box17156_9_gram17_run0_eq : (box17156_9_gram15_right.bind (run row17156Orientation.signs 28 0x42b5b2a4ba8484a25482843282a1a2818571a271842182a782b5b2a4ba43a342a14287a18571a271519771627164b2434321749694614261)) = box17156_9_gram17_run0 := by decide +kernel

private theorem box17156_9_gram17_run : box17156_9_gram15_right.bind (run row17156Orientation.signs 28 0x42b5b2a4ba8484a25482843282a1a2818571a271842182a782b5b2a4ba43a342a14287a18571a271519771627164b2434321749694614261) = box17156_9_gram17_run0 :=
  box17156_9_gram17_run0_eq

def box17156_9_gram17 : Tree 12 := .close 28 0x42b5b2a4ba8484a25482843282a1a2818571a271842182a782b5b2a4ba43a342a14287a18571a271519771627164b2434321749694614261
private theorem box17156_9_gram17_checked : box17156_9_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram17_run (by decide +kernel)

def box17156_9_gram15 : Tree 12 := .split 7 0x91439460b2435132432140213210 1 6 (-151261196502921) box17156_9_gram16 box17156_9_gram17
private theorem box17156_9_gram15_checked : box17156_9_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram15_run box17156_9_gram15_left_eq box17156_9_gram15_right_eq box17156_9_gram16_checked box17156_9_gram17_checked

private def box17156_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram14_right.bind (run row17156Orientation.signs 7 0xb243914371625432634143213210))).map Grid.toRows)
private def box17156_9_gram18_run0 : Option (Grid 12) := box17156_9_gram18_run0Rows.map Grid.ofRows
private theorem box17156_9_gram18_run0_eq : (box17156_9_gram14_right.bind (run row17156Orientation.signs 7 0xb243914371625432634143213210)) = box17156_9_gram18_run0 := by decide +kernel

private theorem box17156_9_gram18_run : box17156_9_gram14_right.bind (run row17156Orientation.signs 7 0xb243914371625432634143213210) = box17156_9_gram18_run0 :=
  box17156_9_gram18_run0_eq

private def box17156_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram18_run0 0 0 1 6 (-151261196502921) false).map Grid.toRows)
private def box17156_9_gram18_left : Option (Grid 12) := box17156_9_gram18_leftRows.map Grid.ofRows
private theorem box17156_9_gram18_left_eq : splitChild? row17156Orientation.signs box17156_9_gram18_run0 0 0 1 6 (-151261196502921) false = box17156_9_gram18_left := by decide +kernel

private def box17156_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram18_run0 0 0 1 6 (-151261196502921) true).map Grid.toRows)
private def box17156_9_gram18_right : Option (Grid 12) := box17156_9_gram18_rightRows.map Grid.ofRows
private theorem box17156_9_gram18_right_eq : splitChild? row17156Orientation.signs box17156_9_gram18_run0 0 0 1 6 (-151261196502921) true = box17156_9_gram18_right := by decide +kernel

private def box17156_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram18_left.bind (run row17156Orientation.signs 26 0x82b5b2a4b25454b3ba3282a18571a2715321b3a8518771648273ba43a342a14287a1a27174217321519773647164743273217162))).map Grid.toRows)
private def box17156_9_gram19_run0 : Option (Grid 12) := box17156_9_gram19_run0Rows.map Grid.ofRows
private theorem box17156_9_gram19_run0_eq : (box17156_9_gram18_left.bind (run row17156Orientation.signs 26 0x82b5b2a4b25454b3ba3282a18571a2715321b3a8518771648273ba43a342a14287a1a27174217321519773647164743273217162)) = box17156_9_gram19_run0 := by decide +kernel

private theorem box17156_9_gram19_run : box17156_9_gram18_left.bind (run row17156Orientation.signs 26 0x82b5b2a4b25454b3ba3282a18571a2715321b3a8518771648273ba43a342a14287a1a27174217321519773647164743273217162) = box17156_9_gram19_run0 :=
  box17156_9_gram19_run0_eq

def box17156_9_gram19 : Tree 12 := .close 26 0x82b5b2a4b25454b3ba3282a18571a2715321b3a8518771648273ba43a342a14287a1a27174217321519773647164743273217162
private theorem box17156_9_gram19_checked : box17156_9_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram19_run (by decide +kernel)

private theorem box17156_9_gram20_run : box17156_9_gram18_right.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram18_right :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram18_right

private def box17156_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram18_right 0 0 1 2 (43484572009722) false).map Grid.toRows)
private def box17156_9_gram20_left : Option (Grid 12) := box17156_9_gram20_leftRows.map Grid.ofRows
private theorem box17156_9_gram20_left_eq : splitChild? row17156Orientation.signs box17156_9_gram18_right 0 0 1 2 (43484572009722) false = box17156_9_gram20_left := by decide +kernel

private def box17156_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram18_right 0 0 1 2 (43484572009722) true).map Grid.toRows)
private def box17156_9_gram20_right : Option (Grid 12) := box17156_9_gram20_rightRows.map Grid.ofRows
private theorem box17156_9_gram20_right_eq : splitChild? row17156Orientation.signs box17156_9_gram18_right 0 0 1 2 (43484572009722) true = box17156_9_gram20_right := by decide +kernel

private def box17156_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram20_left.bind (run row17156Orientation.signs 24 0x82b5b28382a18571a271b3a88273ba43a342a14287a1a2717164b2437362716273527432513242616341732143213210))).map Grid.toRows)
private def box17156_9_gram21_run0 : Option (Grid 12) := box17156_9_gram21_run0Rows.map Grid.ofRows
private theorem box17156_9_gram21_run0_eq : (box17156_9_gram20_left.bind (run row17156Orientation.signs 24 0x82b5b28382a18571a271b3a88273ba43a342a14287a1a2717164b2437362716273527432513242616341732143213210)) = box17156_9_gram21_run0 := by decide +kernel

private theorem box17156_9_gram21_run : box17156_9_gram20_left.bind (run row17156Orientation.signs 24 0x82b5b28382a18571a271b3a88273ba43a342a14287a1a2717164b2437362716273527432513242616341732143213210) = box17156_9_gram21_run0 :=
  box17156_9_gram21_run0_eq

def box17156_9_gram21 : Tree 12 := .close 24 0x82b5b28382a18571a271b3a88273ba43a342a14287a1a2717164b2437362716273527432513242616341732143213210
private theorem box17156_9_gram21_checked : box17156_9_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram21_run (by decide +kernel)

private def box17156_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram20_right.bind (run row17156Orientation.signs 30 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421716473627162735251427432513263416321432173203210))).map Grid.toRows)
private def box17156_9_gram22_run0 : Option (Grid 12) := box17156_9_gram22_run0Rows.map Grid.ofRows
private theorem box17156_9_gram22_run0_eq : (box17156_9_gram20_right.bind (run row17156Orientation.signs 30 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421716473627162735251427432513263416321432173203210)) = box17156_9_gram22_run0 := by decide +kernel

private theorem box17156_9_gram22_run : box17156_9_gram20_right.bind (run row17156Orientation.signs 30 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421716473627162735251427432513263416321432173203210) = box17156_9_gram22_run0 :=
  box17156_9_gram22_run0_eq

def box17156_9_gram22 : Tree 12 := .close 30 0x82b5b25454b3b28382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421716473627162735251427432513263416321432173203210
private theorem box17156_9_gram22_checked : box17156_9_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram22_run (by decide +kernel)

def box17156_9_gram20 : Tree 12 := .split 0 0x0 1 2 (43484572009722) box17156_9_gram21 box17156_9_gram22
private theorem box17156_9_gram20_checked : box17156_9_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram20_run box17156_9_gram20_left_eq box17156_9_gram20_right_eq box17156_9_gram21_checked box17156_9_gram22_checked

def box17156_9_gram18 : Tree 12 := .split 7 0xb243914371625432634143213210 1 6 (-151261196502921) box17156_9_gram19 box17156_9_gram20
private theorem box17156_9_gram18_checked : box17156_9_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram18_run box17156_9_gram18_left_eq box17156_9_gram18_right_eq box17156_9_gram19_checked box17156_9_gram20_checked

def box17156_9_gram14 : Tree 12 := .split 0 0x0 1 2 (36762183627119) box17156_9_gram15 box17156_9_gram18
private theorem box17156_9_gram14_checked : box17156_9_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram14_run box17156_9_gram14_left_eq box17156_9_gram14_right_eq box17156_9_gram15_checked box17156_9_gram18_checked

private theorem box17156_9_gram23_run : box17156_9_gram13_right.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram13_right :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram13_right

private def box17156_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram13_right 0 0 1 2 (36762183627119) false).map Grid.toRows)
private def box17156_9_gram23_left : Option (Grid 12) := box17156_9_gram23_leftRows.map Grid.ofRows
private theorem box17156_9_gram23_left_eq : splitChild? row17156Orientation.signs box17156_9_gram13_right 0 0 1 2 (36762183627119) false = box17156_9_gram23_left := by decide +kernel

private def box17156_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram13_right 0 0 1 2 (36762183627119) true).map Grid.toRows)
private def box17156_9_gram23_right : Option (Grid 12) := box17156_9_gram23_rightRows.map Grid.ofRows
private theorem box17156_9_gram23_right_eq : splitChild? row17156Orientation.signs box17156_9_gram13_right 0 0 1 2 (36762183627119) true = box17156_9_gram23_right := by decide +kernel

private def box17156_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram23_left.bind (run row17156Orientation.signs 5 0x63414321426182103210))).map Grid.toRows)
private def box17156_9_gram24_run0 : Option (Grid 12) := box17156_9_gram24_run0Rows.map Grid.ofRows
private theorem box17156_9_gram24_run0_eq : (box17156_9_gram23_left.bind (run row17156Orientation.signs 5 0x63414321426182103210)) = box17156_9_gram24_run0 := by decide +kernel

private theorem box17156_9_gram24_run : box17156_9_gram23_left.bind (run row17156Orientation.signs 5 0x63414321426182103210) = box17156_9_gram24_run0 :=
  box17156_9_gram24_run0_eq

private def box17156_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram24_run0 0 0 1 6 (-128772778220953) false).map Grid.toRows)
private def box17156_9_gram24_left : Option (Grid 12) := box17156_9_gram24_leftRows.map Grid.ofRows
private theorem box17156_9_gram24_left_eq : splitChild? row17156Orientation.signs box17156_9_gram24_run0 0 0 1 6 (-128772778220953) false = box17156_9_gram24_left := by decide +kernel

private def box17156_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram24_run0 0 0 1 6 (-128772778220953) true).map Grid.toRows)
private def box17156_9_gram24_right : Option (Grid 12) := box17156_9_gram24_rightRows.map Grid.ofRows
private theorem box17156_9_gram24_right_eq : splitChild? row17156Orientation.signs box17156_9_gram24_run0 0 0 1 6 (-128772778220953) true = box17156_9_gram24_right := by decide +kernel

private def box17156_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram24_left.bind (run row17156Orientation.signs 16 0xa672a2818271a2618721a62182a7a164a67287a1a671a2717162716474624261))).map Grid.toRows)
private def box17156_9_gram25_run0 : Option (Grid 12) := box17156_9_gram25_run0Rows.map Grid.ofRows
private theorem box17156_9_gram25_run0_eq : (box17156_9_gram24_left.bind (run row17156Orientation.signs 16 0xa672a2818271a2618721a62182a7a164a67287a1a671a2717162716474624261)) = box17156_9_gram25_run0 := by decide +kernel

private theorem box17156_9_gram25_run : box17156_9_gram24_left.bind (run row17156Orientation.signs 16 0xa672a2818271a2618721a62182a7a164a67287a1a671a2717162716474624261) = box17156_9_gram25_run0 :=
  box17156_9_gram25_run0_eq

def box17156_9_gram25 : Tree 12 := .close 16 0xa672a2818271a2618721a62182a7a164a67287a1a671a2717162716474624261
private theorem box17156_9_gram25_checked : box17156_9_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram25_run (by decide +kernel)

private def box17156_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321))).map Grid.toRows)
private def box17156_9_gram26_run0 : Option (Grid 12) := box17156_9_gram26_run0Rows.map Grid.ofRows
private theorem box17156_9_gram26_run0_eq : (box17156_9_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321)) = box17156_9_gram26_run0 := by decide +kernel

private theorem box17156_9_gram26_run : box17156_9_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321) = box17156_9_gram26_run0 :=
  box17156_9_gram26_run0_eq

def box17156_9_gram26 : Tree 12 := .close 5 0x60323261634160316321
private theorem box17156_9_gram26_checked : box17156_9_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram26_run (by decide +kernel)

def box17156_9_gram24 : Tree 12 := .split 5 0x63414321426182103210 1 6 (-128772778220953) box17156_9_gram25 box17156_9_gram26
private theorem box17156_9_gram24_checked : box17156_9_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram24_run box17156_9_gram24_left_eq box17156_9_gram24_right_eq box17156_9_gram25_checked box17156_9_gram26_checked

private def box17156_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram23_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210))).map Grid.toRows)
private def box17156_9_gram27_run0 : Option (Grid 12) := box17156_9_gram27_run0Rows.map Grid.ofRows
private theorem box17156_9_gram27_run0_eq : (box17156_9_gram23_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210)) = box17156_9_gram27_run0 := by decide +kernel

private theorem box17156_9_gram27_run : box17156_9_gram23_right.bind (run row17156Orientation.signs 6 0x716474327362634143213210) = box17156_9_gram27_run0 :=
  box17156_9_gram27_run0_eq

private def box17156_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram27_run0 0 0 1 6 (-128772778220953) false).map Grid.toRows)
private def box17156_9_gram27_left : Option (Grid 12) := box17156_9_gram27_leftRows.map Grid.ofRows
private theorem box17156_9_gram27_left_eq : splitChild? row17156Orientation.signs box17156_9_gram27_run0 0 0 1 6 (-128772778220953) false = box17156_9_gram27_left := by decide +kernel

private def box17156_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram27_run0 0 0 1 6 (-128772778220953) true).map Grid.toRows)
private def box17156_9_gram27_right : Option (Grid 12) := box17156_9_gram27_rightRows.map Grid.ofRows
private theorem box17156_9_gram27_right_eq : splitChild? row17156Orientation.signs box17156_9_gram27_run0 0 0 1 6 (-128772778220953) true = box17156_9_gram27_right := by decide +kernel

private def box17156_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram27_left.bind (run row17156Orientation.signs 22 0x82b5b2a4ba3282a18571a2717120b3a88273ba43b243a342a142703287a1a271519791637362716242616321))).map Grid.toRows)
private def box17156_9_gram28_run0 : Option (Grid 12) := box17156_9_gram28_run0Rows.map Grid.ofRows
private theorem box17156_9_gram28_run0_eq : (box17156_9_gram27_left.bind (run row17156Orientation.signs 22 0x82b5b2a4ba3282a18571a2717120b3a88273ba43b243a342a142703287a1a271519791637362716242616321)) = box17156_9_gram28_run0 := by decide +kernel

private theorem box17156_9_gram28_run : box17156_9_gram27_left.bind (run row17156Orientation.signs 22 0x82b5b2a4ba3282a18571a2717120b3a88273ba43b243a342a142703287a1a271519791637362716242616321) = box17156_9_gram28_run0 :=
  box17156_9_gram28_run0_eq

def box17156_9_gram28 : Tree 12 := .close 22 0x82b5b2a4ba3282a18571a2717120b3a88273ba43b243a342a142703287a1a271519791637362716242616321
private theorem box17156_9_gram28_checked : box17156_9_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram28_run (by decide +kernel)

private def box17156_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram27_right.bind (run row17156Orientation.signs 3 0x631060316321))).map Grid.toRows)
private def box17156_9_gram29_run0 : Option (Grid 12) := box17156_9_gram29_run0Rows.map Grid.ofRows
private theorem box17156_9_gram29_run0_eq : (box17156_9_gram27_right.bind (run row17156Orientation.signs 3 0x631060316321)) = box17156_9_gram29_run0 := by decide +kernel

private theorem box17156_9_gram29_run : box17156_9_gram27_right.bind (run row17156Orientation.signs 3 0x631060316321) = box17156_9_gram29_run0 :=
  box17156_9_gram29_run0_eq

def box17156_9_gram29 : Tree 12 := .close 3 0x631060316321
private theorem box17156_9_gram29_checked : box17156_9_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram29_run (by decide +kernel)

def box17156_9_gram27 : Tree 12 := .split 6 0x716474327362634143213210 1 6 (-128772778220953) box17156_9_gram28 box17156_9_gram29
private theorem box17156_9_gram27_checked : box17156_9_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram27_run box17156_9_gram27_left_eq box17156_9_gram27_right_eq box17156_9_gram28_checked box17156_9_gram29_checked

def box17156_9_gram23 : Tree 12 := .split 0 0x0 1 2 (36762183627119) box17156_9_gram24 box17156_9_gram27
private theorem box17156_9_gram23_checked : box17156_9_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram23_run box17156_9_gram23_left_eq box17156_9_gram23_right_eq box17156_9_gram24_checked box17156_9_gram27_checked

def box17156_9_gram13 : Tree 12 := .split 0 0x0 1 6 (-140016987361937) box17156_9_gram14 box17156_9_gram23
private theorem box17156_9_gram13_checked : box17156_9_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram13_run box17156_9_gram13_left_eq box17156_9_gram13_right_eq box17156_9_gram14_checked box17156_9_gram23_checked

private theorem box17156_9_gram30_run : box17156_9_gram12_right.bind (run row17156Orientation.signs 0 0x0) = box17156_9_gram12_right :=
  run_from_zero row17156Orientation.signs 0 box17156_9_gram12_right

private def box17156_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram12_right 0 0 1 6 (-140016987361937) false).map Grid.toRows)
private def box17156_9_gram30_left : Option (Grid 12) := box17156_9_gram30_leftRows.map Grid.ofRows
private theorem box17156_9_gram30_left_eq : splitChild? row17156Orientation.signs box17156_9_gram12_right 0 0 1 6 (-140016987361937) false = box17156_9_gram30_left := by decide +kernel

private def box17156_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram12_right 0 0 1 6 (-140016987361937) true).map Grid.toRows)
private def box17156_9_gram30_right : Option (Grid 12) := box17156_9_gram30_rightRows.map Grid.ofRows
private theorem box17156_9_gram30_right_eq : splitChild? row17156Orientation.signs box17156_9_gram12_right 0 0 1 6 (-140016987361937) true = box17156_9_gram30_right := by decide +kernel

private def box17156_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram30_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_9_gram31_run0 : Option (Grid 12) := box17156_9_gram31_run0Rows.map Grid.ofRows
private theorem box17156_9_gram31_run0_eq : (box17156_9_gram30_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_9_gram31_run0 := by decide +kernel

private theorem box17156_9_gram31_run : box17156_9_gram30_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_9_gram31_run0 :=
  box17156_9_gram31_run0_eq

private def box17156_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram31_run0 0 0 1 2 (63651737157530) false).map Grid.toRows)
private def box17156_9_gram31_left : Option (Grid 12) := box17156_9_gram31_leftRows.map Grid.ofRows
private theorem box17156_9_gram31_left_eq : splitChild? row17156Orientation.signs box17156_9_gram31_run0 0 0 1 2 (63651737157530) false = box17156_9_gram31_left := by decide +kernel

private def box17156_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram31_run0 0 0 1 2 (63651737157530) true).map Grid.toRows)
private def box17156_9_gram31_right : Option (Grid 12) := box17156_9_gram31_rightRows.map Grid.ofRows
private theorem box17156_9_gram31_right_eq : splitChild? row17156Orientation.signs box17156_9_gram31_run0 0 0 1 2 (63651737157530) true = box17156_9_gram31_right := by decide +kernel

private def box17156_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram31_left.bind (run row17156Orientation.signs 27 0xa283a243a382a32182b5b2a4ba3282a18571a271a321b3a882a77164ba43a34287a1a27174217164b243716274325132732143213210))).map Grid.toRows)
private def box17156_9_gram32_run0 : Option (Grid 12) := box17156_9_gram32_run0Rows.map Grid.ofRows
private theorem box17156_9_gram32_run0_eq : (box17156_9_gram31_left.bind (run row17156Orientation.signs 27 0xa283a243a382a32182b5b2a4ba3282a18571a271a321b3a882a77164ba43a34287a1a27174217164b243716274325132732143213210)) = box17156_9_gram32_run0 := by decide +kernel

private theorem box17156_9_gram32_run : box17156_9_gram31_left.bind (run row17156Orientation.signs 27 0xa283a243a382a32182b5b2a4ba3282a18571a271a321b3a882a77164ba43a34287a1a27174217164b243716274325132732143213210) = box17156_9_gram32_run0 :=
  box17156_9_gram32_run0_eq

def box17156_9_gram32 : Tree 12 := .close 27 0xa283a243a382a32182b5b2a4ba3282a18571a271a321b3a882a77164ba43a34287a1a27174217164b243716274325132732143213210
private theorem box17156_9_gram32_checked : box17156_9_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram32_run (by decide +kernel)

private def box17156_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram31_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_9_gram33_run0 : Option (Grid 12) := box17156_9_gram33_run0Rows.map Grid.ofRows
private theorem box17156_9_gram33_run0_eq : (box17156_9_gram31_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_9_gram33_run0 := by decide +kernel

private theorem box17156_9_gram33_run : box17156_9_gram31_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_9_gram33_run0 :=
  box17156_9_gram33_run0_eq

def box17156_9_gram33 : Tree 12 := .close 1 0x6021
private theorem box17156_9_gram33_checked : box17156_9_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram33_run (by decide +kernel)

def box17156_9_gram31 : Tree 12 := .split 1 0x7162 1 2 (63651737157530) box17156_9_gram32 box17156_9_gram33
private theorem box17156_9_gram31_checked : box17156_9_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram31_run box17156_9_gram31_left_eq box17156_9_gram31_right_eq box17156_9_gram32_checked box17156_9_gram33_checked

private def box17156_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram30_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_9_gram34_run0 : Option (Grid 12) := box17156_9_gram34_run0Rows.map Grid.ofRows
private theorem box17156_9_gram34_run0_eq : (box17156_9_gram30_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_9_gram34_run0 := by decide +kernel

private theorem box17156_9_gram34_run : box17156_9_gram30_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_9_gram34_run0 :=
  box17156_9_gram34_run0_eq

private def box17156_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram34_run0 0 0 1 2 (63651737157530) false).map Grid.toRows)
private def box17156_9_gram34_left : Option (Grid 12) := box17156_9_gram34_leftRows.map Grid.ofRows
private theorem box17156_9_gram34_left_eq : splitChild? row17156Orientation.signs box17156_9_gram34_run0 0 0 1 2 (63651737157530) false = box17156_9_gram34_left := by decide +kernel

private def box17156_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram34_run0 0 0 1 2 (63651737157530) true).map Grid.toRows)
private def box17156_9_gram34_right : Option (Grid 12) := box17156_9_gram34_rightRows.map Grid.ofRows
private theorem box17156_9_gram34_right_eq : splitChild? row17156Orientation.signs box17156_9_gram34_run0 0 0 1 2 (63651737157530) true = box17156_9_gram34_right := by decide +kernel

private def box17156_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram34_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210))).map Grid.toRows)
private def box17156_9_gram35_run0 : Option (Grid 12) := box17156_9_gram35_run0Rows.map Grid.ofRows
private theorem box17156_9_gram35_run0_eq : (box17156_9_gram34_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210)) = box17156_9_gram35_run0 := by decide +kernel

private theorem box17156_9_gram35_run : box17156_9_gram34_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210) = box17156_9_gram35_run0 :=
  box17156_9_gram35_run0_eq

private def box17156_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram35_run0 0 0 1 6 (-128772778220953) false).map Grid.toRows)
private def box17156_9_gram35_left : Option (Grid 12) := box17156_9_gram35_leftRows.map Grid.ofRows
private theorem box17156_9_gram35_left_eq : splitChild? row17156Orientation.signs box17156_9_gram35_run0 0 0 1 6 (-128772778220953) false = box17156_9_gram35_left := by decide +kernel

private def box17156_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram35_run0 0 0 1 6 (-128772778220953) true).map Grid.toRows)
private def box17156_9_gram35_right : Option (Grid 12) := box17156_9_gram35_rightRows.map Grid.ofRows
private theorem box17156_9_gram35_right_eq : splitChild? row17156Orientation.signs box17156_9_gram35_run0 0 0 1 6 (-128772778220953) true = box17156_9_gram35_right := by decide +kernel

private def box17156_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram35_left.bind (run row17156Orientation.signs 32 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a27184217421a321b3a8a1647164a672a34287a1a27174217420712087a2703282a1732182b37362b3a873a8b2a47164ba61a32174a6b1a6a672a572a642a27171647162))).map Grid.toRows)
private def box17156_9_gram36_run0 : Option (Grid 12) := box17156_9_gram36_run0Rows.map Grid.ofRows
private theorem box17156_9_gram36_run0_eq : (box17156_9_gram35_left.bind (run row17156Orientation.signs 32 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a27184217421a321b3a8a1647164a672a34287a1a27174217420712087a2703282a1732182b37362b3a873a8b2a47164ba61a32174a6b1a6a672a572a642a27171647162)) = box17156_9_gram36_run0 := by decide +kernel

private def box17156_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram36_run0.bind (run row17156Orientation.signs 32 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a2718421))).map Grid.toRows)
private def box17156_9_gram36_run32 : Option (Grid 12) := box17156_9_gram36_run32Rows.map Grid.ofRows
private theorem box17156_9_gram36_run32_eq : (box17156_9_gram36_run0.bind (run row17156Orientation.signs 32 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a2718421)) = box17156_9_gram36_run32 := by decide +kernel

private def box17156_9_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram36_run32.bind (run row17156Orientation.signs 1 0xa276))).map Grid.toRows)
private def box17156_9_gram36_run64 : Option (Grid 12) := box17156_9_gram36_run64Rows.map Grid.ofRows
private theorem box17156_9_gram36_run64_eq : (box17156_9_gram36_run32.bind (run row17156Orientation.signs 1 0xa276)) = box17156_9_gram36_run64 := by decide +kernel

private theorem box17156_9_gram36_run : box17156_9_gram35_left.bind (run row17156Orientation.signs 65 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a27184217421a321b3a8a1647164a672a34287a1a27174217420712087a2703282a1732182b37362b3a873a8b2a47164ba61a32174a6b1a6a672a572a642a27171647162) = box17156_9_gram36_run64 :=
  run_from_eq row17156Orientation.signs 32 33 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a27184217421a321b3a8a1647164a672a34287a1a27174217420712087a2703282a1732182b37362b3a873a8b2a47164ba61a32174a6b1a6a672a572a642a27171647162 box17156_9_gram36_run0_eq (run_from_eq row17156Orientation.signs 32 1 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a2718421 box17156_9_gram36_run32_eq (box17156_9_gram36_run64_eq))

def box17156_9_gram36 : Tree 12 := .close 65 0xa276a295a964a6b3b6a3a9839483ba639463924384a263a243a2a382a672a64282a1a2819871a271a5b8b3a882b5b2a4a1647164a672a342ba32a5718571a27184217421a321b3a8a1647164a672a34287a1a27174217420712087a2703282a1732182b37362b3a873a8b2a47164ba61a32174a6b1a6a672a572a642a27171647162
private theorem box17156_9_gram36_checked : box17156_9_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram36_run (by decide +kernel)

private def box17156_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram35_right.bind (run row17156Orientation.signs 32 0x218782b5b2a48193ba63b2639163a672983287a182a18571a271923171206310b3a8519782739163ba4373627062a342a14287a1a27170616031a3216321716242616341))).map Grid.toRows)
private def box17156_9_gram37_run0 : Option (Grid 12) := box17156_9_gram37_run0Rows.map Grid.ofRows
private theorem box17156_9_gram37_run0_eq : (box17156_9_gram35_right.bind (run row17156Orientation.signs 32 0x218782b5b2a48193ba63b2639163a672983287a182a18571a271923171206310b3a8519782739163ba4373627062a342a14287a1a27170616031a3216321716242616341)) = box17156_9_gram37_run0 := by decide +kernel

private def box17156_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram37_run0.bind (run row17156Orientation.signs 2 0x218782b5))).map Grid.toRows)
private def box17156_9_gram37_run32 : Option (Grid 12) := box17156_9_gram37_run32Rows.map Grid.ofRows
private theorem box17156_9_gram37_run32_eq : (box17156_9_gram37_run0.bind (run row17156Orientation.signs 2 0x218782b5)) = box17156_9_gram37_run32 := by decide +kernel

private theorem box17156_9_gram37_run : box17156_9_gram35_right.bind (run row17156Orientation.signs 34 0x218782b5b2a48193ba63b2639163a672983287a182a18571a271923171206310b3a8519782739163ba4373627062a342a14287a1a27170616031a3216321716242616341) = box17156_9_gram37_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0x218782b5b2a48193ba63b2639163a672983287a182a18571a271923171206310b3a8519782739163ba4373627062a342a14287a1a27170616031a3216321716242616341 box17156_9_gram37_run0_eq (box17156_9_gram37_run32_eq)

def box17156_9_gram37 : Tree 12 := .close 34 0x218782b5b2a48193ba63b2639163a672983287a182a18571a271923171206310b3a8519782739163ba4373627062a342a14287a1a27170616031a3216321716242616341
private theorem box17156_9_gram37_checked : box17156_9_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram37_run (by decide +kernel)

def box17156_9_gram35 : Tree 12 := .split 9 0x716474969460b24351326341432140213210 1 6 (-128772778220953) box17156_9_gram36 box17156_9_gram37
private theorem box17156_9_gram35_checked : box17156_9_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram35_run box17156_9_gram35_left_eq box17156_9_gram35_right_eq box17156_9_gram36_checked box17156_9_gram37_checked

private def box17156_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram34_right.bind (run row17156Orientation.signs 32 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a32173217120b3a882a7b2a4a964a16471647064ba4373a2a672a34287a1a27174219460712071647064b243914370525142743251325032a0414321402173203210))).map Grid.toRows)
private def box17156_9_gram38_run0 : Option (Grid 12) := box17156_9_gram38_run0Rows.map Grid.ofRows
private theorem box17156_9_gram38_run0_eq : (box17156_9_gram34_right.bind (run row17156Orientation.signs 32 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a32173217120b3a882a7b2a4a964a16471647064ba4373a2a672a34287a1a27174219460712071647064b243914370525142743251325032a0414321402173203210)) = box17156_9_gram38_run0 := by decide +kernel

private def box17156_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram38_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a321))).map Grid.toRows)
private def box17156_9_gram38_run32 : Option (Grid 12) := box17156_9_gram38_run32Rows.map Grid.ofRows
private theorem box17156_9_gram38_run32_eq : (box17156_9_gram38_run0.bind (run row17156Orientation.signs 32 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a321)) = box17156_9_gram38_run32 := by decide +kernel

private def box17156_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram38_run32.bind (run row17156Orientation.signs 11 0xa96363a2a382a6726372a281a271a3217321a690a960))).map Grid.toRows)
private def box17156_9_gram38_run64 : Option (Grid 12) := box17156_9_gram38_run64Rows.map Grid.ofRows
private theorem box17156_9_gram38_run64_eq : (box17156_9_gram38_run32.bind (run row17156Orientation.signs 11 0xa96363a2a382a6726372a281a271a3217321a690a960)) = box17156_9_gram38_run64 := by decide +kernel

private theorem box17156_9_gram38_run : box17156_9_gram34_right.bind (run row17156Orientation.signs 75 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a32173217120b3a882a7b2a4a964a16471647064ba4373a2a672a34287a1a27174219460712071647064b243914370525142743251325032a0414321402173203210) = box17156_9_gram38_run64 :=
  run_from_eq row17156Orientation.signs 32 43 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a32173217120b3a882a7b2a4a964a16471647064ba4373a2a672a34287a1a27174219460712071647064b243914370525142743251325032a0414321402173203210 box17156_9_gram38_run0_eq (run_from_eq row17156Orientation.signs 32 11 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a321 box17156_9_gram38_run32_eq (box17156_9_gram38_run64_eq))

def box17156_9_gram38 : Tree 12 := .close 75 0xa96363a2a382a6726372a281a271a3217321a690a96082b5b2a4ba84a1647164a983b24384a243a2a382a6728432813282a19871a27185217421a021712082b5b2a47164ba32703287a182a1a9718571a2717421a32173217120b3a882a7b2a4a964a16471647064ba4373a2a672a34287a1a27174219460712071647064b243914370525142743251325032a0414321402173203210
private theorem box17156_9_gram38_checked : box17156_9_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram38_run (by decide +kernel)

def box17156_9_gram34 : Tree 12 := .split 2 0xa276a641 1 2 (63651737157530) box17156_9_gram35 box17156_9_gram38
private theorem box17156_9_gram34_checked : box17156_9_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram34_run box17156_9_gram34_left_eq box17156_9_gram34_right_eq box17156_9_gram35_checked box17156_9_gram38_checked

def box17156_9_gram30 : Tree 12 := .split 0 0x0 1 6 (-140016987361937) box17156_9_gram31 box17156_9_gram34
private theorem box17156_9_gram30_checked : box17156_9_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram30_run box17156_9_gram30_left_eq box17156_9_gram30_right_eq box17156_9_gram31_checked box17156_9_gram34_checked

def box17156_9_gram12 : Tree 12 := .split 0 0x0 1 2 (50206960392325) box17156_9_gram13 box17156_9_gram30
private theorem box17156_9_gram12_checked : box17156_9_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram12_run box17156_9_gram12_left_eq box17156_9_gram12_right_eq box17156_9_gram13_checked box17156_9_gram30_checked

def box17156_9_gram2 : Tree 12 := .split 0 0x0 1 6 (-162505405643905) box17156_9_gram3 box17156_9_gram12
private theorem box17156_9_gram2_checked : box17156_9_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram2_run box17156_9_gram2_left_eq box17156_9_gram2_right_eq box17156_9_gram3_checked box17156_9_gram12_checked

private def box17156_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram1_right.bind (run row17156Orientation.signs 13 0x7432736263214321213032102130321021303210213051203210))).map Grid.toRows)
private def box17156_9_gram39_run0 : Option (Grid 12) := box17156_9_gram39_run0Rows.map Grid.ofRows
private theorem box17156_9_gram39_run0_eq : (box17156_9_gram1_right.bind (run row17156Orientation.signs 13 0x7432736263214321213032102130321021303210213051203210)) = box17156_9_gram39_run0 := by decide +kernel

private theorem box17156_9_gram39_run : box17156_9_gram1_right.bind (run row17156Orientation.signs 13 0x7432736263214321213032102130321021303210213051203210) = box17156_9_gram39_run0 :=
  box17156_9_gram39_run0_eq

private def box17156_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram39_run0 0 0 1 6 (-149189986215802) false).map Grid.toRows)
private def box17156_9_gram39_left : Option (Grid 12) := box17156_9_gram39_leftRows.map Grid.ofRows
private theorem box17156_9_gram39_left_eq : splitChild? row17156Orientation.signs box17156_9_gram39_run0 0 0 1 6 (-149189986215802) false = box17156_9_gram39_left := by decide +kernel

private def box17156_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram39_run0 0 0 1 6 (-149189986215802) true).map Grid.toRows)
private def box17156_9_gram39_right : Option (Grid 12) := box17156_9_gram39_rightRows.map Grid.ofRows
private theorem box17156_9_gram39_right_eq : splitChild? row17156Orientation.signs box17156_9_gram39_run0 0 0 1 6 (-149189986215802) true = box17156_9_gram39_right := by decide +kernel

private def box17156_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram39_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_9_gram40_run0 : Option (Grid 12) := box17156_9_gram40_run0Rows.map Grid.ofRows
private theorem box17156_9_gram40_run0_eq : (box17156_9_gram39_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_9_gram40_run0 := by decide +kernel

private theorem box17156_9_gram40_run : box17156_9_gram39_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_9_gram40_run0 :=
  box17156_9_gram40_run0_eq

def box17156_9_gram40 : Tree 12 := .close 1 0x6021
private theorem box17156_9_gram40_checked : box17156_9_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram40_run (by decide +kernel)

private def box17156_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram39_right.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_9_gram41_run0 : Option (Grid 12) := box17156_9_gram41_run0Rows.map Grid.ofRows
private theorem box17156_9_gram41_run0_eq : (box17156_9_gram39_right.bind (run row17156Orientation.signs 1 0x7162)) = box17156_9_gram41_run0 := by decide +kernel

private theorem box17156_9_gram41_run : box17156_9_gram39_right.bind (run row17156Orientation.signs 1 0x7162) = box17156_9_gram41_run0 :=
  box17156_9_gram41_run0_eq

private def box17156_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram41_run0 0 0 1 6 (-133359277647886) false).map Grid.toRows)
private def box17156_9_gram41_left : Option (Grid 12) := box17156_9_gram41_leftRows.map Grid.ofRows
private theorem box17156_9_gram41_left_eq : splitChild? row17156Orientation.signs box17156_9_gram41_run0 0 0 1 6 (-133359277647886) false = box17156_9_gram41_left := by decide +kernel

private def box17156_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram41_run0 0 0 1 6 (-133359277647886) true).map Grid.toRows)
private def box17156_9_gram41_right : Option (Grid 12) := box17156_9_gram41_rightRows.map Grid.ofRows
private theorem box17156_9_gram41_right_eq : splitChild? row17156Orientation.signs box17156_9_gram41_run0 0 0 1 6 (-133359277647886) true = box17156_9_gram41_right := by decide +kernel

private def box17156_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram41_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_9_gram42_run0 : Option (Grid 12) := box17156_9_gram42_run0Rows.map Grid.ofRows
private theorem box17156_9_gram42_run0_eq : (box17156_9_gram41_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_9_gram42_run0 := by decide +kernel

private theorem box17156_9_gram42_run : box17156_9_gram41_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_9_gram42_run0 :=
  box17156_9_gram42_run0_eq

def box17156_9_gram42 : Tree 12 := .close 1 0x6021
private theorem box17156_9_gram42_checked : box17156_9_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram42_run (by decide +kernel)

private def box17156_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram41_right.bind (run row17156Orientation.signs 3 0xa2767164a641))).map Grid.toRows)
private def box17156_9_gram43_run0 : Option (Grid 12) := box17156_9_gram43_run0Rows.map Grid.ofRows
private theorem box17156_9_gram43_run0_eq : (box17156_9_gram41_right.bind (run row17156Orientation.signs 3 0xa2767164a641)) = box17156_9_gram43_run0 := by decide +kernel

private theorem box17156_9_gram43_run : box17156_9_gram41_right.bind (run row17156Orientation.signs 3 0xa2767164a641) = box17156_9_gram43_run0 :=
  box17156_9_gram43_run0_eq

private def box17156_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram43_run0 0 0 1 2 (91434722208944) false).map Grid.toRows)
private def box17156_9_gram43_left : Option (Grid 12) := box17156_9_gram43_leftRows.map Grid.ofRows
private theorem box17156_9_gram43_left_eq : splitChild? row17156Orientation.signs box17156_9_gram43_run0 0 0 1 2 (91434722208944) false = box17156_9_gram43_left := by decide +kernel

private def box17156_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_9_gram43_run0 0 0 1 2 (91434722208944) true).map Grid.toRows)
private def box17156_9_gram43_right : Option (Grid 12) := box17156_9_gram43_rightRows.map Grid.ofRows
private theorem box17156_9_gram43_right_eq : splitChild? row17156Orientation.signs box17156_9_gram43_run0 0 0 1 2 (91434722208944) true = box17156_9_gram43_right := by decide +kernel

private def box17156_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram43_left.bind (run row17156Orientation.signs 32 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164703287a182a18571a271ba617421732173207120b1a6a16471647064a672743287a1a2717321712071647064b243a57274325132a27182314321402173203210))).map Grid.toRows)
private def box17156_9_gram44_run0 : Option (Grid 12) := box17156_9_gram44_run0Rows.map Grid.ofRows
private theorem box17156_9_gram44_run0_eq : (box17156_9_gram43_left.bind (run row17156Orientation.signs 32 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164703287a182a18571a271ba617421732173207120b1a6a16471647064a672743287a1a2717321712071647064b243a57274325132a27182314321402173203210)) = box17156_9_gram44_run0 := by decide +kernel

private def box17156_9_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram44_run0.bind (run row17156Orientation.signs 15 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164))).map Grid.toRows)
private def box17156_9_gram44_run32 : Option (Grid 12) := box17156_9_gram44_run32Rows.map Grid.ofRows
private theorem box17156_9_gram44_run32_eq : (box17156_9_gram44_run0.bind (run row17156Orientation.signs 15 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164)) = box17156_9_gram44_run32 := by decide +kernel

private theorem box17156_9_gram44_run : box17156_9_gram43_left.bind (run row17156Orientation.signs 47 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164703287a182a18571a271ba617421732173207120b1a6a16471647064a672743287a1a2717321712071647064b243a57274325132a27182314321402173203210) = box17156_9_gram44_run32 :=
  run_from_eq row17156Orientation.signs 32 15 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164703287a182a18571a271ba617421732173207120b1a6a16471647064a672743287a1a2717321712071647064b243a57274325132a27182314321402173203210 box17156_9_gram44_run0_eq (box17156_9_gram44_run32_eq)

def box17156_9_gram44 : Tree 12 := .close 47 0xa152a27151a7519791875187813287a1a5217120a5b8518782b5b2a47164703287a182a18571a271ba617421732173207120b1a6a16471647064a672743287a1a2717321712071647064b243a57274325132a27182314321402173203210
private theorem box17156_9_gram44_checked : box17156_9_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram43_left = true :=
  Tree.checkToFrom_close_eq box17156_9_gram44_run (by decide +kernel)

private def box17156_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_9_gram43_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_9_gram45_run0 : Option (Grid 12) := box17156_9_gram45_run0Rows.map Grid.ofRows
private theorem box17156_9_gram45_run0_eq : (box17156_9_gram43_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_9_gram45_run0 := by decide +kernel

private theorem box17156_9_gram45_run : box17156_9_gram43_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_9_gram45_run0 :=
  box17156_9_gram45_run0_eq

def box17156_9_gram45 : Tree 12 := .close 1 0x6021
private theorem box17156_9_gram45_checked : box17156_9_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram43_right = true :=
  Tree.checkToFrom_close_eq box17156_9_gram45_run (by decide +kernel)

def box17156_9_gram43 : Tree 12 := .split 3 0xa2767164a641 1 2 (91434722208944) box17156_9_gram44 box17156_9_gram45
private theorem box17156_9_gram43_checked : box17156_9_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram43_run box17156_9_gram43_left_eq box17156_9_gram43_right_eq box17156_9_gram44_checked box17156_9_gram45_checked

def box17156_9_gram41 : Tree 12 := .split 1 0x7162 1 6 (-133359277647886) box17156_9_gram42 box17156_9_gram43
private theorem box17156_9_gram41_checked : box17156_9_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram41_run box17156_9_gram41_left_eq box17156_9_gram41_right_eq box17156_9_gram42_checked box17156_9_gram43_checked

def box17156_9_gram39 : Tree 12 := .split 13 0x7432736263214321213032102130321021303210213051203210 1 6 (-149189986215802) box17156_9_gram40 box17156_9_gram41
private theorem box17156_9_gram39_checked : box17156_9_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_9_gram39_run box17156_9_gram39_left_eq box17156_9_gram39_right_eq box17156_9_gram40_checked box17156_9_gram41_checked

def box17156_9_gram1 : Tree 12 := .split 4 0xa276a642a276a642 1 2 (77096513922736) box17156_9_gram2 box17156_9_gram39
theorem box17156_9_gram1_checked : box17156_9_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_9_gram1_run box17156_9_gram1_left_eq box17156_9_gram1_right_eq box17156_9_gram2_checked box17156_9_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
