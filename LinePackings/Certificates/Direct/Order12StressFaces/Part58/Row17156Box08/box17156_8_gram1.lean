module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box08.Bounds

/-! # Gram checks for row 17156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642))).map Grid.toRows)
private def box17156_8_gram1_run0 : Option (Grid 12) := box17156_8_gram1_run0Rows.map Grid.ofRows
private theorem box17156_8_gram1_run0_eq : (box17156_8_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642)) = box17156_8_gram1_run0 := by decide +kernel

private theorem box17156_8_gram1_run : box17156_8_gram0_left.bind (run row17156Orientation.signs 4 0xa276a642a276a642) = box17156_8_gram1_run0 :=
  box17156_8_gram1_run0_eq

private def box17156_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_run0 0 0 1 2 (77065344952305) false).map Grid.toRows)
private def box17156_8_gram1_left : Option (Grid 12) := box17156_8_gram1_leftRows.map Grid.ofRows
private theorem box17156_8_gram1_left_eq : splitChild? row17156Orientation.signs box17156_8_gram1_run0 0 0 1 2 (77065344952305) false = box17156_8_gram1_left := by decide +kernel

private def box17156_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_run0 0 0 1 2 (77065344952305) true).map Grid.toRows)
private def box17156_8_gram1_right : Option (Grid 12) := box17156_8_gram1_rightRows.map Grid.ofRows
private theorem box17156_8_gram1_right_eq : splitChild? row17156Orientation.signs box17156_8_gram1_run0 0 0 1 2 (77065344952305) true = box17156_8_gram1_right := by decide +kernel

private theorem box17156_8_gram2_run : box17156_8_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram1_left

private def box17156_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_left 0 0 1 6 (-161973164625162) false).map Grid.toRows)
private def box17156_8_gram2_left : Option (Grid 12) := box17156_8_gram2_leftRows.map Grid.ofRows
private theorem box17156_8_gram2_left_eq : splitChild? row17156Orientation.signs box17156_8_gram1_left 0 0 1 6 (-161973164625162) false = box17156_8_gram2_left := by decide +kernel

private def box17156_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_left 0 0 1 6 (-161973164625162) true).map Grid.toRows)
private def box17156_8_gram2_right : Option (Grid 12) := box17156_8_gram2_rightRows.map Grid.ofRows
private theorem box17156_8_gram2_right_eq : splitChild? row17156Orientation.signs box17156_8_gram1_left 0 0 1 6 (-161973164625162) true = box17156_8_gram2_right := by decide +kernel

private def box17156_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_8_gram3_run0 : Option (Grid 12) := box17156_8_gram3_run0Rows.map Grid.ofRows
private theorem box17156_8_gram3_run0_eq : (box17156_8_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_8_gram3_run0 := by decide +kernel

private theorem box17156_8_gram3_run : box17156_8_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_8_gram3_run0 :=
  box17156_8_gram3_run0_eq

private def box17156_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram3_run0 0 0 1 2 (47391890610294) false).map Grid.toRows)
private def box17156_8_gram3_left : Option (Grid 12) := box17156_8_gram3_leftRows.map Grid.ofRows
private theorem box17156_8_gram3_left_eq : splitChild? row17156Orientation.signs box17156_8_gram3_run0 0 0 1 2 (47391890610294) false = box17156_8_gram3_left := by decide +kernel

private def box17156_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram3_run0 0 0 1 2 (47391890610294) true).map Grid.toRows)
private def box17156_8_gram3_right : Option (Grid 12) := box17156_8_gram3_rightRows.map Grid.ofRows
private theorem box17156_8_gram3_right_eq : splitChild? row17156Orientation.signs box17156_8_gram3_run0 0 0 1 2 (47391890610294) true = box17156_8_gram3_right := by decide +kernel

private theorem box17156_8_gram4_run : box17156_8_gram3_left.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram3_left :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram3_left

private def box17156_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram3_left 0 0 1 6 (-184542985463035) false).map Grid.toRows)
private def box17156_8_gram4_left : Option (Grid 12) := box17156_8_gram4_leftRows.map Grid.ofRows
private theorem box17156_8_gram4_left_eq : splitChild? row17156Orientation.signs box17156_8_gram3_left 0 0 1 6 (-184542985463035) false = box17156_8_gram4_left := by decide +kernel

private def box17156_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram3_left 0 0 1 6 (-184542985463035) true).map Grid.toRows)
private def box17156_8_gram4_right : Option (Grid 12) := box17156_8_gram4_rightRows.map Grid.ofRows
private theorem box17156_8_gram4_right_eq : splitChild? row17156Orientation.signs box17156_8_gram3_left 0 0 1 6 (-184542985463035) true = box17156_8_gram4_right := by decide +kernel

private def box17156_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram4_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_8_gram5_run0 : Option (Grid 12) := box17156_8_gram5_run0Rows.map Grid.ofRows
private theorem box17156_8_gram5_run0_eq : (box17156_8_gram4_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_8_gram5_run0 := by decide +kernel

private theorem box17156_8_gram5_run : box17156_8_gram4_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_8_gram5_run0 :=
  box17156_8_gram5_run0_eq

def box17156_8_gram5 : Tree 12 := .close 1 0x6210
private theorem box17156_8_gram5_checked : box17156_8_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram5_run (by decide +kernel)

private def box17156_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram4_right.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_8_gram6_run0 : Option (Grid 12) := box17156_8_gram6_run0Rows.map Grid.ofRows
private theorem box17156_8_gram6_run0_eq : (box17156_8_gram4_right.bind (run row17156Orientation.signs 1 0x7162)) = box17156_8_gram6_run0 := by decide +kernel

private theorem box17156_8_gram6_run : box17156_8_gram4_right.bind (run row17156Orientation.signs 1 0x7162) = box17156_8_gram6_run0 :=
  box17156_8_gram6_run0_eq

private def box17156_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram6_run0 0 0 1 2 (34811462504193) false).map Grid.toRows)
private def box17156_8_gram6_left : Option (Grid 12) := box17156_8_gram6_leftRows.map Grid.ofRows
private theorem box17156_8_gram6_left_eq : splitChild? row17156Orientation.signs box17156_8_gram6_run0 0 0 1 2 (34811462504193) false = box17156_8_gram6_left := by decide +kernel

private def box17156_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram6_run0 0 0 1 2 (34811462504193) true).map Grid.toRows)
private def box17156_8_gram6_right : Option (Grid 12) := box17156_8_gram6_rightRows.map Grid.ofRows
private theorem box17156_8_gram6_right_eq : splitChild? row17156Orientation.signs box17156_8_gram6_run0 0 0 1 2 (34811462504193) true = box17156_8_gram6_right := by decide +kernel

private def box17156_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210))).map Grid.toRows)
private def box17156_8_gram7_run0 : Option (Grid 12) := box17156_8_gram7_run0Rows.map Grid.ofRows
private theorem box17156_8_gram7_run0_eq : (box17156_8_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210)) = box17156_8_gram7_run0 := by decide +kernel

private theorem box17156_8_gram7_run : box17156_8_gram6_left.bind (run row17156Orientation.signs 8 0x74969460716240314321602182103210) = box17156_8_gram7_run0 :=
  box17156_8_gram7_run0_eq

private def box17156_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram7_run0 0 0 1 6 (-173258075044099) false).map Grid.toRows)
private def box17156_8_gram7_left : Option (Grid 12) := box17156_8_gram7_leftRows.map Grid.ofRows
private theorem box17156_8_gram7_left_eq : splitChild? row17156Orientation.signs box17156_8_gram7_run0 0 0 1 6 (-173258075044099) false = box17156_8_gram7_left := by decide +kernel

private def box17156_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram7_run0 0 0 1 6 (-173258075044099) true).map Grid.toRows)
private def box17156_8_gram7_right : Option (Grid 12) := box17156_8_gram7_rightRows.map Grid.ofRows
private theorem box17156_8_gram7_right_eq : splitChild? row17156Orientation.signs box17156_8_gram7_run0 0 0 1 6 (-173258075044099) true = box17156_8_gram7_right := by decide +kernel

private def box17156_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram7_left.bind (run row17156Orientation.signs 17 0x815282a1a271519782b4b2a47164ba437462a342a142a27174927162426192319160))).map Grid.toRows)
private def box17156_8_gram8_run0 : Option (Grid 12) := box17156_8_gram8_run0Rows.map Grid.ofRows
private theorem box17156_8_gram8_run0_eq : (box17156_8_gram7_left.bind (run row17156Orientation.signs 17 0x815282a1a271519782b4b2a47164ba437462a342a142a27174927162426192319160)) = box17156_8_gram8_run0 := by decide +kernel

private theorem box17156_8_gram8_run : box17156_8_gram7_left.bind (run row17156Orientation.signs 17 0x815282a1a271519782b4b2a47164ba437462a342a142a27174927162426192319160) = box17156_8_gram8_run0 :=
  box17156_8_gram8_run0_eq

def box17156_8_gram8 : Tree 12 := .close 17 0x815282a1a271519782b4b2a47164ba437462a342a142a27174927162426192319160
private theorem box17156_8_gram8_checked : box17156_8_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram8_run (by decide +kernel)

private def box17156_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram7_right.bind (run row17156Orientation.signs 32 0x215454b3519391835182813282a19871a27154215321b3a882a7519791875187ba43a342a14287a1a271a3217164a142a271742174a67164a672a142a271749671649461))).map Grid.toRows)
private def box17156_8_gram9_run0 : Option (Grid 12) := box17156_8_gram9_run0Rows.map Grid.ofRows
private theorem box17156_8_gram9_run0_eq : (box17156_8_gram7_right.bind (run row17156Orientation.signs 32 0x215454b3519391835182813282a19871a27154215321b3a882a7519791875187ba43a342a14287a1a271a3217164a142a271742174a67164a672a142a271749671649461)) = box17156_8_gram9_run0 := by decide +kernel

private def box17156_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram9_run0.bind (run row17156Orientation.signs 2 0x215454b3))).map Grid.toRows)
private def box17156_8_gram9_run32 : Option (Grid 12) := box17156_8_gram9_run32Rows.map Grid.ofRows
private theorem box17156_8_gram9_run32_eq : (box17156_8_gram9_run0.bind (run row17156Orientation.signs 2 0x215454b3)) = box17156_8_gram9_run32 := by decide +kernel

private theorem box17156_8_gram9_run : box17156_8_gram7_right.bind (run row17156Orientation.signs 34 0x215454b3519391835182813282a19871a27154215321b3a882a7519791875187ba43a342a14287a1a271a3217164a142a271742174a67164a672a142a271749671649461) = box17156_8_gram9_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0x215454b3519391835182813282a19871a27154215321b3a882a7519791875187ba43a342a14287a1a271a3217164a142a271742174a67164a672a142a271749671649461 box17156_8_gram9_run0_eq (box17156_8_gram9_run32_eq)

def box17156_8_gram9 : Tree 12 := .close 34 0x215454b3519391835182813282a19871a27154215321b3a882a7519791875187ba43a342a14287a1a271a3217164a142a271742174a67164a672a142a271749671649461
private theorem box17156_8_gram9_checked : box17156_8_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram9_run (by decide +kernel)

def box17156_8_gram7 : Tree 12 := .split 8 0x74969460716240314321602182103210 1 6 (-173258075044099) box17156_8_gram8 box17156_8_gram9
private theorem box17156_8_gram7_checked : box17156_8_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram7_run box17156_8_gram7_left_eq box17156_8_gram7_right_eq box17156_8_gram8_checked box17156_8_gram9_checked

private def box17156_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram6_right.bind (run row17156Orientation.signs 32 0x8762863282a182518521869098b751b75197b18791875187b9758693b78382738073b732b132703287a19871a2717321b960b3a8b7a4b2a47164ba43a342a142a271742173647164b2437162b062706274324261732163214321602182103210))).map Grid.toRows)
private def box17156_8_gram10_run0 : Option (Grid 12) := box17156_8_gram10_run0Rows.map Grid.ofRows
private theorem box17156_8_gram10_run0_eq : (box17156_8_gram6_right.bind (run row17156Orientation.signs 32 0x8762863282a182518521869098b751b75197b18791875187b9758693b78382738073b732b132703287a19871a2717321b960b3a8b7a4b2a47164ba43a342a142a271742173647164b2437162b062706274324261732163214321602182103210)) = box17156_8_gram10_run0 := by decide +kernel

private def box17156_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram10_run0.bind (run row17156Orientation.signs 16 0x8762863282a182518521869098b751b75197b18791875187b9758693b7838273))).map Grid.toRows)
private def box17156_8_gram10_run32 : Option (Grid 12) := box17156_8_gram10_run32Rows.map Grid.ofRows
private theorem box17156_8_gram10_run32_eq : (box17156_8_gram10_run0.bind (run row17156Orientation.signs 16 0x8762863282a182518521869098b751b75197b18791875187b9758693b7838273)) = box17156_8_gram10_run32 := by decide +kernel

private theorem box17156_8_gram10_run : box17156_8_gram6_right.bind (run row17156Orientation.signs 48 0x8762863282a182518521869098b751b75197b18791875187b9758693b78382738073b732b132703287a19871a2717321b960b3a8b7a4b2a47164ba43a342a142a271742173647164b2437162b062706274324261732163214321602182103210) = box17156_8_gram10_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0x8762863282a182518521869098b751b75197b18791875187b9758693b78382738073b732b132703287a19871a2717321b960b3a8b7a4b2a47164ba43a342a142a271742173647164b2437162b062706274324261732163214321602182103210 box17156_8_gram10_run0_eq (box17156_8_gram10_run32_eq)

def box17156_8_gram10 : Tree 12 := .close 48 0x8762863282a182518521869098b751b75197b18791875187b9758693b78382738073b732b132703287a19871a2717321b960b3a8b7a4b2a47164ba43a342a142a271742173647164b2437162b062706274324261732163214321602182103210
private theorem box17156_8_gram10_checked : box17156_8_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram10_run (by decide +kernel)

def box17156_8_gram6 : Tree 12 := .split 1 0x7162 1 2 (34811462504193) box17156_8_gram7 box17156_8_gram10
private theorem box17156_8_gram6_checked : box17156_8_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram6_run box17156_8_gram6_left_eq box17156_8_gram6_right_eq box17156_8_gram7_checked box17156_8_gram10_checked

def box17156_8_gram4 : Tree 12 := .split 0 0x0 1 6 (-184542985463035) box17156_8_gram5 box17156_8_gram6
private theorem box17156_8_gram4_checked : box17156_8_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram4_run box17156_8_gram4_left_eq box17156_8_gram4_right_eq box17156_8_gram5_checked box17156_8_gram6_checked

private def box17156_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram3_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_8_gram11_run0 : Option (Grid 12) := box17156_8_gram11_run0Rows.map Grid.ofRows
private theorem box17156_8_gram11_run0_eq : (box17156_8_gram3_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_8_gram11_run0 := by decide +kernel

private theorem box17156_8_gram11_run : box17156_8_gram3_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_8_gram11_run0 :=
  box17156_8_gram11_run0_eq

def box17156_8_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_8_gram11_checked : box17156_8_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram11_run (by decide +kernel)

def box17156_8_gram3 : Tree 12 := .split 1 0x9160 1 2 (47391890610294) box17156_8_gram4 box17156_8_gram11
private theorem box17156_8_gram3_checked : box17156_8_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram3_run box17156_8_gram3_left_eq box17156_8_gram3_right_eq box17156_8_gram4_checked box17156_8_gram11_checked

private theorem box17156_8_gram12_run : box17156_8_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram2_right

private def box17156_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram2_right 0 0 1 2 (49648189675198) false).map Grid.toRows)
private def box17156_8_gram12_left : Option (Grid 12) := box17156_8_gram12_leftRows.map Grid.ofRows
private theorem box17156_8_gram12_left_eq : splitChild? row17156Orientation.signs box17156_8_gram2_right 0 0 1 2 (49648189675198) false = box17156_8_gram12_left := by decide +kernel

private def box17156_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram2_right 0 0 1 2 (49648189675198) true).map Grid.toRows)
private def box17156_8_gram12_right : Option (Grid 12) := box17156_8_gram12_rightRows.map Grid.ofRows
private theorem box17156_8_gram12_right_eq : splitChild? row17156Orientation.signs box17156_8_gram2_right 0 0 1 2 (49648189675198) true = box17156_8_gram12_right := by decide +kernel

private theorem box17156_8_gram13_run : box17156_8_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram12_left

private def box17156_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram12_left 0 0 1 6 (-139403343787289) false).map Grid.toRows)
private def box17156_8_gram13_left : Option (Grid 12) := box17156_8_gram13_leftRows.map Grid.ofRows
private theorem box17156_8_gram13_left_eq : splitChild? row17156Orientation.signs box17156_8_gram12_left 0 0 1 6 (-139403343787289) false = box17156_8_gram13_left := by decide +kernel

private def box17156_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram12_left 0 0 1 6 (-139403343787289) true).map Grid.toRows)
private def box17156_8_gram13_right : Option (Grid 12) := box17156_8_gram13_rightRows.map Grid.ofRows
private theorem box17156_8_gram13_right_eq : splitChild? row17156Orientation.signs box17156_8_gram12_left 0 0 1 6 (-139403343787289) true = box17156_8_gram13_right := by decide +kernel

private theorem box17156_8_gram14_run : box17156_8_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram13_left

private def box17156_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram13_left 0 0 1 2 (35939612036645) false).map Grid.toRows)
private def box17156_8_gram14_left : Option (Grid 12) := box17156_8_gram14_leftRows.map Grid.ofRows
private theorem box17156_8_gram14_left_eq : splitChild? row17156Orientation.signs box17156_8_gram13_left 0 0 1 2 (35939612036645) false = box17156_8_gram14_left := by decide +kernel

private def box17156_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram13_left 0 0 1 2 (35939612036645) true).map Grid.toRows)
private def box17156_8_gram14_right : Option (Grid 12) := box17156_8_gram14_rightRows.map Grid.ofRows
private theorem box17156_8_gram14_right_eq : splitChild? row17156Orientation.signs box17156_8_gram13_left 0 0 1 2 (35939612036645) true = box17156_8_gram14_right := by decide +kernel

private def box17156_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram14_left.bind (run row17156Orientation.signs 5 0x91439460432182103210))).map Grid.toRows)
private def box17156_8_gram15_run0 : Option (Grid 12) := box17156_8_gram15_run0Rows.map Grid.ofRows
private theorem box17156_8_gram15_run0_eq : (box17156_8_gram14_left.bind (run row17156Orientation.signs 5 0x91439460432182103210)) = box17156_8_gram15_run0 := by decide +kernel

private theorem box17156_8_gram15_run : box17156_8_gram14_left.bind (run row17156Orientation.signs 5 0x91439460432182103210) = box17156_8_gram15_run0 :=
  box17156_8_gram15_run0_eq

private def box17156_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram15_run0 0 0 1 6 (-150688254206226) false).map Grid.toRows)
private def box17156_8_gram15_left : Option (Grid 12) := box17156_8_gram15_leftRows.map Grid.ofRows
private theorem box17156_8_gram15_left_eq : splitChild? row17156Orientation.signs box17156_8_gram15_run0 0 0 1 6 (-150688254206226) false = box17156_8_gram15_left := by decide +kernel

private def box17156_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram15_run0 0 0 1 6 (-150688254206226) true).map Grid.toRows)
private def box17156_8_gram15_right : Option (Grid 12) := box17156_8_gram15_rightRows.map Grid.ofRows
private theorem box17156_8_gram15_right_eq : splitChild? row17156Orientation.signs box17156_8_gram15_run0 0 0 1 6 (-150688254206226) true = box17156_8_gram15_right := by decide +kernel

private def box17156_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram15_left.bind (run row17156Orientation.signs 32 0x21b5b2a4ba84b14384a25182b152843282a1a271b3a882a75187b2a47164ba43a342a14287a1a271742151977164742174a6a672a142a2717164749671629461))).map Grid.toRows)
private def box17156_8_gram16_run0 : Option (Grid 12) := box17156_8_gram16_run0Rows.map Grid.ofRows
private theorem box17156_8_gram16_run0_eq : (box17156_8_gram15_left.bind (run row17156Orientation.signs 32 0x21b5b2a4ba84b14384a25182b152843282a1a271b3a882a75187b2a47164ba43a342a14287a1a271742151977164742174a6a672a142a2717164749671629461)) = box17156_8_gram16_run0 := by decide +kernel

private theorem box17156_8_gram16_run : box17156_8_gram15_left.bind (run row17156Orientation.signs 32 0x21b5b2a4ba84b14384a25182b152843282a1a271b3a882a75187b2a47164ba43a342a14287a1a271742151977164742174a6a672a142a2717164749671629461) = box17156_8_gram16_run0 :=
  box17156_8_gram16_run0_eq

def box17156_8_gram16 : Tree 12 := .close 32 0x21b5b2a4ba84b14384a25182b152843282a1a271b3a882a75187b2a47164ba43a342a14287a1a271742151977164742174a6a672a142a2717164749671629461
private theorem box17156_8_gram16_checked : box17156_8_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram16_run (by decide +kernel)

private def box17156_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram15_right.bind (run row17156Orientation.signs 22 0xa672a281a271a62182a782b5b2a4ba43a342a14287a18571a27151979172716292317164b243749694614261))).map Grid.toRows)
private def box17156_8_gram17_run0 : Option (Grid 12) := box17156_8_gram17_run0Rows.map Grid.ofRows
private theorem box17156_8_gram17_run0_eq : (box17156_8_gram15_right.bind (run row17156Orientation.signs 22 0xa672a281a271a62182a782b5b2a4ba43a342a14287a18571a27151979172716292317164b243749694614261)) = box17156_8_gram17_run0 := by decide +kernel

private theorem box17156_8_gram17_run : box17156_8_gram15_right.bind (run row17156Orientation.signs 22 0xa672a281a271a62182a782b5b2a4ba43a342a14287a18571a27151979172716292317164b243749694614261) = box17156_8_gram17_run0 :=
  box17156_8_gram17_run0_eq

def box17156_8_gram17 : Tree 12 := .close 22 0xa672a281a271a62182a782b5b2a4ba43a342a14287a18571a27151979172716292317164b243749694614261
private theorem box17156_8_gram17_checked : box17156_8_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram17_run (by decide +kernel)

def box17156_8_gram15 : Tree 12 := .split 5 0x91439460432182103210 1 6 (-150688254206226) box17156_8_gram16 box17156_8_gram17
private theorem box17156_8_gram15_checked : box17156_8_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram15_run box17156_8_gram15_left_eq box17156_8_gram15_right_eq box17156_8_gram16_checked box17156_8_gram17_checked

private def box17156_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram14_right.bind (run row17156Orientation.signs 9 0x749694607162543251326341432140213210))).map Grid.toRows)
private def box17156_8_gram18_run0 : Option (Grid 12) := box17156_8_gram18_run0Rows.map Grid.ofRows
private theorem box17156_8_gram18_run0_eq : (box17156_8_gram14_right.bind (run row17156Orientation.signs 9 0x749694607162543251326341432140213210)) = box17156_8_gram18_run0 := by decide +kernel

private theorem box17156_8_gram18_run : box17156_8_gram14_right.bind (run row17156Orientation.signs 9 0x749694607162543251326341432140213210) = box17156_8_gram18_run0 :=
  box17156_8_gram18_run0_eq

private def box17156_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram18_run0 0 0 1 6 (-150688254206226) false).map Grid.toRows)
private def box17156_8_gram18_left : Option (Grid 12) := box17156_8_gram18_leftRows.map Grid.ofRows
private theorem box17156_8_gram18_left_eq : splitChild? row17156Orientation.signs box17156_8_gram18_run0 0 0 1 6 (-150688254206226) false = box17156_8_gram18_left := by decide +kernel

private def box17156_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram18_run0 0 0 1 6 (-150688254206226) true).map Grid.toRows)
private def box17156_8_gram18_right : Option (Grid 12) := box17156_8_gram18_rightRows.map Grid.ofRows
private theorem box17156_8_gram18_right_eq : splitChild? row17156Orientation.signs box17156_8_gram18_run0 0 0 1 6 (-150688254206226) true = box17156_8_gram18_right := by decide +kernel

private def box17156_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram18_left.bind (run row17156Orientation.signs 24 0x82b5b2a4b25454b382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421732173647164743273217162))).map Grid.toRows)
private def box17156_8_gram19_run0 : Option (Grid 12) := box17156_8_gram19_run0Rows.map Grid.ofRows
private theorem box17156_8_gram19_run0_eq : (box17156_8_gram18_left.bind (run row17156Orientation.signs 24 0x82b5b2a4b25454b382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421732173647164743273217162)) = box17156_8_gram19_run0 := by decide +kernel

private theorem box17156_8_gram19_run : box17156_8_gram18_left.bind (run row17156Orientation.signs 24 0x82b5b2a4b25454b382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421732173647164743273217162) = box17156_8_gram19_run0 :=
  box17156_8_gram19_run0_eq

def box17156_8_gram19 : Tree 12 := .close 24 0x82b5b2a4b25454b382a18571a2715321b3a8518771648273ba43a342a14287a1a2717421732173647164743273217162
private theorem box17156_8_gram19_checked : box17156_8_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram19_run (by decide +kernel)

private def box17156_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram18_right.bind (run row17156Orientation.signs 1 0x7164))).map Grid.toRows)
private def box17156_8_gram20_run0 : Option (Grid 12) := box17156_8_gram20_run0Rows.map Grid.ofRows
private theorem box17156_8_gram20_run0_eq : (box17156_8_gram18_right.bind (run row17156Orientation.signs 1 0x7164)) = box17156_8_gram20_run0 := by decide +kernel

private theorem box17156_8_gram20_run : box17156_8_gram18_right.bind (run row17156Orientation.signs 1 0x7164) = box17156_8_gram20_run0 :=
  box17156_8_gram20_run0_eq

private def box17156_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram20_run0 0 0 1 2 (42793900855921) false).map Grid.toRows)
private def box17156_8_gram20_left : Option (Grid 12) := box17156_8_gram20_leftRows.map Grid.ofRows
private theorem box17156_8_gram20_left_eq : splitChild? row17156Orientation.signs box17156_8_gram20_run0 0 0 1 2 (42793900855921) false = box17156_8_gram20_left := by decide +kernel

private def box17156_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram20_run0 0 0 1 2 (42793900855921) true).map Grid.toRows)
private def box17156_8_gram20_right : Option (Grid 12) := box17156_8_gram20_rightRows.map Grid.ofRows
private theorem box17156_8_gram20_right_eq : splitChild? row17156Orientation.signs box17156_8_gram20_run0 0 0 1 2 (42793900855921) true = box17156_8_gram20_right := by decide +kernel

private def box17156_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram20_left.bind (run row17156Orientation.signs 28 0xb283b253b24382a1a2715321b3a85187827373627162a14287a1a2717164ba4371627352a342a14251427432a27142616341732143213210))).map Grid.toRows)
private def box17156_8_gram21_run0 : Option (Grid 12) := box17156_8_gram21_run0Rows.map Grid.ofRows
private theorem box17156_8_gram21_run0_eq : (box17156_8_gram20_left.bind (run row17156Orientation.signs 28 0xb283b253b24382a1a2715321b3a85187827373627162a14287a1a2717164ba4371627352a342a14251427432a27142616341732143213210)) = box17156_8_gram21_run0 := by decide +kernel

private theorem box17156_8_gram21_run : box17156_8_gram20_left.bind (run row17156Orientation.signs 28 0xb283b253b24382a1a2715321b3a85187827373627162a14287a1a2717164ba4371627352a342a14251427432a27142616341732143213210) = box17156_8_gram21_run0 :=
  box17156_8_gram21_run0_eq

def box17156_8_gram21 : Tree 12 := .close 28 0xb283b253b24382a1a2715321b3a85187827373627162a14287a1a2717164ba4371627352a342a14251427432a27142616341732143213210
private theorem box17156_8_gram21_checked : box17156_8_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram21_run (by decide +kernel)

private def box17156_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram20_right.bind (run row17156Orientation.signs 25 0x82b5b283b24382a18571a271b3a871648273ba43a342a14287a1a27174217164736271627352743263417321632143213210))).map Grid.toRows)
private def box17156_8_gram22_run0 : Option (Grid 12) := box17156_8_gram22_run0Rows.map Grid.ofRows
private theorem box17156_8_gram22_run0_eq : (box17156_8_gram20_right.bind (run row17156Orientation.signs 25 0x82b5b283b24382a18571a271b3a871648273ba43a342a14287a1a27174217164736271627352743263417321632143213210)) = box17156_8_gram22_run0 := by decide +kernel

private theorem box17156_8_gram22_run : box17156_8_gram20_right.bind (run row17156Orientation.signs 25 0x82b5b283b24382a18571a271b3a871648273ba43a342a14287a1a27174217164736271627352743263417321632143213210) = box17156_8_gram22_run0 :=
  box17156_8_gram22_run0_eq

def box17156_8_gram22 : Tree 12 := .close 25 0x82b5b283b24382a18571a271b3a871648273ba43a342a14287a1a27174217164736271627352743263417321632143213210
private theorem box17156_8_gram22_checked : box17156_8_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram22_run (by decide +kernel)

def box17156_8_gram20 : Tree 12 := .split 1 0x7164 1 2 (42793900855921) box17156_8_gram21 box17156_8_gram22
private theorem box17156_8_gram20_checked : box17156_8_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram20_run box17156_8_gram20_left_eq box17156_8_gram20_right_eq box17156_8_gram21_checked box17156_8_gram22_checked

def box17156_8_gram18 : Tree 12 := .split 9 0x749694607162543251326341432140213210 1 6 (-150688254206226) box17156_8_gram19 box17156_8_gram20
private theorem box17156_8_gram18_checked : box17156_8_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram18_run box17156_8_gram18_left_eq box17156_8_gram18_right_eq box17156_8_gram19_checked box17156_8_gram20_checked

def box17156_8_gram14 : Tree 12 := .split 0 0x0 1 2 (35939612036645) box17156_8_gram15 box17156_8_gram18
private theorem box17156_8_gram14_checked : box17156_8_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram14_run box17156_8_gram14_left_eq box17156_8_gram14_right_eq box17156_8_gram15_checked box17156_8_gram18_checked

private theorem box17156_8_gram23_run : box17156_8_gram13_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram13_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram13_right

private def box17156_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram13_right 0 0 1 2 (35939612036645) false).map Grid.toRows)
private def box17156_8_gram23_left : Option (Grid 12) := box17156_8_gram23_leftRows.map Grid.ofRows
private theorem box17156_8_gram23_left_eq : splitChild? row17156Orientation.signs box17156_8_gram13_right 0 0 1 2 (35939612036645) false = box17156_8_gram23_left := by decide +kernel

private def box17156_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram13_right 0 0 1 2 (35939612036645) true).map Grid.toRows)
private def box17156_8_gram23_right : Option (Grid 12) := box17156_8_gram23_rightRows.map Grid.ofRows
private theorem box17156_8_gram23_right_eq : splitChild? row17156Orientation.signs box17156_8_gram13_right 0 0 1 2 (35939612036645) true = box17156_8_gram23_right := by decide +kernel

private def box17156_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram23_left.bind (run row17156Orientation.signs 4 0x6341432142613210))).map Grid.toRows)
private def box17156_8_gram24_run0 : Option (Grid 12) := box17156_8_gram24_run0Rows.map Grid.ofRows
private theorem box17156_8_gram24_run0_eq : (box17156_8_gram23_left.bind (run row17156Orientation.signs 4 0x6341432142613210)) = box17156_8_gram24_run0 := by decide +kernel

private theorem box17156_8_gram24_run : box17156_8_gram23_left.bind (run row17156Orientation.signs 4 0x6341432142613210) = box17156_8_gram24_run0 :=
  box17156_8_gram24_run0_eq

private def box17156_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram24_run0 0 0 1 6 (-128118433368352) false).map Grid.toRows)
private def box17156_8_gram24_left : Option (Grid 12) := box17156_8_gram24_leftRows.map Grid.ofRows
private theorem box17156_8_gram24_left_eq : splitChild? row17156Orientation.signs box17156_8_gram24_run0 0 0 1 6 (-128118433368352) false = box17156_8_gram24_left := by decide +kernel

private def box17156_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram24_run0 0 0 1 6 (-128118433368352) true).map Grid.toRows)
private def box17156_8_gram24_right : Option (Grid 12) := box17156_8_gram24_rightRows.map Grid.ofRows
private theorem box17156_8_gram24_right_eq : splitChild? row17156Orientation.signs box17156_8_gram24_run0 0 0 1 6 (-128118433368352) true = box17156_8_gram24_right := by decide +kernel

private def box17156_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram24_left.bind (run row17156Orientation.signs 8 0x62a7a621a276a672a642a276a6424261))).map Grid.toRows)
private def box17156_8_gram25_run0 : Option (Grid 12) := box17156_8_gram25_run0Rows.map Grid.ofRows
private theorem box17156_8_gram25_run0_eq : (box17156_8_gram24_left.bind (run row17156Orientation.signs 8 0x62a7a621a276a672a642a276a6424261)) = box17156_8_gram25_run0 := by decide +kernel

private theorem box17156_8_gram25_run : box17156_8_gram24_left.bind (run row17156Orientation.signs 8 0x62a7a621a276a672a642a276a6424261) = box17156_8_gram25_run0 :=
  box17156_8_gram25_run0_eq

def box17156_8_gram25 : Tree 12 := .close 8 0x62a7a621a276a672a642a276a6424261
private theorem box17156_8_gram25_checked : box17156_8_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram25_run (by decide +kernel)

private def box17156_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321))).map Grid.toRows)
private def box17156_8_gram26_run0 : Option (Grid 12) := box17156_8_gram26_run0Rows.map Grid.ofRows
private theorem box17156_8_gram26_run0_eq : (box17156_8_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321)) = box17156_8_gram26_run0 := by decide +kernel

private theorem box17156_8_gram26_run : box17156_8_gram24_right.bind (run row17156Orientation.signs 5 0x60323261634160316321) = box17156_8_gram26_run0 :=
  box17156_8_gram26_run0_eq

def box17156_8_gram26 : Tree 12 := .close 5 0x60323261634160316321
private theorem box17156_8_gram26_checked : box17156_8_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram26_run (by decide +kernel)

def box17156_8_gram24 : Tree 12 := .split 4 0x6341432142613210 1 6 (-128118433368352) box17156_8_gram25 box17156_8_gram26
private theorem box17156_8_gram24_checked : box17156_8_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram24_run box17156_8_gram24_left_eq box17156_8_gram24_right_eq box17156_8_gram25_checked box17156_8_gram26_checked

private def box17156_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram23_right.bind (run row17156Orientation.signs 28 0x21a8a27682b5b2a48571ba61a621a672a14287a1a671a271712071627032716473627496736474329460b243736251326341432140213210))).map Grid.toRows)
private def box17156_8_gram27_run0 : Option (Grid 12) := box17156_8_gram27_run0Rows.map Grid.ofRows
private theorem box17156_8_gram27_run0_eq : (box17156_8_gram23_right.bind (run row17156Orientation.signs 28 0x21a8a27682b5b2a48571ba61a621a672a14287a1a671a271712071627032716473627496736474329460b243736251326341432140213210)) = box17156_8_gram27_run0 := by decide +kernel

private theorem box17156_8_gram27_run : box17156_8_gram23_right.bind (run row17156Orientation.signs 28 0x21a8a27682b5b2a48571ba61a621a672a14287a1a671a271712071627032716473627496736474329460b243736251326341432140213210) = box17156_8_gram27_run0 :=
  box17156_8_gram27_run0_eq

def box17156_8_gram27 : Tree 12 := .close 28 0x21a8a27682b5b2a48571ba61a621a672a14287a1a671a271712071627032716473627496736474329460b243736251326341432140213210
private theorem box17156_8_gram27_checked : box17156_8_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram27_run (by decide +kernel)

def box17156_8_gram23 : Tree 12 := .split 0 0x0 1 2 (35939612036645) box17156_8_gram24 box17156_8_gram27
private theorem box17156_8_gram23_checked : box17156_8_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram23_run box17156_8_gram23_left_eq box17156_8_gram23_right_eq box17156_8_gram24_checked box17156_8_gram27_checked

def box17156_8_gram13 : Tree 12 := .split 0 0x0 1 6 (-139403343787289) box17156_8_gram14 box17156_8_gram23
private theorem box17156_8_gram13_checked : box17156_8_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram13_run box17156_8_gram13_left_eq box17156_8_gram13_right_eq box17156_8_gram14_checked box17156_8_gram23_checked

private theorem box17156_8_gram28_run : box17156_8_gram12_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram12_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram12_right

private def box17156_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram12_right 0 0 1 6 (-139403343787289) false).map Grid.toRows)
private def box17156_8_gram28_left : Option (Grid 12) := box17156_8_gram28_leftRows.map Grid.ofRows
private theorem box17156_8_gram28_left_eq : splitChild? row17156Orientation.signs box17156_8_gram12_right 0 0 1 6 (-139403343787289) false = box17156_8_gram28_left := by decide +kernel

private def box17156_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram12_right 0 0 1 6 (-139403343787289) true).map Grid.toRows)
private def box17156_8_gram28_right : Option (Grid 12) := box17156_8_gram28_rightRows.map Grid.ofRows
private theorem box17156_8_gram28_right_eq : splitChild? row17156Orientation.signs box17156_8_gram12_right 0 0 1 6 (-139403343787289) true = box17156_8_gram28_right := by decide +kernel

private def box17156_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram28_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_8_gram29_run0 : Option (Grid 12) := box17156_8_gram29_run0Rows.map Grid.ofRows
private theorem box17156_8_gram29_run0_eq : (box17156_8_gram28_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_8_gram29_run0 := by decide +kernel

private theorem box17156_8_gram29_run : box17156_8_gram28_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_8_gram29_run0 :=
  box17156_8_gram29_run0_eq

private def box17156_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram29_run0 0 0 1 2 (63356767313751) false).map Grid.toRows)
private def box17156_8_gram29_left : Option (Grid 12) := box17156_8_gram29_leftRows.map Grid.ofRows
private theorem box17156_8_gram29_left_eq : splitChild? row17156Orientation.signs box17156_8_gram29_run0 0 0 1 2 (63356767313751) false = box17156_8_gram29_left := by decide +kernel

private def box17156_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram29_run0 0 0 1 2 (63356767313751) true).map Grid.toRows)
private def box17156_8_gram29_right : Option (Grid 12) := box17156_8_gram29_rightRows.map Grid.ofRows
private theorem box17156_8_gram29_right_eq : splitChild? row17156Orientation.signs box17156_8_gram29_run0 0 0 1 2 (63356767313751) true = box17156_8_gram29_right := by decide +kernel

private def box17156_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram29_left.bind (run row17156Orientation.signs 25 0xa243a38282a1a28182b5b2a4ba328571a271a321b3a87164ba43a34287a1a27174217164b243716274325132732143213210))).map Grid.toRows)
private def box17156_8_gram30_run0 : Option (Grid 12) := box17156_8_gram30_run0Rows.map Grid.ofRows
private theorem box17156_8_gram30_run0_eq : (box17156_8_gram29_left.bind (run row17156Orientation.signs 25 0xa243a38282a1a28182b5b2a4ba328571a271a321b3a87164ba43a34287a1a27174217164b243716274325132732143213210)) = box17156_8_gram30_run0 := by decide +kernel

private theorem box17156_8_gram30_run : box17156_8_gram29_left.bind (run row17156Orientation.signs 25 0xa243a38282a1a28182b5b2a4ba328571a271a321b3a87164ba43a34287a1a27174217164b243716274325132732143213210) = box17156_8_gram30_run0 :=
  box17156_8_gram30_run0_eq

def box17156_8_gram30 : Tree 12 := .close 25 0xa243a38282a1a28182b5b2a4ba328571a271a321b3a87164ba43a34287a1a27174217164b243716274325132732143213210
private theorem box17156_8_gram30_checked : box17156_8_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram30_run (by decide +kernel)

private def box17156_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram29_right.bind (run row17156Orientation.signs 19 0x8176869386736372617287a18791987173217164916374627162743242617321632143213210))).map Grid.toRows)
private def box17156_8_gram31_run0 : Option (Grid 12) := box17156_8_gram31_run0Rows.map Grid.ofRows
private theorem box17156_8_gram31_run0_eq : (box17156_8_gram29_right.bind (run row17156Orientation.signs 19 0x8176869386736372617287a18791987173217164916374627162743242617321632143213210)) = box17156_8_gram31_run0 := by decide +kernel

private theorem box17156_8_gram31_run : box17156_8_gram29_right.bind (run row17156Orientation.signs 19 0x8176869386736372617287a18791987173217164916374627162743242617321632143213210) = box17156_8_gram31_run0 :=
  box17156_8_gram31_run0_eq

def box17156_8_gram31 : Tree 12 := .close 19 0x8176869386736372617287a18791987173217164916374627162743242617321632143213210
private theorem box17156_8_gram31_checked : box17156_8_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram31_run (by decide +kernel)

def box17156_8_gram29 : Tree 12 := .split 1 0x7162 1 2 (63356767313751) box17156_8_gram30 box17156_8_gram31
private theorem box17156_8_gram29_checked : box17156_8_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram29_run box17156_8_gram29_left_eq box17156_8_gram29_right_eq box17156_8_gram30_checked box17156_8_gram31_checked

private theorem box17156_8_gram32_run : box17156_8_gram28_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram28_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram28_right

private def box17156_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram28_right 0 0 1 2 (63356767313751) false).map Grid.toRows)
private def box17156_8_gram32_left : Option (Grid 12) := box17156_8_gram32_leftRows.map Grid.ofRows
private theorem box17156_8_gram32_left_eq : splitChild? row17156Orientation.signs box17156_8_gram28_right 0 0 1 2 (63356767313751) false = box17156_8_gram32_left := by decide +kernel

private def box17156_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram28_right 0 0 1 2 (63356767313751) true).map Grid.toRows)
private def box17156_8_gram32_right : Option (Grid 12) := box17156_8_gram32_rightRows.map Grid.ofRows
private theorem box17156_8_gram32_right_eq : splitChild? row17156Orientation.signs box17156_8_gram28_right 0 0 1 2 (63356767313751) true = box17156_8_gram32_right := by decide +kernel

private def box17156_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram32_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210))).map Grid.toRows)
private def box17156_8_gram33_run0 : Option (Grid 12) := box17156_8_gram33_run0Rows.map Grid.ofRows
private theorem box17156_8_gram33_run0_eq : (box17156_8_gram32_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210)) = box17156_8_gram33_run0 := by decide +kernel

private theorem box17156_8_gram33_run : box17156_8_gram32_left.bind (run row17156Orientation.signs 9 0x716474969460b24351326341432140213210) = box17156_8_gram33_run0 :=
  box17156_8_gram33_run0_eq

private def box17156_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram33_run0 0 0 1 6 (-128118433368352) false).map Grid.toRows)
private def box17156_8_gram33_left : Option (Grid 12) := box17156_8_gram33_leftRows.map Grid.ofRows
private theorem box17156_8_gram33_left_eq : splitChild? row17156Orientation.signs box17156_8_gram33_run0 0 0 1 6 (-128118433368352) false = box17156_8_gram33_left := by decide +kernel

private def box17156_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram33_run0 0 0 1 6 (-128118433368352) true).map Grid.toRows)
private def box17156_8_gram33_right : Option (Grid 12) := box17156_8_gram33_rightRows.map Grid.ofRows
private theorem box17156_8_gram33_right_eq : splitChild? row17156Orientation.signs box17156_8_gram33_run0 0 0 1 6 (-128118433368352) true = box17156_8_gram33_right := by decide +kernel

private def box17156_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram33_left.bind (run row17156Orientation.signs 32 0xa243a382a281a27182b5b2a47164ba3282a18571a2717421a3217120b3a871648273703287a1a271742171647362ba61742173a874a6a672a342a271a27671647162a641))).map Grid.toRows)
private def box17156_8_gram34_run0 : Option (Grid 12) := box17156_8_gram34_run0Rows.map Grid.ofRows
private theorem box17156_8_gram34_run0_eq : (box17156_8_gram33_left.bind (run row17156Orientation.signs 32 0xa243a382a281a27182b5b2a47164ba3282a18571a2717421a3217120b3a871648273703287a1a271742171647362ba61742173a874a6a672a342a271a27671647162a641)) = box17156_8_gram34_run0 := by decide +kernel

private def box17156_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram34_run0.bind (run row17156Orientation.signs 2 0xa243a382))).map Grid.toRows)
private def box17156_8_gram34_run32 : Option (Grid 12) := box17156_8_gram34_run32Rows.map Grid.ofRows
private theorem box17156_8_gram34_run32_eq : (box17156_8_gram34_run0.bind (run row17156Orientation.signs 2 0xa243a382)) = box17156_8_gram34_run32 := by decide +kernel

private theorem box17156_8_gram34_run : box17156_8_gram33_left.bind (run row17156Orientation.signs 34 0xa243a382a281a27182b5b2a47164ba3282a18571a2717421a3217120b3a871648273703287a1a271742171647362ba61742173a874a6a672a342a271a27671647162a641) = box17156_8_gram34_run32 :=
  run_from_eq row17156Orientation.signs 32 2 0xa243a382a281a27182b5b2a47164ba3282a18571a2717421a3217120b3a871648273703287a1a271742171647362ba61742173a874a6a672a342a271a27671647162a641 box17156_8_gram34_run0_eq (box17156_8_gram34_run32_eq)

def box17156_8_gram34 : Tree 12 := .close 34 0xa243a382a281a27182b5b2a47164ba3282a18571a2717421a3217120b3a871648273703287a1a271742171647362ba61742173a874a6a672a342a271a27671647162a641
private theorem box17156_8_gram34_checked : box17156_8_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram34_run (by decide +kernel)

private def box17156_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram33_right.bind (run row17156Orientation.signs 32 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a886a782b5b2a4a16486938273b2639163ba439243a67273627062a34287a1a6718571a27140616031632143217120631070947162514242614061634160316310))).map Grid.toRows)
private def box17156_8_gram35_run0 : Option (Grid 12) := box17156_8_gram35_run0Rows.map Grid.ofRows
private theorem box17156_8_gram35_run0_eq : (box17156_8_gram33_right.bind (run row17156Orientation.signs 32 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a886a782b5b2a4a16486938273b2639163ba439243a67273627062a34287a1a6718571a27140616031632143217120631070947162514242614061634160316310)) = box17156_8_gram35_run0 := by decide +kernel

private def box17156_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram35_run0.bind (run row17156Orientation.signs 19 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a8))).map Grid.toRows)
private def box17156_8_gram35_run32 : Option (Grid 12) := box17156_8_gram35_run32Rows.map Grid.ofRows
private theorem box17156_8_gram35_run32_eq : (box17156_8_gram35_run0.bind (run row17156Orientation.signs 19 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a8)) = box17156_8_gram35_run32 := by decide +kernel

private theorem box17156_8_gram35_run : box17156_8_gram33_right.bind (run row17156Orientation.signs 51 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a886a782b5b2a4a16486938273b2639163ba439243a67273627062a34287a1a6718571a27140616031632143217120631070947162514242614061634160316310) = box17156_8_gram35_run32 :=
  run_from_eq row17156Orientation.signs 32 19 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a886a782b5b2a4a16486938273b2639163ba439243a67273627062a34287a1a6718571a27140616031632143217120631070947162514242614061634160316310 box17156_8_gram35_run0_eq (box17156_8_gram35_run32_eq)

def box17156_8_gram35 : Tree 12 := .close 51 0xb295b2a4ba84b98398639263984384a2843286a182a19871a27194609260216071206310b3a886a782b5b2a4a16486938273b2639163ba439243a67273627062a34287a1a6718571a27140616031632143217120631070947162514242614061634160316310
private theorem box17156_8_gram35_checked : box17156_8_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram35_run (by decide +kernel)

def box17156_8_gram33 : Tree 12 := .split 9 0x716474969460b24351326341432140213210 1 6 (-128118433368352) box17156_8_gram34 box17156_8_gram35
private theorem box17156_8_gram33_checked : box17156_8_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram33_run box17156_8_gram33_left_eq box17156_8_gram33_right_eq box17156_8_gram34_checked box17156_8_gram35_checked

private def box17156_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram32_right.bind (run row17156Orientation.signs 32 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba32703287a18571a2717421a32173217120b3a8a16471647064ba43924373a2a672a34287a1a27174219460712071647064b24353425142743251324321402173203210))).map Grid.toRows)
private def box17156_8_gram36_run0 : Option (Grid 12) := box17156_8_gram36_run0Rows.map Grid.ofRows
private theorem box17156_8_gram36_run0_eq : (box17156_8_gram32_right.bind (run row17156Orientation.signs 32 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba32703287a18571a2717421a32173217120b3a8a16471647064ba43924373a2a672a34287a1a27174219460712071647064b24353425142743251324321402173203210)) = box17156_8_gram36_run0 := by decide +kernel

private def box17156_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram36_run0.bind (run row17156Orientation.signs 30 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba327032))).map Grid.toRows)
private def box17156_8_gram36_run32 : Option (Grid 12) := box17156_8_gram36_run32Rows.map Grid.ofRows
private theorem box17156_8_gram36_run32_eq : (box17156_8_gram36_run0.bind (run row17156Orientation.signs 30 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba327032)) = box17156_8_gram36_run32 := by decide +kernel

private theorem box17156_8_gram36_run : box17156_8_gram32_right.bind (run row17156Orientation.signs 62 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba32703287a18571a2717421a32173217120b3a8a16471647064ba43924373a2a672a34287a1a27174219460712071647064b24353425142743251324321402173203210) = box17156_8_gram36_run32 :=
  run_from_eq row17156Orientation.signs 32 30 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba32703287a18571a2717421a32173217120b3a8a16471647064ba43924373a2a672a34287a1a27174219460712071647064b24353425142743251324321402173203210 box17156_8_gram36_run0_eq (box17156_8_gram36_run32_eq)

def box17156_8_gram36 : Tree 12 := .close 62 0x82b5b2959285b2a382a38593b9839283984384a253a243a2a382b952843282a19871a271a521a3217120a5b8b3a89187518782b5b2a47164ba32703287a18571a2717421a32173217120b3a8a16471647064ba43924373a2a672a34287a1a27174219460712071647064b24353425142743251324321402173203210
private theorem box17156_8_gram36_checked : box17156_8_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram36_run (by decide +kernel)

def box17156_8_gram32 : Tree 12 := .split 0 0x0 1 2 (63356767313751) box17156_8_gram33 box17156_8_gram36
private theorem box17156_8_gram32_checked : box17156_8_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram32_run box17156_8_gram32_left_eq box17156_8_gram32_right_eq box17156_8_gram33_checked box17156_8_gram36_checked

def box17156_8_gram28 : Tree 12 := .split 0 0x0 1 6 (-139403343787289) box17156_8_gram29 box17156_8_gram32
private theorem box17156_8_gram28_checked : box17156_8_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram28_run box17156_8_gram28_left_eq box17156_8_gram28_right_eq box17156_8_gram29_checked box17156_8_gram32_checked

def box17156_8_gram12 : Tree 12 := .split 0 0x0 1 2 (49648189675198) box17156_8_gram13 box17156_8_gram28
private theorem box17156_8_gram12_checked : box17156_8_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram12_run box17156_8_gram12_left_eq box17156_8_gram12_right_eq box17156_8_gram13_checked box17156_8_gram28_checked

def box17156_8_gram2 : Tree 12 := .split 0 0x0 1 6 (-161973164625162) box17156_8_gram3 box17156_8_gram12
private theorem box17156_8_gram2_checked : box17156_8_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram2_run box17156_8_gram2_left_eq box17156_8_gram2_right_eq box17156_8_gram3_checked box17156_8_gram12_checked

private theorem box17156_8_gram37_run : box17156_8_gram1_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram1_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram1_right

private def box17156_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_right 0 0 1 6 (-148793142550781) false).map Grid.toRows)
private def box17156_8_gram37_left : Option (Grid 12) := box17156_8_gram37_leftRows.map Grid.ofRows
private theorem box17156_8_gram37_left_eq : splitChild? row17156Orientation.signs box17156_8_gram1_right 0 0 1 6 (-148793142550781) false = box17156_8_gram37_left := by decide +kernel

private def box17156_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram1_right 0 0 1 6 (-148793142550781) true).map Grid.toRows)
private def box17156_8_gram37_right : Option (Grid 12) := box17156_8_gram37_rightRows.map Grid.ofRows
private theorem box17156_8_gram37_right_eq : splitChild? row17156Orientation.signs box17156_8_gram1_right 0 0 1 6 (-148793142550781) true = box17156_8_gram37_right := by decide +kernel

private def box17156_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram37_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_8_gram38_run0 : Option (Grid 12) := box17156_8_gram38_run0Rows.map Grid.ofRows
private theorem box17156_8_gram38_run0_eq : (box17156_8_gram37_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_8_gram38_run0 := by decide +kernel

private theorem box17156_8_gram38_run : box17156_8_gram37_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_8_gram38_run0 :=
  box17156_8_gram38_run0_eq

def box17156_8_gram38 : Tree 12 := .close 1 0x6021
private theorem box17156_8_gram38_checked : box17156_8_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram38_run (by decide +kernel)

private theorem box17156_8_gram39_run : box17156_8_gram37_right.bind (run row17156Orientation.signs 0 0x0) = box17156_8_gram37_right :=
  run_from_zero row17156Orientation.signs 0 box17156_8_gram37_right

private def box17156_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram37_right 0 0 1 6 (-132813332750098) false).map Grid.toRows)
private def box17156_8_gram39_left : Option (Grid 12) := box17156_8_gram39_leftRows.map Grid.ofRows
private theorem box17156_8_gram39_left_eq : splitChild? row17156Orientation.signs box17156_8_gram37_right 0 0 1 6 (-132813332750098) false = box17156_8_gram39_left := by decide +kernel

private def box17156_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram37_right 0 0 1 6 (-132813332750098) true).map Grid.toRows)
private def box17156_8_gram39_right : Option (Grid 12) := box17156_8_gram39_rightRows.map Grid.ofRows
private theorem box17156_8_gram39_right_eq : splitChild? row17156Orientation.signs box17156_8_gram37_right 0 0 1 6 (-132813332750098) true = box17156_8_gram39_right := by decide +kernel

private def box17156_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram39_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_8_gram40_run0 : Option (Grid 12) := box17156_8_gram40_run0Rows.map Grid.ofRows
private theorem box17156_8_gram40_run0_eq : (box17156_8_gram39_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_8_gram40_run0 := by decide +kernel

private theorem box17156_8_gram40_run : box17156_8_gram39_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_8_gram40_run0 :=
  box17156_8_gram40_run0_eq

def box17156_8_gram40 : Tree 12 := .close 1 0x6021
private theorem box17156_8_gram40_checked : box17156_8_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram40_run (by decide +kernel)

private def box17156_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram39_right.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_8_gram41_run0 : Option (Grid 12) := box17156_8_gram41_run0Rows.map Grid.ofRows
private theorem box17156_8_gram41_run0_eq : (box17156_8_gram39_right.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_8_gram41_run0 := by decide +kernel

private theorem box17156_8_gram41_run : box17156_8_gram39_right.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_8_gram41_run0 :=
  box17156_8_gram41_run0_eq

private def box17156_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram41_run0 0 0 1 2 (90934317274419) false).map Grid.toRows)
private def box17156_8_gram41_left : Option (Grid 12) := box17156_8_gram41_leftRows.map Grid.ofRows
private theorem box17156_8_gram41_left_eq : splitChild? row17156Orientation.signs box17156_8_gram41_run0 0 0 1 2 (90934317274419) false = box17156_8_gram41_left := by decide +kernel

private def box17156_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_8_gram41_run0 0 0 1 2 (90934317274419) true).map Grid.toRows)
private def box17156_8_gram41_right : Option (Grid 12) := box17156_8_gram41_rightRows.map Grid.ofRows
private theorem box17156_8_gram41_right_eq : splitChild? row17156Orientation.signs box17156_8_gram41_run0 0 0 1 2 (90934317274419) true = box17156_8_gram41_right := by decide +kernel

private def box17156_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram41_left.bind (run row17156Orientation.signs 32 0x817551a2813275a18271a521a5b8859751979187518782b59875b2a487a198718571a271ba61712051979187b1a67164a6727432703287a1a27173217320712071647064b24374324321402173203210))).map Grid.toRows)
private def box17156_8_gram42_run0 : Option (Grid 12) := box17156_8_gram42_run0Rows.map Grid.ofRows
private theorem box17156_8_gram42_run0_eq : (box17156_8_gram41_left.bind (run row17156Orientation.signs 32 0x817551a2813275a18271a521a5b8859751979187518782b59875b2a487a198718571a271ba61712051979187b1a67164a6727432703287a1a27173217320712071647064b24374324321402173203210)) = box17156_8_gram42_run0 := by decide +kernel

private def box17156_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram42_run0.bind (run row17156Orientation.signs 8 0x817551a2813275a18271a521a5b88597))).map Grid.toRows)
private def box17156_8_gram42_run32 : Option (Grid 12) := box17156_8_gram42_run32Rows.map Grid.ofRows
private theorem box17156_8_gram42_run32_eq : (box17156_8_gram42_run0.bind (run row17156Orientation.signs 8 0x817551a2813275a18271a521a5b88597)) = box17156_8_gram42_run32 := by decide +kernel

private theorem box17156_8_gram42_run : box17156_8_gram41_left.bind (run row17156Orientation.signs 40 0x817551a2813275a18271a521a5b8859751979187518782b59875b2a487a198718571a271ba61712051979187b1a67164a6727432703287a1a27173217320712071647064b24374324321402173203210) = box17156_8_gram42_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0x817551a2813275a18271a521a5b8859751979187518782b59875b2a487a198718571a271ba61712051979187b1a67164a6727432703287a1a27173217320712071647064b24374324321402173203210 box17156_8_gram42_run0_eq (box17156_8_gram42_run32_eq)

def box17156_8_gram42 : Tree 12 := .close 40 0x817551a2813275a18271a521a5b8859751979187518782b59875b2a487a198718571a271ba61712051979187b1a67164a6727432703287a1a27173217320712071647064b24374324321402173203210
private theorem box17156_8_gram42_checked : box17156_8_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box17156_8_gram42_run (by decide +kernel)

private def box17156_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_8_gram41_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_8_gram43_run0 : Option (Grid 12) := box17156_8_gram43_run0Rows.map Grid.ofRows
private theorem box17156_8_gram43_run0_eq : (box17156_8_gram41_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_8_gram43_run0 := by decide +kernel

private theorem box17156_8_gram43_run : box17156_8_gram41_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_8_gram43_run0 :=
  box17156_8_gram43_run0_eq

def box17156_8_gram43 : Tree 12 := .close 1 0x6021
private theorem box17156_8_gram43_checked : box17156_8_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box17156_8_gram43_run (by decide +kernel)

def box17156_8_gram41 : Tree 12 := .split 2 0xa276a641 1 2 (90934317274419) box17156_8_gram42 box17156_8_gram43
private theorem box17156_8_gram41_checked : box17156_8_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram41_run box17156_8_gram41_left_eq box17156_8_gram41_right_eq box17156_8_gram42_checked box17156_8_gram43_checked

def box17156_8_gram39 : Tree 12 := .split 0 0x0 1 6 (-132813332750098) box17156_8_gram40 box17156_8_gram41
private theorem box17156_8_gram39_checked : box17156_8_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram39_run box17156_8_gram39_left_eq box17156_8_gram39_right_eq box17156_8_gram40_checked box17156_8_gram41_checked

def box17156_8_gram37 : Tree 12 := .split 0 0x0 1 6 (-148793142550781) box17156_8_gram38 box17156_8_gram39
private theorem box17156_8_gram37_checked : box17156_8_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_8_gram37_run box17156_8_gram37_left_eq box17156_8_gram37_right_eq box17156_8_gram38_checked box17156_8_gram39_checked

def box17156_8_gram1 : Tree 12 := .split 4 0xa276a642a276a642 1 2 (77065344952305) box17156_8_gram2 box17156_8_gram37
theorem box17156_8_gram1_checked : box17156_8_gram1.checkToFrom row17156Orientation.signs (fun _ => false) box17156_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17156_8_gram1_run box17156_8_gram1_left_eq box17156_8_gram1_right_eq box17156_8_gram2_checked box17156_8_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
