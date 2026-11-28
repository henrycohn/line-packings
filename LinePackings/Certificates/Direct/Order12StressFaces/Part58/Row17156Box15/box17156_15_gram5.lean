module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_15_gram5_run : box17156_15_gram4_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram4_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram4_left

private def box17156_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram4_left 0 0 1 6 (-143719492372235) false).map Grid.toRows)
private def box17156_15_gram5_left : Option (Grid 12) := box17156_15_gram5_leftRows.map Grid.ofRows
private theorem box17156_15_gram5_left_eq : splitChild? row17156Orientation.signs box17156_15_gram4_left 0 0 1 6 (-143719492372235) false = box17156_15_gram5_left := by decide +kernel

private def box17156_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram4_left 0 0 1 6 (-143719492372235) true).map Grid.toRows)
private def box17156_15_gram5_right : Option (Grid 12) := box17156_15_gram5_rightRows.map Grid.ofRows
private theorem box17156_15_gram5_right_eq : splitChild? row17156Orientation.signs box17156_15_gram4_left 0 0 1 6 (-143719492372235) true = box17156_15_gram5_right := by decide +kernel

private theorem box17156_15_gram6_run : box17156_15_gram5_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram5_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram5_left

private def box17156_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram5_left 0 0 1 2 (41668546230884) false).map Grid.toRows)
private def box17156_15_gram6_left : Option (Grid 12) := box17156_15_gram6_leftRows.map Grid.ofRows
private theorem box17156_15_gram6_left_eq : splitChild? row17156Orientation.signs box17156_15_gram5_left 0 0 1 2 (41668546230884) false = box17156_15_gram6_left := by decide +kernel

private def box17156_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram5_left 0 0 1 2 (41668546230884) true).map Grid.toRows)
private def box17156_15_gram6_right : Option (Grid 12) := box17156_15_gram6_rightRows.map Grid.ofRows
private theorem box17156_15_gram6_right_eq : splitChild? row17156Orientation.signs box17156_15_gram5_left 0 0 1 2 (41668546230884) true = box17156_15_gram6_right := by decide +kernel

private def box17156_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram6_left.bind (run row17156Orientation.signs 6 0x916492549460432140213210))).map Grid.toRows)
private def box17156_15_gram7_run0 : Option (Grid 12) := box17156_15_gram7_run0Rows.map Grid.ofRows
private theorem box17156_15_gram7_run0_eq : (box17156_15_gram6_left.bind (run row17156Orientation.signs 6 0x916492549460432140213210)) = box17156_15_gram7_run0 := by decide +kernel

private theorem box17156_15_gram7_run : box17156_15_gram6_left.bind (run row17156Orientation.signs 6 0x916492549460432140213210) = box17156_15_gram7_run0 :=
  box17156_15_gram7_run0_eq

private def box17156_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram7_run0 0 0 1 6 (-154716053251769) false).map Grid.toRows)
private def box17156_15_gram7_left : Option (Grid 12) := box17156_15_gram7_leftRows.map Grid.ofRows
private theorem box17156_15_gram7_left_eq : splitChild? row17156Orientation.signs box17156_15_gram7_run0 0 0 1 6 (-154716053251769) false = box17156_15_gram7_left := by decide +kernel

private def box17156_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram7_run0 0 0 1 6 (-154716053251769) true).map Grid.toRows)
private def box17156_15_gram7_right : Option (Grid 12) := box17156_15_gram7_rightRows.map Grid.ofRows
private theorem box17156_15_gram7_right_eq : splitChild? row17156Orientation.signs box17156_15_gram7_run0 0 0 1 6 (-154716053251769) true = box17156_15_gram7_right := by decide +kernel

private def box17156_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram7_left.bind (run row17156Orientation.signs 7 0x7364631074967162946160219160))).map Grid.toRows)
private def box17156_15_gram8_run0 : Option (Grid 12) := box17156_15_gram8_run0Rows.map Grid.ofRows
private theorem box17156_15_gram8_run0_eq : (box17156_15_gram7_left.bind (run row17156Orientation.signs 7 0x7364631074967162946160219160)) = box17156_15_gram8_run0 := by decide +kernel

private theorem box17156_15_gram8_run : box17156_15_gram7_left.bind (run row17156Orientation.signs 7 0x7364631074967162946160219160) = box17156_15_gram8_run0 :=
  box17156_15_gram8_run0_eq

private def box17156_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram8_run0 0 0 1 2 (35772459092243) false).map Grid.toRows)
private def box17156_15_gram8_left : Option (Grid 12) := box17156_15_gram8_leftRows.map Grid.ofRows
private theorem box17156_15_gram8_left_eq : splitChild? row17156Orientation.signs box17156_15_gram8_run0 0 0 1 2 (35772459092243) false = box17156_15_gram8_left := by decide +kernel

private def box17156_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram8_run0 0 0 1 2 (35772459092243) true).map Grid.toRows)
private def box17156_15_gram8_right : Option (Grid 12) := box17156_15_gram8_rightRows.map Grid.ofRows
private theorem box17156_15_gram8_right_eq : splitChild? row17156Orientation.signs box17156_15_gram8_run0 0 0 1 2 (35772459092243) true = box17156_15_gram8_right := by decide +kernel

private def box17156_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram8_left.bind (run row17156Orientation.signs 28 0x10959183984384a281a25182a1429832843282a1a2818571a27182a7518787a17164a142a271742171647492716251425132923182103210))).map Grid.toRows)
private def box17156_15_gram9_run0 : Option (Grid 12) := box17156_15_gram9_run0Rows.map Grid.ofRows
private theorem box17156_15_gram9_run0_eq : (box17156_15_gram8_left.bind (run row17156Orientation.signs 28 0x10959183984384a281a25182a1429832843282a1a2818571a27182a7518787a17164a142a271742171647492716251425132923182103210)) = box17156_15_gram9_run0 := by decide +kernel

private theorem box17156_15_gram9_run : box17156_15_gram8_left.bind (run row17156Orientation.signs 28 0x10959183984384a281a25182a1429832843282a1a2818571a27182a7518787a17164a142a271742171647492716251425132923182103210) = box17156_15_gram9_run0 :=
  box17156_15_gram9_run0_eq

def box17156_15_gram9 : Tree 12 := .close 28 0x10959183984384a281a25182a1429832843282a1a2818571a27182a7518787a17164a142a271742171647492716251425132923182103210
private theorem box17156_15_gram9_checked : box17156_15_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram9_run (by decide +kernel)

private def box17156_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram8_right.bind (run row17156Orientation.signs 23 0x82b5b28382a18571b3a88273ba43b243a342a14287a1a27173647164746271625142743251324261732143213210))).map Grid.toRows)
private def box17156_15_gram10_run0 : Option (Grid 12) := box17156_15_gram10_run0Rows.map Grid.ofRows
private theorem box17156_15_gram10_run0_eq : (box17156_15_gram8_right.bind (run row17156Orientation.signs 23 0x82b5b28382a18571b3a88273ba43b243a342a14287a1a27173647164746271625142743251324261732143213210)) = box17156_15_gram10_run0 := by decide +kernel

private theorem box17156_15_gram10_run : box17156_15_gram8_right.bind (run row17156Orientation.signs 23 0x82b5b28382a18571b3a88273ba43b243a342a14287a1a27173647164746271625142743251324261732143213210) = box17156_15_gram10_run0 :=
  box17156_15_gram10_run0_eq

def box17156_15_gram10 : Tree 12 := .close 23 0x82b5b28382a18571b3a88273ba43b243a342a14287a1a27173647164746271625142743251324261732143213210
private theorem box17156_15_gram10_checked : box17156_15_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram10_run (by decide +kernel)

def box17156_15_gram8 : Tree 12 := .split 7 0x7364631074967162946160219160 1 2 (35772459092243) box17156_15_gram9 box17156_15_gram10
private theorem box17156_15_gram8_checked : box17156_15_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram8_run box17156_15_gram8_left_eq box17156_15_gram8_right_eq box17156_15_gram9_checked box17156_15_gram10_checked

private def box17156_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram7_right.bind (run row17156Orientation.signs 2 0x71629461))).map Grid.toRows)
private def box17156_15_gram11_run0 : Option (Grid 12) := box17156_15_gram11_run0Rows.map Grid.ofRows
private theorem box17156_15_gram11_run0_eq : (box17156_15_gram7_right.bind (run row17156Orientation.signs 2 0x71629461)) = box17156_15_gram11_run0 := by decide +kernel

private theorem box17156_15_gram11_run : box17156_15_gram7_right.bind (run row17156Orientation.signs 2 0x71629461) = box17156_15_gram11_run0 :=
  box17156_15_gram11_run0_eq

private def box17156_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram11_run0 0 0 1 2 (35772459092243) false).map Grid.toRows)
private def box17156_15_gram11_left : Option (Grid 12) := box17156_15_gram11_leftRows.map Grid.ofRows
private theorem box17156_15_gram11_left_eq : splitChild? row17156Orientation.signs box17156_15_gram11_run0 0 0 1 2 (35772459092243) false = box17156_15_gram11_left := by decide +kernel

private def box17156_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram11_run0 0 0 1 2 (35772459092243) true).map Grid.toRows)
private def box17156_15_gram11_right : Option (Grid 12) := box17156_15_gram11_rightRows.map Grid.ofRows
private theorem box17156_15_gram11_right_eq : splitChild? row17156Orientation.signs box17156_15_gram11_run0 0 0 1 2 (35772459092243) true = box17156_15_gram11_right := by decide +kernel

private def box17156_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram11_left.bind (run row17156Orientation.signs 23 0xa672a281a271a621a1648273a672a14287a1a671a271732173647162634174214321716474924261923182103210))).map Grid.toRows)
private def box17156_15_gram12_run0 : Option (Grid 12) := box17156_15_gram12_run0Rows.map Grid.ofRows
private theorem box17156_15_gram12_run0_eq : (box17156_15_gram11_left.bind (run row17156Orientation.signs 23 0xa672a281a271a621a1648273a672a14287a1a671a271732173647162634174214321716474924261923182103210)) = box17156_15_gram12_run0 := by decide +kernel

private theorem box17156_15_gram12_run : box17156_15_gram11_left.bind (run row17156Orientation.signs 23 0xa672a281a271a621a1648273a672a14287a1a671a271732173647162634174214321716474924261923182103210) = box17156_15_gram12_run0 :=
  box17156_15_gram12_run0_eq

def box17156_15_gram12 : Tree 12 := .close 23 0xa672a281a271a621a1648273a672a14287a1a671a271732173647162634174214321716474924261923182103210
private theorem box17156_15_gram12_checked : box17156_15_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram12_run (by decide +kernel)

private def box17156_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram11_right.bind (run row17156Orientation.signs 32 0xa1525132a5b853a8a5b454b38571a271ba21a521a321b3a8a14287a1a271ba217164a342a142b132a27174217164a543b243716253425142743254325132a321732143213210))).map Grid.toRows)
private def box17156_15_gram13_run0 : Option (Grid 12) := box17156_15_gram13_run0Rows.map Grid.ofRows
private theorem box17156_15_gram13_run0_eq : (box17156_15_gram11_right.bind (run row17156Orientation.signs 32 0xa1525132a5b853a8a5b454b38571a271ba21a521a321b3a8a14287a1a271ba217164a342a142b132a27174217164a543b243716253425142743254325132a321732143213210)) = box17156_15_gram13_run0 := by decide +kernel

private def box17156_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram13_run0.bind (run row17156Orientation.signs 3 0xa1525132a5b8))).map Grid.toRows)
private def box17156_15_gram13_run32 : Option (Grid 12) := box17156_15_gram13_run32Rows.map Grid.ofRows
private theorem box17156_15_gram13_run32_eq : (box17156_15_gram13_run0.bind (run row17156Orientation.signs 3 0xa1525132a5b8)) = box17156_15_gram13_run32 := by decide +kernel

private theorem box17156_15_gram13_run : box17156_15_gram11_right.bind (run row17156Orientation.signs 35 0xa1525132a5b853a8a5b454b38571a271ba21a521a321b3a8a14287a1a271ba217164a342a142b132a27174217164a543b243716253425142743254325132a321732143213210) = box17156_15_gram13_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0xa1525132a5b853a8a5b454b38571a271ba21a521a321b3a8a14287a1a271ba217164a342a142b132a27174217164a543b243716253425142743254325132a321732143213210 box17156_15_gram13_run0_eq (box17156_15_gram13_run32_eq)

def box17156_15_gram13 : Tree 12 := .close 35 0xa1525132a5b853a8a5b454b38571a271ba21a521a321b3a8a14287a1a271ba217164a342a142b132a27174217164a543b243716253425142743254325132a321732143213210
private theorem box17156_15_gram13_checked : box17156_15_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram13_run (by decide +kernel)

def box17156_15_gram11 : Tree 12 := .split 2 0x71629461 1 2 (35772459092243) box17156_15_gram12 box17156_15_gram13
private theorem box17156_15_gram11_checked : box17156_15_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram11_run box17156_15_gram11_left_eq box17156_15_gram11_right_eq box17156_15_gram12_checked box17156_15_gram13_checked

def box17156_15_gram7 : Tree 12 := .split 6 0x916492549460432140213210 1 6 (-154716053251769) box17156_15_gram8 box17156_15_gram11
private theorem box17156_15_gram7_checked : box17156_15_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram7_run box17156_15_gram7_left_eq box17156_15_gram7_right_eq box17156_15_gram8_checked box17156_15_gram11_checked

private def box17156_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram6_right.bind (run row17156Orientation.signs 32 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421a5b882b5a521852182a1a27182b3b3a8b2a47164ba32a321b3a8ba43a572a342a271742171647421716474327321b24371625342514254325132432182103210))).map Grid.toRows)
private def box17156_15_gram14_run0 : Option (Grid 12) := box17156_15_gram14_run0Rows.map Grid.ofRows
private theorem box17156_15_gram14_run0_eq : (box17156_15_gram6_right.bind (run row17156Orientation.signs 32 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421a5b882b5a521852182a1a27182b3b3a8b2a47164ba32a321b3a8ba43a572a342a271742171647421716474327321b24371625342514254325132432182103210)) = box17156_15_gram14_run0 := by decide +kernel

private def box17156_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram14_run0.bind (run row17156Orientation.signs 29 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421))).map Grid.toRows)
private def box17156_15_gram14_run32 : Option (Grid 12) := box17156_15_gram14_run32Rows.map Grid.ofRows
private theorem box17156_15_gram14_run32_eq : (box17156_15_gram14_run0.bind (run row17156Orientation.signs 29 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421)) = box17156_15_gram14_run32 := by decide +kernel

private theorem box17156_15_gram14_run : box17156_15_gram6_right.bind (run row17156Orientation.signs 61 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421a5b882b5a521852182a1a27182b3b3a8b2a47164ba32a321b3a8ba43a572a342a271742171647421716474327321b24371625342514254325132432182103210) = box17156_15_gram14_run32 :=
  run_from_eq row17156Orientation.signs 32 29 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421a5b882b5a521852182a1a27182b3b3a8b2a47164ba32a321b3a8ba43a572a342a271742171647421716474327321b24371625342514254325132432182103210 box17156_15_gram14_run0_eq (box17156_15_gram14_run32_eq)

def box17156_15_gram14 : Tree 12 := .close 61 0x54315421532143b8b3a851a7a1b4ba845384b15484a251a2a3825142b132513282b55384b25454b3a5b843b8b3a853a8ba8484a2a38285218421a5b882b5a521852182a1a27182b3b3a8b2a47164ba32a321b3a8ba43a572a342a271742171647421716474327321b24371625342514254325132432182103210
private theorem box17156_15_gram14_checked : box17156_15_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram14_run (by decide +kernel)

def box17156_15_gram6 : Tree 12 := .split 0 0x0 1 2 (41668546230884) box17156_15_gram7 box17156_15_gram14
private theorem box17156_15_gram6_checked : box17156_15_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram6_run box17156_15_gram6_left_eq box17156_15_gram6_right_eq box17156_15_gram7_checked box17156_15_gram14_checked

private def box17156_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram5_right.bind (run row17156Orientation.signs 1 0xb164))).map Grid.toRows)
private def box17156_15_gram15_run0 : Option (Grid 12) := box17156_15_gram15_run0Rows.map Grid.ofRows
private theorem box17156_15_gram15_run0_eq : (box17156_15_gram5_right.bind (run row17156Orientation.signs 1 0xb164)) = box17156_15_gram15_run0 := by decide +kernel

private theorem box17156_15_gram15_run : box17156_15_gram5_right.bind (run row17156Orientation.signs 1 0xb164) = box17156_15_gram15_run0 :=
  box17156_15_gram15_run0_eq

private def box17156_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram15_run0 0 0 1 2 (41668546230884) false).map Grid.toRows)
private def box17156_15_gram15_left : Option (Grid 12) := box17156_15_gram15_leftRows.map Grid.ofRows
private theorem box17156_15_gram15_left_eq : splitChild? row17156Orientation.signs box17156_15_gram15_run0 0 0 1 2 (41668546230884) false = box17156_15_gram15_left := by decide +kernel

private def box17156_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram15_run0 0 0 1 2 (41668546230884) true).map Grid.toRows)
private def box17156_15_gram15_right : Option (Grid 12) := box17156_15_gram15_rightRows.map Grid.ofRows
private theorem box17156_15_gram15_right_eq : splitChild? row17156Orientation.signs box17156_15_gram15_run0 0 0 1 2 (41668546230884) true = box17156_15_gram15_right := by decide +kernel

private def box17156_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram15_left.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_15_gram16_run0 : Option (Grid 12) := box17156_15_gram16_run0Rows.map Grid.ofRows
private theorem box17156_15_gram16_run0_eq : (box17156_15_gram15_left.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_15_gram16_run0 := by decide +kernel

private theorem box17156_15_gram16_run : box17156_15_gram15_left.bind (run row17156Orientation.signs 2 0x43213210) = box17156_15_gram16_run0 :=
  box17156_15_gram16_run0_eq

private def box17156_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram16_run0 0 0 1 6 (-132722931492701) false).map Grid.toRows)
private def box17156_15_gram16_left : Option (Grid 12) := box17156_15_gram16_leftRows.map Grid.ofRows
private theorem box17156_15_gram16_left_eq : splitChild? row17156Orientation.signs box17156_15_gram16_run0 0 0 1 6 (-132722931492701) false = box17156_15_gram16_left := by decide +kernel

private def box17156_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram16_run0 0 0 1 6 (-132722931492701) true).map Grid.toRows)
private def box17156_15_gram16_right : Option (Grid 12) := box17156_15_gram16_rightRows.map Grid.ofRows
private theorem box17156_15_gram16_right_eq : splitChild? row17156Orientation.signs box17156_15_gram16_run0 0 0 1 6 (-132722931492701) true = box17156_15_gram16_right := by decide +kernel

private def box17156_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram16_left.bind (run row17156Orientation.signs 3 0x736443214261))).map Grid.toRows)
private def box17156_15_gram17_run0 : Option (Grid 12) := box17156_15_gram17_run0Rows.map Grid.ofRows
private theorem box17156_15_gram17_run0_eq : (box17156_15_gram16_left.bind (run row17156Orientation.signs 3 0x736443214261)) = box17156_15_gram17_run0 := by decide +kernel

private theorem box17156_15_gram17_run : box17156_15_gram16_left.bind (run row17156Orientation.signs 3 0x736443214261) = box17156_15_gram17_run0 :=
  box17156_15_gram17_run0_eq

private def box17156_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram17_run0 0 0 1 2 (35772459092243) false).map Grid.toRows)
private def box17156_15_gram17_left : Option (Grid 12) := box17156_15_gram17_leftRows.map Grid.ofRows
private theorem box17156_15_gram17_left_eq : splitChild? row17156Orientation.signs box17156_15_gram17_run0 0 0 1 2 (35772459092243) false = box17156_15_gram17_left := by decide +kernel

private def box17156_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram17_run0 0 0 1 2 (35772459092243) true).map Grid.toRows)
private def box17156_15_gram17_right : Option (Grid 12) := box17156_15_gram17_rightRows.map Grid.ofRows
private theorem box17156_15_gram17_right_eq : splitChild? row17156Orientation.signs box17156_15_gram17_run0 0 0 1 2 (35772459092243) true = box17156_15_gram17_right := by decide +kernel

private def box17156_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram17_left.bind (run row17156Orientation.signs 9 0x643232616321634242613261634143213210))).map Grid.toRows)
private def box17156_15_gram18_run0 : Option (Grid 12) := box17156_15_gram18_run0Rows.map Grid.ofRows
private theorem box17156_15_gram18_run0_eq : (box17156_15_gram17_left.bind (run row17156Orientation.signs 9 0x643232616321634242613261634143213210)) = box17156_15_gram18_run0 := by decide +kernel

private theorem box17156_15_gram18_run : box17156_15_gram17_left.bind (run row17156Orientation.signs 9 0x643232616321634242613261634143213210) = box17156_15_gram18_run0 :=
  box17156_15_gram18_run0_eq

def box17156_15_gram18 : Tree 12 := .close 9 0x643232616321634242613261634143213210
private theorem box17156_15_gram18_checked : box17156_15_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram18_run (by decide +kernel)

private def box17156_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram17_right.bind (run row17156Orientation.signs 29 0xa672a281a27182718251a621852151978273916373627162a642a142a2716321a276716474627162a64251427432426132616341432182103210))).map Grid.toRows)
private def box17156_15_gram19_run0 : Option (Grid 12) := box17156_15_gram19_run0Rows.map Grid.ofRows
private theorem box17156_15_gram19_run0_eq : (box17156_15_gram17_right.bind (run row17156Orientation.signs 29 0xa672a281a27182718251a621852151978273916373627162a642a142a2716321a276716474627162a64251427432426132616341432182103210)) = box17156_15_gram19_run0 := by decide +kernel

private theorem box17156_15_gram19_run : box17156_15_gram17_right.bind (run row17156Orientation.signs 29 0xa672a281a27182718251a621852151978273916373627162a642a142a2716321a276716474627162a64251427432426132616341432182103210) = box17156_15_gram19_run0 :=
  box17156_15_gram19_run0_eq

def box17156_15_gram19 : Tree 12 := .close 29 0xa672a281a27182718251a621852151978273916373627162a642a142a2716321a276716474627162a64251427432426132616341432182103210
private theorem box17156_15_gram19_checked : box17156_15_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram19_run (by decide +kernel)

def box17156_15_gram17 : Tree 12 := .split 3 0x736443214261 1 2 (35772459092243) box17156_15_gram18 box17156_15_gram19
private theorem box17156_15_gram17_checked : box17156_15_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram17_run box17156_15_gram17_left_eq box17156_15_gram17_right_eq box17156_15_gram18_checked box17156_15_gram19_checked

private def box17156_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram16_right.bind (run row17156Orientation.signs 5 0x43624261326163416321))).map Grid.toRows)
private def box17156_15_gram20_run0 : Option (Grid 12) := box17156_15_gram20_run0Rows.map Grid.ofRows
private theorem box17156_15_gram20_run0_eq : (box17156_15_gram16_right.bind (run row17156Orientation.signs 5 0x43624261326163416321)) = box17156_15_gram20_run0 := by decide +kernel

private theorem box17156_15_gram20_run : box17156_15_gram16_right.bind (run row17156Orientation.signs 5 0x43624261326163416321) = box17156_15_gram20_run0 :=
  box17156_15_gram20_run0_eq

def box17156_15_gram20 : Tree 12 := .close 5 0x43624261326163416321
private theorem box17156_15_gram20_checked : box17156_15_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram20_run (by decide +kernel)

def box17156_15_gram16 : Tree 12 := .split 2 0x43213210 1 6 (-132722931492701) box17156_15_gram17 box17156_15_gram20
private theorem box17156_15_gram16_checked : box17156_15_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram16_run box17156_15_gram16_left_eq box17156_15_gram16_right_eq box17156_15_gram17_checked box17156_15_gram20_checked

private def box17156_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram15_right.bind (run row17156Orientation.signs 7 0x71647432b132b243736243213210))).map Grid.toRows)
private def box17156_15_gram21_run0 : Option (Grid 12) := box17156_15_gram21_run0Rows.map Grid.ofRows
private theorem box17156_15_gram21_run0_eq : (box17156_15_gram15_right.bind (run row17156Orientation.signs 7 0x71647432b132b243736243213210)) = box17156_15_gram21_run0 := by decide +kernel

private theorem box17156_15_gram21_run : box17156_15_gram15_right.bind (run row17156Orientation.signs 7 0x71647432b132b243736243213210) = box17156_15_gram21_run0 :=
  box17156_15_gram21_run0_eq

private def box17156_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram21_run0 0 0 1 6 (-132722931492701) false).map Grid.toRows)
private def box17156_15_gram21_left : Option (Grid 12) := box17156_15_gram21_leftRows.map Grid.ofRows
private theorem box17156_15_gram21_left_eq : splitChild? row17156Orientation.signs box17156_15_gram21_run0 0 0 1 6 (-132722931492701) false = box17156_15_gram21_left := by decide +kernel

private def box17156_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram21_run0 0 0 1 6 (-132722931492701) true).map Grid.toRows)
private def box17156_15_gram21_right : Option (Grid 12) := box17156_15_gram21_rightRows.map Grid.ofRows
private theorem box17156_15_gram21_right_eq : splitChild? row17156Orientation.signs box17156_15_gram21_run0 0 0 1 6 (-132722931492701) true = box17156_15_gram21_right := by decide +kernel

private def box17156_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram21_left.bind (run row17156Orientation.signs 17 0x82b3b3a8ba61b132b2a4ba61b132b2a4ba61a321a672a642a271a27671647162a641))).map Grid.toRows)
private def box17156_15_gram22_run0 : Option (Grid 12) := box17156_15_gram22_run0Rows.map Grid.ofRows
private theorem box17156_15_gram22_run0_eq : (box17156_15_gram21_left.bind (run row17156Orientation.signs 17 0x82b3b3a8ba61b132b2a4ba61b132b2a4ba61a321a672a642a271a27671647162a641)) = box17156_15_gram22_run0 := by decide +kernel

private theorem box17156_15_gram22_run : box17156_15_gram21_left.bind (run row17156Orientation.signs 17 0x82b3b3a8ba61b132b2a4ba61b132b2a4ba61a321a672a642a271a27671647162a641) = box17156_15_gram22_run0 :=
  box17156_15_gram22_run0_eq

private def box17156_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram22_run0 0 0 1 2 (47564633369525) false).map Grid.toRows)
private def box17156_15_gram22_left : Option (Grid 12) := box17156_15_gram22_leftRows.map Grid.ofRows
private theorem box17156_15_gram22_left_eq : splitChild? row17156Orientation.signs box17156_15_gram22_run0 0 0 1 2 (47564633369525) false = box17156_15_gram22_left := by decide +kernel

private def box17156_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram22_run0 0 0 1 2 (47564633369525) true).map Grid.toRows)
private def box17156_15_gram22_right : Option (Grid 12) := box17156_15_gram22_rightRows.map Grid.ofRows
private theorem box17156_15_gram22_right_eq : splitChild? row17156Orientation.signs box17156_15_gram22_run0 0 0 1 2 (47564633369525) true = box17156_15_gram22_right := by decide +kernel

private def box17156_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram22_left.bind (run row17156Orientation.signs 31 0xa862863286a182a1a2818671a2716321213032a882b5b2a4b243a672a342a142a2716341852143217162a642a14251428632513282a1a271426182103210))).map Grid.toRows)
private def box17156_15_gram23_run0 : Option (Grid 12) := box17156_15_gram23_run0Rows.map Grid.ofRows
private theorem box17156_15_gram23_run0_eq : (box17156_15_gram22_left.bind (run row17156Orientation.signs 31 0xa862863286a182a1a2818671a2716321213032a882b5b2a4b243a672a342a142a2716341852143217162a642a14251428632513282a1a271426182103210)) = box17156_15_gram23_run0 := by decide +kernel

private theorem box17156_15_gram23_run : box17156_15_gram22_left.bind (run row17156Orientation.signs 31 0xa862863286a182a1a2818671a2716321213032a882b5b2a4b243a672a342a142a2716341852143217162a642a14251428632513282a1a271426182103210) = box17156_15_gram23_run0 :=
  box17156_15_gram23_run0_eq

def box17156_15_gram23 : Tree 12 := .close 31 0xa862863286a182a1a2818671a2716321213032a882b5b2a4b243a672a342a142a2716341852143217162a642a14251428632513282a1a271426182103210
private theorem box17156_15_gram23_checked : box17156_15_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram23_run (by decide +kernel)

private def box17156_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram22_right.bind (run row17156Orientation.signs 32 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84a16454b384a2a382a6727162813282a1a27185218421a32182b5b2a4716482a1a271852174217164b24371625342514274325432513282a1a271432182103210))).map Grid.toRows)
private def box17156_15_gram24_run0 : Option (Grid 12) := box17156_15_gram24_run0Rows.map Grid.ofRows
private theorem box17156_15_gram24_run0_eq : (box17156_15_gram22_right.bind (run row17156Orientation.signs 32 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84a16454b384a2a382a6727162813282a1a27185218421a32182b5b2a4716482a1a271852174217164b24371625342514274325432513282a1a271432182103210)) = box17156_15_gram24_run0 := by decide +kernel

private def box17156_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram24_run0.bind (run row17156Orientation.signs 21 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84))).map Grid.toRows)
private def box17156_15_gram24_run32 : Option (Grid 12) := box17156_15_gram24_run32Rows.map Grid.ofRows
private theorem box17156_15_gram24_run32_eq : (box17156_15_gram24_run0.bind (run row17156Orientation.signs 21 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84)) = box17156_15_gram24_run32 := by decide +kernel

private theorem box17156_15_gram24_run : box17156_15_gram22_right.bind (run row17156Orientation.signs 53 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84a16454b384a2a382a6727162813282a1a27185218421a32182b5b2a4716482a1a271852174217164b24371625342514274325432513282a1a271432182103210) = box17156_15_gram24_run32 :=
  run_from_eq row17156Orientation.signs 32 21 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84a16454b384a2a382a6727162813282a1a27185218421a32182b5b2a4716482a1a271852174217164b24371625342514274325432513282a1a271432182103210 box17156_15_gram24_run0_eq (box17156_15_gram24_run32_eq)

def box17156_15_gram24 : Tree 12 := .close 53 0x51a4518454b3854384a253a243a281a251a2a382a1828432813282a1a271a521a5b8b3a882b5b2a4ba84a16454b384a2a382a6727162813282a1a27185218421a32182b5b2a4716482a1a271852174217164b24371625342514274325432513282a1a271432182103210
private theorem box17156_15_gram24_checked : box17156_15_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram24_run (by decide +kernel)

def box17156_15_gram22 : Tree 12 := .split 17 0x82b3b3a8ba61b132b2a4ba61b132b2a4ba61a321a672a642a271a27671647162a641 1 2 (47564633369525) box17156_15_gram23 box17156_15_gram24
private theorem box17156_15_gram22_checked : box17156_15_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram22_run box17156_15_gram22_left_eq box17156_15_gram22_right_eq box17156_15_gram23_checked box17156_15_gram24_checked

private def box17156_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram21_right.bind (run row17156Orientation.signs 28 0x321032a821a8a27682b5b2a4a364a164a6728571ba61a6215197a276a1649163b243a672a14287a1a671a271632143217162514242616341))).map Grid.toRows)
private def box17156_15_gram25_run0 : Option (Grid 12) := box17156_15_gram25_run0Rows.map Grid.ofRows
private theorem box17156_15_gram25_run0_eq : (box17156_15_gram21_right.bind (run row17156Orientation.signs 28 0x321032a821a8a27682b5b2a4a364a164a6728571ba61a6215197a276a1649163b243a672a14287a1a671a271632143217162514242616341)) = box17156_15_gram25_run0 := by decide +kernel

private theorem box17156_15_gram25_run : box17156_15_gram21_right.bind (run row17156Orientation.signs 28 0x321032a821a8a27682b5b2a4a364a164a6728571ba61a6215197a276a1649163b243a672a14287a1a671a271632143217162514242616341) = box17156_15_gram25_run0 :=
  box17156_15_gram25_run0_eq

def box17156_15_gram25 : Tree 12 := .close 28 0x321032a821a8a27682b5b2a4a364a164a6728571ba61a6215197a276a1649163b243a672a14287a1a671a271632143217162514242616341
private theorem box17156_15_gram25_checked : box17156_15_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram25_run (by decide +kernel)

def box17156_15_gram21 : Tree 12 := .split 7 0x71647432b132b243736243213210 1 6 (-132722931492701) box17156_15_gram22 box17156_15_gram25
private theorem box17156_15_gram21_checked : box17156_15_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram21_run box17156_15_gram21_left_eq box17156_15_gram21_right_eq box17156_15_gram22_checked box17156_15_gram25_checked

def box17156_15_gram15 : Tree 12 := .split 1 0xb164 1 2 (41668546230884) box17156_15_gram16 box17156_15_gram21
private theorem box17156_15_gram15_checked : box17156_15_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram15_run box17156_15_gram15_left_eq box17156_15_gram15_right_eq box17156_15_gram16_checked box17156_15_gram21_checked

def box17156_15_gram5 : Tree 12 := .split 0 0x0 1 6 (-143719492372235) box17156_15_gram6 box17156_15_gram15
theorem box17156_15_gram5_checked : box17156_15_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram5_run box17156_15_gram5_left_eq box17156_15_gram5_right_eq box17156_15_gram6_checked box17156_15_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
