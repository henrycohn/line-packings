module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_14_gram7_run : box17156_14_gram6_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram6_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram6_left

private def box17156_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram6_left 0 0 1 6 (-143099958150569) false).map Grid.toRows)
private def box17156_14_gram7_left : Option (Grid 12) := box17156_14_gram7_leftRows.map Grid.ofRows
private theorem box17156_14_gram7_left_eq : splitChild? row17156Orientation.signs box17156_14_gram6_left 0 0 1 6 (-143099958150569) false = box17156_14_gram7_left := by decide +kernel

private def box17156_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram6_left 0 0 1 6 (-143099958150569) true).map Grid.toRows)
private def box17156_14_gram7_right : Option (Grid 12) := box17156_14_gram7_rightRows.map Grid.ofRows
private theorem box17156_14_gram7_right_eq : splitChild? row17156Orientation.signs box17156_14_gram6_left 0 0 1 6 (-143099958150569) true = box17156_14_gram7_right := by decide +kernel

private theorem box17156_14_gram8_run : box17156_14_gram7_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram7_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram7_left

private def box17156_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram7_left 0 0 1 2 (40855274049272) false).map Grid.toRows)
private def box17156_14_gram8_left : Option (Grid 12) := box17156_14_gram8_leftRows.map Grid.ofRows
private theorem box17156_14_gram8_left_eq : splitChild? row17156Orientation.signs box17156_14_gram7_left 0 0 1 2 (40855274049272) false = box17156_14_gram8_left := by decide +kernel

private def box17156_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram7_left 0 0 1 2 (40855274049272) true).map Grid.toRows)
private def box17156_14_gram8_right : Option (Grid 12) := box17156_14_gram8_rightRows.map Grid.ofRows
private theorem box17156_14_gram8_right_eq : splitChild? row17156Orientation.signs box17156_14_gram7_left 0 0 1 2 (40855274049272) true = box17156_14_gram8_right := by decide +kernel

private def box17156_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram8_left.bind (run row17156Orientation.signs 7 0x9143946071627352432140213210))).map Grid.toRows)
private def box17156_14_gram9_run0 : Option (Grid 12) := box17156_14_gram9_run0Rows.map Grid.ofRows
private theorem box17156_14_gram9_run0_eq : (box17156_14_gram8_left.bind (run row17156Orientation.signs 7 0x9143946071627352432140213210)) = box17156_14_gram9_run0 := by decide +kernel

private theorem box17156_14_gram9_run : box17156_14_gram8_left.bind (run row17156Orientation.signs 7 0x9143946071627352432140213210) = box17156_14_gram9_run0 :=
  box17156_14_gram9_run0_eq

private def box17156_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram9_run0 0 0 1 6 (-154138202082559) false).map Grid.toRows)
private def box17156_14_gram9_left : Option (Grid 12) := box17156_14_gram9_leftRows.map Grid.ofRows
private theorem box17156_14_gram9_left_eq : splitChild? row17156Orientation.signs box17156_14_gram9_run0 0 0 1 6 (-154138202082559) false = box17156_14_gram9_left := by decide +kernel

private def box17156_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram9_run0 0 0 1 6 (-154138202082559) true).map Grid.toRows)
private def box17156_14_gram9_right : Option (Grid 12) := box17156_14_gram9_rightRows.map Grid.ofRows
private theorem box17156_14_gram9_right_eq : splitChild? row17156Orientation.signs box17156_14_gram9_run0 0 0 1 6 (-154138202082559) true = box17156_14_gram9_right := by decide +kernel

private def box17156_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram9_left.bind (run row17156Orientation.signs 5 0x71647496716294619160))).map Grid.toRows)
private def box17156_14_gram10_run0 : Option (Grid 12) := box17156_14_gram10_run0Rows.map Grid.ofRows
private theorem box17156_14_gram10_run0_eq : (box17156_14_gram9_left.bind (run row17156Orientation.signs 5 0x71647496716294619160)) = box17156_14_gram10_run0 := by decide +kernel

private theorem box17156_14_gram10_run : box17156_14_gram9_left.bind (run row17156Orientation.signs 5 0x71647496716294619160) = box17156_14_gram10_run0 :=
  box17156_14_gram10_run0_eq

private def box17156_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram10_run0 0 0 1 2 (34816818153991) false).map Grid.toRows)
private def box17156_14_gram10_left : Option (Grid 12) := box17156_14_gram10_leftRows.map Grid.ofRows
private theorem box17156_14_gram10_left_eq : splitChild? row17156Orientation.signs box17156_14_gram10_run0 0 0 1 2 (34816818153991) false = box17156_14_gram10_left := by decide +kernel

private def box17156_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram10_run0 0 0 1 2 (34816818153991) true).map Grid.toRows)
private def box17156_14_gram10_right : Option (Grid 12) := box17156_14_gram10_rightRows.map Grid.ofRows
private theorem box17156_14_gram10_right_eq : splitChild? row17156Orientation.signs box17156_14_gram10_run0 0 0 1 2 (34816818153991) true = box17156_14_gram10_right := by decide +kernel

private def box17156_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram10_left.bind (run row17156Orientation.signs 27 0x5193918381a25182a17282a1a2819871a271532182a751877164a14287a1a27174217164a142a2717421716474927162923182103210))).map Grid.toRows)
private def box17156_14_gram11_run0 : Option (Grid 12) := box17156_14_gram11_run0Rows.map Grid.ofRows
private theorem box17156_14_gram11_run0_eq : (box17156_14_gram10_left.bind (run row17156Orientation.signs 27 0x5193918381a25182a17282a1a2819871a271532182a751877164a14287a1a27174217164a142a2717421716474927162923182103210)) = box17156_14_gram11_run0 := by decide +kernel

private theorem box17156_14_gram11_run : box17156_14_gram10_left.bind (run row17156Orientation.signs 27 0x5193918381a25182a17282a1a2819871a271532182a751877164a14287a1a27174217164a142a2717421716474927162923182103210) = box17156_14_gram11_run0 :=
  box17156_14_gram11_run0_eq

def box17156_14_gram11 : Tree 12 := .close 27 0x5193918381a25182a17282a1a2819871a271532182a751877164a14287a1a27174217164a142a2717421716474927162923182103210
private theorem box17156_14_gram11_checked : box17156_14_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram11_run (by decide +kernel)

private def box17156_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram10_right.bind (run row17156Orientation.signs 32 0xb632634143b8b3a8b2a882b5ba84b28384a285628632843282a1a271a321b3a882b686a4b2a471648693ba43b243a6726372a342a1429871a2716521742173217164716274325132426173216321432182103210))).map Grid.toRows)
private def box17156_14_gram12_run0 : Option (Grid 12) := box17156_14_gram12_run0Rows.map Grid.ofRows
private theorem box17156_14_gram12_run0_eq : (box17156_14_gram10_right.bind (run row17156Orientation.signs 32 0xb632634143b8b3a8b2a882b5ba84b28384a285628632843282a1a271a321b3a882b686a4b2a471648693ba43b243a6726372a342a1429871a2716521742173217164716274325132426173216321432182103210)) = box17156_14_gram12_run0 := by decide +kernel

private def box17156_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram12_run0.bind (run row17156Orientation.signs 10 0xb632634143b8b3a8b2a882b5ba84b28384a28562))).map Grid.toRows)
private def box17156_14_gram12_run32 : Option (Grid 12) := box17156_14_gram12_run32Rows.map Grid.ofRows
private theorem box17156_14_gram12_run32_eq : (box17156_14_gram12_run0.bind (run row17156Orientation.signs 10 0xb632634143b8b3a8b2a882b5ba84b28384a28562)) = box17156_14_gram12_run32 := by decide +kernel

private theorem box17156_14_gram12_run : box17156_14_gram10_right.bind (run row17156Orientation.signs 42 0xb632634143b8b3a8b2a882b5ba84b28384a285628632843282a1a271a321b3a882b686a4b2a471648693ba43b243a6726372a342a1429871a2716521742173217164716274325132426173216321432182103210) = box17156_14_gram12_run32 :=
  run_from_eq row17156Orientation.signs 32 10 0xb632634143b8b3a8b2a882b5ba84b28384a285628632843282a1a271a321b3a882b686a4b2a471648693ba43b243a6726372a342a1429871a2716521742173217164716274325132426173216321432182103210 box17156_14_gram12_run0_eq (box17156_14_gram12_run32_eq)

def box17156_14_gram12 : Tree 12 := .close 42 0xb632634143b8b3a8b2a882b5ba84b28384a285628632843282a1a271a321b3a882b686a4b2a471648693ba43b243a6726372a342a1429871a2716521742173217164716274325132426173216321432182103210
private theorem box17156_14_gram12_checked : box17156_14_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram12_run (by decide +kernel)

def box17156_14_gram10 : Tree 12 := .split 5 0x71647496716294619160 1 2 (34816818153991) box17156_14_gram11 box17156_14_gram12
private theorem box17156_14_gram10_checked : box17156_14_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram10_run box17156_14_gram10_left_eq box17156_14_gram10_right_eq box17156_14_gram11_checked box17156_14_gram12_checked

private def box17156_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram9_right.bind (run row17156Orientation.signs 2 0x71649461))).map Grid.toRows)
private def box17156_14_gram13_run0 : Option (Grid 12) := box17156_14_gram13_run0Rows.map Grid.ofRows
private theorem box17156_14_gram13_run0_eq : (box17156_14_gram9_right.bind (run row17156Orientation.signs 2 0x71649461)) = box17156_14_gram13_run0 := by decide +kernel

private theorem box17156_14_gram13_run : box17156_14_gram9_right.bind (run row17156Orientation.signs 2 0x71649461) = box17156_14_gram13_run0 :=
  box17156_14_gram13_run0_eq

private def box17156_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram13_run0 0 0 1 2 (34816818153991) false).map Grid.toRows)
private def box17156_14_gram13_left : Option (Grid 12) := box17156_14_gram13_leftRows.map Grid.ofRows
private theorem box17156_14_gram13_left_eq : splitChild? row17156Orientation.signs box17156_14_gram13_run0 0 0 1 2 (34816818153991) false = box17156_14_gram13_left := by decide +kernel

private def box17156_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram13_run0 0 0 1 2 (34816818153991) true).map Grid.toRows)
private def box17156_14_gram13_right : Option (Grid 12) := box17156_14_gram13_rightRows.map Grid.ofRows
private theorem box17156_14_gram13_right_eq : splitChild? row17156Orientation.signs box17156_14_gram13_run0 0 0 1 2 (34816818153991) true = box17156_14_gram13_right := by decide +kernel

private def box17156_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram13_left.bind (run row17156Orientation.signs 32 0x21a882b5b2a48273ba63a6726372a342a14287a1a6718571a27175217321b3a851977364ba43b24391727162a3426342a142a27174214321a27671647492a642426192313210))).map Grid.toRows)
private def box17156_14_gram14_run0 : Option (Grid 12) := box17156_14_gram14_run0Rows.map Grid.ofRows
private theorem box17156_14_gram14_run0_eq : (box17156_14_gram13_left.bind (run row17156Orientation.signs 32 0x21a882b5b2a48273ba63a6726372a342a14287a1a6718571a27175217321b3a851977364ba43b24391727162a3426342a142a27174214321a27671647492a642426192313210)) = box17156_14_gram14_run0 := by decide +kernel

private def box17156_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram14_run0.bind (run row17156Orientation.signs 3 0x21a882b5b2a4))).map Grid.toRows)
private def box17156_14_gram14_run32 : Option (Grid 12) := box17156_14_gram14_run32Rows.map Grid.ofRows
private theorem box17156_14_gram14_run32_eq : (box17156_14_gram14_run0.bind (run row17156Orientation.signs 3 0x21a882b5b2a4)) = box17156_14_gram14_run32 := by decide +kernel

private theorem box17156_14_gram14_run : box17156_14_gram13_left.bind (run row17156Orientation.signs 35 0x21a882b5b2a48273ba63a6726372a342a14287a1a6718571a27175217321b3a851977364ba43b24391727162a3426342a142a27174214321a27671647492a642426192313210) = box17156_14_gram14_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x21a882b5b2a48273ba63a6726372a342a14287a1a6718571a27175217321b3a851977364ba43b24391727162a3426342a142a27174214321a27671647492a642426192313210 box17156_14_gram14_run0_eq (box17156_14_gram14_run32_eq)

def box17156_14_gram14 : Tree 12 := .close 35 0x21a882b5b2a48273ba63a6726372a342a14287a1a6718571a27175217321b3a851977364ba43b24391727162a3426342a142a27174214321a27671647492a642426192313210
private theorem box17156_14_gram14_checked : box17156_14_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram14_run (by decide +kernel)

private def box17156_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram13_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a271b3a88273a14287a1a271ba217162a342a142a27173647164b13274217164b2437362743251326341732143213210))).map Grid.toRows)
private def box17156_14_gram15_run0 : Option (Grid 12) := box17156_14_gram15_run0Rows.map Grid.ofRows
private theorem box17156_14_gram15_run0_eq : (box17156_14_gram13_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a271b3a88273a14287a1a271ba217162a342a142a27173647164b13274217164b2437362743251326341732143213210)) = box17156_14_gram15_run0 := by decide +kernel

private theorem box17156_14_gram15_run : box17156_14_gram13_right.bind (run row17156Orientation.signs 28 0x82b5b28382a18571a271b3a88273a14287a1a271ba217162a342a142a27173647164b13274217164b2437362743251326341732143213210) = box17156_14_gram15_run0 :=
  box17156_14_gram15_run0_eq

def box17156_14_gram15 : Tree 12 := .close 28 0x82b5b28382a18571a271b3a88273a14287a1a271ba217162a342a142a27173647164b13274217164b2437362743251326341732143213210
private theorem box17156_14_gram15_checked : box17156_14_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram15_run (by decide +kernel)

def box17156_14_gram13 : Tree 12 := .split 2 0x71649461 1 2 (34816818153991) box17156_14_gram14 box17156_14_gram15
private theorem box17156_14_gram13_checked : box17156_14_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram13_run box17156_14_gram13_left_eq box17156_14_gram13_right_eq box17156_14_gram14_checked box17156_14_gram15_checked

def box17156_14_gram9 : Tree 12 := .split 7 0x9143946071627352432140213210 1 6 (-154138202082559) box17156_14_gram10 box17156_14_gram13
private theorem box17156_14_gram9_checked : box17156_14_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram9_run box17156_14_gram9_left_eq box17156_14_gram9_right_eq box17156_14_gram10_checked box17156_14_gram13_checked

private def box17156_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram8_right.bind (run row17156Orientation.signs 10 0x7321716474327321b24371625142513243213210))).map Grid.toRows)
private def box17156_14_gram16_run0 : Option (Grid 12) := box17156_14_gram16_run0Rows.map Grid.ofRows
private theorem box17156_14_gram16_run0_eq : (box17156_14_gram8_right.bind (run row17156Orientation.signs 10 0x7321716474327321b24371625142513243213210)) = box17156_14_gram16_run0 := by decide +kernel

private theorem box17156_14_gram16_run : box17156_14_gram8_right.bind (run row17156Orientation.signs 10 0x7321716474327321b24371625142513243213210) = box17156_14_gram16_run0 :=
  box17156_14_gram16_run0_eq

private def box17156_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram16_run0 0 0 1 6 (-154138202082559) false).map Grid.toRows)
private def box17156_14_gram16_left : Option (Grid 12) := box17156_14_gram16_leftRows.map Grid.ofRows
private theorem box17156_14_gram16_left_eq : splitChild? row17156Orientation.signs box17156_14_gram16_run0 0 0 1 6 (-154138202082559) false = box17156_14_gram16_left := by decide +kernel

private def box17156_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram16_run0 0 0 1 6 (-154138202082559) true).map Grid.toRows)
private def box17156_14_gram16_right : Option (Grid 12) := box17156_14_gram16_rightRows.map Grid.ofRows
private theorem box17156_14_gram16_right_eq : splitChild? row17156Orientation.signs box17156_14_gram16_run0 0 0 1 6 (-154138202082559) true = box17156_14_gram16_right := by decide +kernel

private def box17156_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram16_left.bind (run row17156Orientation.signs 32 0x628787b582b5b7a4b2a48693ba32b73287a182a1987186718571a27175217321b3a886a7519751878273ba43b743a672a342a14287a1a271631073647164b2437462716274324261632160219160))).map Grid.toRows)
private def box17156_14_gram17_run0 : Option (Grid 12) := box17156_14_gram17_run0Rows.map Grid.ofRows
private theorem box17156_14_gram17_run0_eq : (box17156_14_gram16_left.bind (run row17156Orientation.signs 32 0x628787b582b5b7a4b2a48693ba32b73287a182a1987186718571a27175217321b3a886a7519751878273ba43b743a672a342a14287a1a271631073647164b2437462716274324261632160219160)) = box17156_14_gram17_run0 := by decide +kernel

private def box17156_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram17_run0.bind (run row17156Orientation.signs 7 0x628787b582b5b7a4b2a48693ba32))).map Grid.toRows)
private def box17156_14_gram17_run32 : Option (Grid 12) := box17156_14_gram17_run32Rows.map Grid.ofRows
private theorem box17156_14_gram17_run32_eq : (box17156_14_gram17_run0.bind (run row17156Orientation.signs 7 0x628787b582b5b7a4b2a48693ba32)) = box17156_14_gram17_run32 := by decide +kernel

private theorem box17156_14_gram17_run : box17156_14_gram16_left.bind (run row17156Orientation.signs 39 0x628787b582b5b7a4b2a48693ba32b73287a182a1987186718571a27175217321b3a886a7519751878273ba43b743a672a342a14287a1a271631073647164b2437462716274324261632160219160) = box17156_14_gram17_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x628787b582b5b7a4b2a48693ba32b73287a182a1987186718571a27175217321b3a886a7519751878273ba43b743a672a342a14287a1a271631073647164b2437462716274324261632160219160 box17156_14_gram17_run0_eq (box17156_14_gram17_run32_eq)

def box17156_14_gram17 : Tree 12 := .close 39 0x628787b582b5b7a4b2a48693ba32b73287a182a1987186718571a27175217321b3a886a7519751878273ba43b743a672a342a14287a1a271631073647164b2437462716274324261632160219160
private theorem box17156_14_gram17_checked : box17156_14_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram17_run (by decide +kernel)

private def box17156_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram16_right.bind (run row17156Orientation.signs 31 0xb1a4ba84b15484a251a2a1828432813282a1a281a521a5b8b1a682b5b2a48571a271ba61b1a6a1648273a672b13287a1a271732173647164742171646341))).map Grid.toRows)
private def box17156_14_gram18_run0 : Option (Grid 12) := box17156_14_gram18_run0Rows.map Grid.ofRows
private theorem box17156_14_gram18_run0_eq : (box17156_14_gram16_right.bind (run row17156Orientation.signs 31 0xb1a4ba84b15484a251a2a1828432813282a1a281a521a5b8b1a682b5b2a48571a271ba61b1a6a1648273a672b13287a1a271732173647164742171646341)) = box17156_14_gram18_run0 := by decide +kernel

private theorem box17156_14_gram18_run : box17156_14_gram16_right.bind (run row17156Orientation.signs 31 0xb1a4ba84b15484a251a2a1828432813282a1a281a521a5b8b1a682b5b2a48571a271ba61b1a6a1648273a672b13287a1a271732173647164742171646341) = box17156_14_gram18_run0 :=
  box17156_14_gram18_run0_eq

def box17156_14_gram18 : Tree 12 := .close 31 0xb1a4ba84b15484a251a2a1828432813282a1a281a521a5b8b1a682b5b2a48571a271ba61b1a6a1648273a672b13287a1a271732173647164742171646341
private theorem box17156_14_gram18_checked : box17156_14_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram18_run (by decide +kernel)

def box17156_14_gram16 : Tree 12 := .split 10 0x7321716474327321b24371625142513243213210 1 6 (-154138202082559) box17156_14_gram17 box17156_14_gram18
private theorem box17156_14_gram16_checked : box17156_14_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram16_run box17156_14_gram16_left_eq box17156_14_gram16_right_eq box17156_14_gram17_checked box17156_14_gram18_checked

def box17156_14_gram8 : Tree 12 := .split 0 0x0 1 2 (40855274049272) box17156_14_gram9 box17156_14_gram16
private theorem box17156_14_gram8_checked : box17156_14_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram8_run box17156_14_gram8_left_eq box17156_14_gram8_right_eq box17156_14_gram9_checked box17156_14_gram16_checked

private def box17156_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram7_right.bind (run row17156Orientation.signs 1 0xb164))).map Grid.toRows)
private def box17156_14_gram19_run0 : Option (Grid 12) := box17156_14_gram19_run0Rows.map Grid.ofRows
private theorem box17156_14_gram19_run0_eq : (box17156_14_gram7_right.bind (run row17156Orientation.signs 1 0xb164)) = box17156_14_gram19_run0 := by decide +kernel

private theorem box17156_14_gram19_run : box17156_14_gram7_right.bind (run row17156Orientation.signs 1 0xb164) = box17156_14_gram19_run0 :=
  box17156_14_gram19_run0_eq

private def box17156_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram19_run0 0 0 1 2 (40855274049272) false).map Grid.toRows)
private def box17156_14_gram19_left : Option (Grid 12) := box17156_14_gram19_leftRows.map Grid.ofRows
private theorem box17156_14_gram19_left_eq : splitChild? row17156Orientation.signs box17156_14_gram19_run0 0 0 1 2 (40855274049272) false = box17156_14_gram19_left := by decide +kernel

private def box17156_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram19_run0 0 0 1 2 (40855274049272) true).map Grid.toRows)
private def box17156_14_gram19_right : Option (Grid 12) := box17156_14_gram19_rightRows.map Grid.ofRows
private theorem box17156_14_gram19_right_eq : splitChild? row17156Orientation.signs box17156_14_gram19_run0 0 0 1 2 (40855274049272) true = box17156_14_gram19_right := by decide +kernel

private def box17156_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram19_left.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_14_gram20_run0 : Option (Grid 12) := box17156_14_gram20_run0Rows.map Grid.ofRows
private theorem box17156_14_gram20_run0_eq : (box17156_14_gram19_left.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_14_gram20_run0 := by decide +kernel

private theorem box17156_14_gram20_run : box17156_14_gram19_left.bind (run row17156Orientation.signs 2 0x43213210) = box17156_14_gram20_run0 :=
  box17156_14_gram20_run0_eq

private def box17156_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram20_run0 0 0 1 6 (-132061714218580) false).map Grid.toRows)
private def box17156_14_gram20_left : Option (Grid 12) := box17156_14_gram20_leftRows.map Grid.ofRows
private theorem box17156_14_gram20_left_eq : splitChild? row17156Orientation.signs box17156_14_gram20_run0 0 0 1 6 (-132061714218580) false = box17156_14_gram20_left := by decide +kernel

private def box17156_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram20_run0 0 0 1 6 (-132061714218580) true).map Grid.toRows)
private def box17156_14_gram20_right : Option (Grid 12) := box17156_14_gram20_rightRows.map Grid.ofRows
private theorem box17156_14_gram20_right_eq : splitChild? row17156Orientation.signs box17156_14_gram20_run0 0 0 1 6 (-132061714218580) true = box17156_14_gram20_right := by decide +kernel

private def box17156_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram20_left.bind (run row17156Orientation.signs 32 0x716474a6a672a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a2769143a672a6429460a276a672a642a2767462a6424261))).map Grid.toRows)
private def box17156_14_gram21_run0 : Option (Grid 12) := box17156_14_gram21_run0Rows.map Grid.ofRows
private theorem box17156_14_gram21_run0_eq : (box17156_14_gram20_left.bind (run row17156Orientation.signs 32 0x716474a6a672a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a2769143a672a6429460a276a672a642a2767462a6424261)) = box17156_14_gram21_run0 := by decide +kernel

private def box17156_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram21_run0.bind (run row17156Orientation.signs 4 0x716474a6a672a276))).map Grid.toRows)
private def box17156_14_gram21_run32 : Option (Grid 12) := box17156_14_gram21_run32Rows.map Grid.ofRows
private theorem box17156_14_gram21_run32_eq : (box17156_14_gram21_run0.bind (run row17156Orientation.signs 4 0x716474a6a672a276)) = box17156_14_gram21_run32 := by decide +kernel

private theorem box17156_14_gram21_run : box17156_14_gram20_left.bind (run row17156Orientation.signs 36 0x716474a6a672a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a2769143a672a6429460a276a672a642a2767462a6424261) = box17156_14_gram21_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x716474a6a672a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a2769143a672a6429460a276a672a642a2767462a6424261 box17156_14_gram21_run0_eq (box17156_14_gram21_run32_eq)

private def box17156_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram21_run32 0 0 1 2 (34816818153991) false).map Grid.toRows)
private def box17156_14_gram21_left : Option (Grid 12) := box17156_14_gram21_leftRows.map Grid.ofRows
private theorem box17156_14_gram21_left_eq : splitChild? row17156Orientation.signs box17156_14_gram21_run32 0 0 1 2 (34816818153991) false = box17156_14_gram21_left := by decide +kernel

private def box17156_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram21_run32 0 0 1 2 (34816818153991) true).map Grid.toRows)
private def box17156_14_gram21_right : Option (Grid 12) := box17156_14_gram21_rightRows.map Grid.ofRows
private theorem box17156_14_gram21_right_eq : splitChild? row17156Orientation.signs box17156_14_gram21_run32 0 0 1 2 (34816818153991) true = box17156_14_gram21_right := by decide +kernel

private def box17156_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram21_left.bind (run row17156Orientation.signs 7 0x6342426132616341632143213210))).map Grid.toRows)
private def box17156_14_gram22_run0 : Option (Grid 12) := box17156_14_gram22_run0Rows.map Grid.ofRows
private theorem box17156_14_gram22_run0_eq : (box17156_14_gram21_left.bind (run row17156Orientation.signs 7 0x6342426132616341632143213210)) = box17156_14_gram22_run0 := by decide +kernel

private theorem box17156_14_gram22_run : box17156_14_gram21_left.bind (run row17156Orientation.signs 7 0x6342426132616341632143213210) = box17156_14_gram22_run0 :=
  box17156_14_gram22_run0_eq

def box17156_14_gram22 : Tree 12 := .close 7 0x6342426132616341632143213210
private theorem box17156_14_gram22_checked : box17156_14_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram22_run (by decide +kernel)

private def box17156_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram21_right.bind (run row17156Orientation.signs 32 0x21a8a27682b5b2a48273ba63b263a672a342a14287a1a6718571a271ba6175216321b3a85197b1439172736271627352a14251424261326163419231a32143213210))).map Grid.toRows)
private def box17156_14_gram23_run0 : Option (Grid 12) := box17156_14_gram23_run0Rows.map Grid.ofRows
private theorem box17156_14_gram23_run0_eq : (box17156_14_gram21_right.bind (run row17156Orientation.signs 32 0x21a8a27682b5b2a48273ba63b263a672a342a14287a1a6718571a271ba6175216321b3a85197b1439172736271627352a14251424261326163419231a32143213210)) = box17156_14_gram23_run0 := by decide +kernel

private def box17156_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram23_run0.bind (run row17156Orientation.signs 1 0x21a8))).map Grid.toRows)
private def box17156_14_gram23_run32 : Option (Grid 12) := box17156_14_gram23_run32Rows.map Grid.ofRows
private theorem box17156_14_gram23_run32_eq : (box17156_14_gram23_run0.bind (run row17156Orientation.signs 1 0x21a8)) = box17156_14_gram23_run32 := by decide +kernel

private theorem box17156_14_gram23_run : box17156_14_gram21_right.bind (run row17156Orientation.signs 33 0x21a8a27682b5b2a48273ba63b263a672a342a14287a1a6718571a271ba6175216321b3a85197b1439172736271627352a14251424261326163419231a32143213210) = box17156_14_gram23_run32 :=
  run_from_eq row17156Orientation.signs 32 1 0x21a8a27682b5b2a48273ba63b263a672a342a14287a1a6718571a271ba6175216321b3a85197b1439172736271627352a14251424261326163419231a32143213210 box17156_14_gram23_run0_eq (box17156_14_gram23_run32_eq)

def box17156_14_gram23 : Tree 12 := .close 33 0x21a8a27682b5b2a48273ba63b263a672a342a14287a1a6718571a271ba6175216321b3a85197b1439172736271627352a14251424261326163419231a32143213210
private theorem box17156_14_gram23_checked : box17156_14_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram23_run (by decide +kernel)

def box17156_14_gram21 : Tree 12 := .split 36 0x716474a6a672a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a276a672a642a2769143a672a6429460a276a672a642a2767462a6424261 1 2 (34816818153991) box17156_14_gram22 box17156_14_gram23
private theorem box17156_14_gram21_checked : box17156_14_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram21_run box17156_14_gram21_left_eq box17156_14_gram21_right_eq box17156_14_gram22_checked box17156_14_gram23_checked

private def box17156_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram20_right.bind (run row17156Orientation.signs 5 0x43624261326163416321))).map Grid.toRows)
private def box17156_14_gram24_run0 : Option (Grid 12) := box17156_14_gram24_run0Rows.map Grid.ofRows
private theorem box17156_14_gram24_run0_eq : (box17156_14_gram20_right.bind (run row17156Orientation.signs 5 0x43624261326163416321)) = box17156_14_gram24_run0 := by decide +kernel

private theorem box17156_14_gram24_run : box17156_14_gram20_right.bind (run row17156Orientation.signs 5 0x43624261326163416321) = box17156_14_gram24_run0 :=
  box17156_14_gram24_run0_eq

def box17156_14_gram24 : Tree 12 := .close 5 0x43624261326163416321
private theorem box17156_14_gram24_checked : box17156_14_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram24_run (by decide +kernel)

def box17156_14_gram20 : Tree 12 := .split 2 0x43213210 1 6 (-132061714218580) box17156_14_gram21 box17156_14_gram24
private theorem box17156_14_gram20_checked : box17156_14_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram20_run box17156_14_gram20_left_eq box17156_14_gram20_right_eq box17156_14_gram21_checked box17156_14_gram24_checked

private def box17156_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram19_right.bind (run row17156Orientation.signs 8 0x71647432b24373625132432182103210))).map Grid.toRows)
private def box17156_14_gram25_run0 : Option (Grid 12) := box17156_14_gram25_run0Rows.map Grid.ofRows
private theorem box17156_14_gram25_run0_eq : (box17156_14_gram19_right.bind (run row17156Orientation.signs 8 0x71647432b24373625132432182103210)) = box17156_14_gram25_run0 := by decide +kernel

private theorem box17156_14_gram25_run : box17156_14_gram19_right.bind (run row17156Orientation.signs 8 0x71647432b24373625132432182103210) = box17156_14_gram25_run0 :=
  box17156_14_gram25_run0_eq

private def box17156_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram25_run0 0 0 1 6 (-132061714218580) false).map Grid.toRows)
private def box17156_14_gram25_left : Option (Grid 12) := box17156_14_gram25_leftRows.map Grid.ofRows
private theorem box17156_14_gram25_left_eq : splitChild? row17156Orientation.signs box17156_14_gram25_run0 0 0 1 6 (-132061714218580) false = box17156_14_gram25_left := by decide +kernel

private def box17156_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram25_run0 0 0 1 6 (-132061714218580) true).map Grid.toRows)
private def box17156_14_gram25_right : Option (Grid 12) := box17156_14_gram25_rightRows.map Grid.ofRows
private theorem box17156_14_gram25_right_eq : splitChild? row17156Orientation.signs box17156_14_gram25_run0 0 0 1 6 (-132061714218580) true = box17156_14_gram25_right := by decide +kernel

private def box17156_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram25_left.bind (run row17156Orientation.signs 25 0x82b5852182a182b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a4ba43a672a642a342a271a27671647162a641))).map Grid.toRows)
private def box17156_14_gram26_run0 : Option (Grid 12) := box17156_14_gram26_run0Rows.map Grid.ofRows
private theorem box17156_14_gram26_run0_eq : (box17156_14_gram25_left.bind (run row17156Orientation.signs 25 0x82b5852182a182b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a4ba43a672a642a342a271a27671647162a641)) = box17156_14_gram26_run0 := by decide +kernel

private theorem box17156_14_gram26_run : box17156_14_gram25_left.bind (run row17156Orientation.signs 25 0x82b5852182a182b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a4ba43a672a642a342a271a27671647162a641) = box17156_14_gram26_run0 :=
  box17156_14_gram26_run0_eq

private def box17156_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram26_run0 0 0 1 2 (46893729944553) false).map Grid.toRows)
private def box17156_14_gram26_left : Option (Grid 12) := box17156_14_gram26_leftRows.map Grid.ofRows
private theorem box17156_14_gram26_left_eq : splitChild? row17156Orientation.signs box17156_14_gram26_run0 0 0 1 2 (46893729944553) false = box17156_14_gram26_left := by decide +kernel

private def box17156_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram26_run0 0 0 1 2 (46893729944553) true).map Grid.toRows)
private def box17156_14_gram26_right : Option (Grid 12) := box17156_14_gram26_rightRows.map Grid.ofRows
private theorem box17156_14_gram26_right_eq : splitChild? row17156Orientation.signs box17156_14_gram26_run0 0 0 1 2 (46893729944553) true = box17156_14_gram26_right := by decide +kernel

private def box17156_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram26_left.bind (run row17156Orientation.signs 18 0xa382a372a281a271732182b5b2a4b243736271627352a142a27142616341852143213210))).map Grid.toRows)
private def box17156_14_gram27_run0 : Option (Grid 12) := box17156_14_gram27_run0Rows.map Grid.ofRows
private theorem box17156_14_gram27_run0_eq : (box17156_14_gram26_left.bind (run row17156Orientation.signs 18 0xa382a372a281a271732182b5b2a4b243736271627352a142a27142616341852143213210)) = box17156_14_gram27_run0 := by decide +kernel

private theorem box17156_14_gram27_run : box17156_14_gram26_left.bind (run row17156Orientation.signs 18 0xa382a372a281a271732182b5b2a4b243736271627352a142a27142616341852143213210) = box17156_14_gram27_run0 :=
  box17156_14_gram27_run0_eq

def box17156_14_gram27 : Tree 12 := .close 18 0xa382a372a281a271732182b5b2a4b243736271627352a142a27142616341852143213210
private theorem box17156_14_gram27_checked : box17156_14_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram27_run (by decide +kernel)

private def box17156_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram26_right.bind (run row17156Orientation.signs 32 0xa3727362a281a2716341732143b8b3a873a882b5b2a4ba84a28384a2a3827162a342a1428432813282a1a27182b5b2a4a1647164b243a672a271ba618521742143217164716251427432b1324261732143213210))).map Grid.toRows)
private def box17156_14_gram28_run0 : Option (Grid 12) := box17156_14_gram28_run0Rows.map Grid.ofRows
private theorem box17156_14_gram28_run0_eq : (box17156_14_gram26_right.bind (run row17156Orientation.signs 32 0xa3727362a281a2716341732143b8b3a873a882b5b2a4ba84a28384a2a3827162a342a1428432813282a1a27182b5b2a4a1647164b243a672a271ba618521742143217164716251427432b1324261732143213210)) = box17156_14_gram28_run0 := by decide +kernel

private def box17156_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram28_run0.bind (run row17156Orientation.signs 10 0xa3727362a281a2716341732143b8b3a873a882b5))).map Grid.toRows)
private def box17156_14_gram28_run32 : Option (Grid 12) := box17156_14_gram28_run32Rows.map Grid.ofRows
private theorem box17156_14_gram28_run32_eq : (box17156_14_gram28_run0.bind (run row17156Orientation.signs 10 0xa3727362a281a2716341732143b8b3a873a882b5)) = box17156_14_gram28_run32 := by decide +kernel

private theorem box17156_14_gram28_run : box17156_14_gram26_right.bind (run row17156Orientation.signs 42 0xa3727362a281a2716341732143b8b3a873a882b5b2a4ba84a28384a2a3827162a342a1428432813282a1a27182b5b2a4a1647164b243a672a271ba618521742143217164716251427432b1324261732143213210) = box17156_14_gram28_run32 :=
  run_from_eq row17156Orientation.signs 32 10 0xa3727362a281a2716341732143b8b3a873a882b5b2a4ba84a28384a2a3827162a342a1428432813282a1a27182b5b2a4a1647164b243a672a271ba618521742143217164716251427432b1324261732143213210 box17156_14_gram28_run0_eq (box17156_14_gram28_run32_eq)

def box17156_14_gram28 : Tree 12 := .close 42 0xa3727362a281a2716341732143b8b3a873a882b5b2a4ba84a28384a2a3827162a342a1428432813282a1a27182b5b2a4a1647164b243a672a271ba618521742143217164716251427432b1324261732143213210
private theorem box17156_14_gram28_checked : box17156_14_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram28_run (by decide +kernel)

def box17156_14_gram26 : Tree 12 := .split 25 0x82b5852182a182b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a4ba43a672a642a342a271a27671647162a641 1 2 (46893729944553) box17156_14_gram27 box17156_14_gram28
private theorem box17156_14_gram26_checked : box17156_14_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram26_run box17156_14_gram26_left_eq box17156_14_gram26_right_eq box17156_14_gram27_checked box17156_14_gram28_checked

private def box17156_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram25_right.bind (run row17156Orientation.signs 8 0x62a7a621a276a164a672a671a2717162))).map Grid.toRows)
private def box17156_14_gram29_run0 : Option (Grid 12) := box17156_14_gram29_run0Rows.map Grid.ofRows
private theorem box17156_14_gram29_run0_eq : (box17156_14_gram25_right.bind (run row17156Orientation.signs 8 0x62a7a621a276a164a672a671a2717162)) = box17156_14_gram29_run0 := by decide +kernel

private theorem box17156_14_gram29_run : box17156_14_gram25_right.bind (run row17156Orientation.signs 8 0x62a7a621a276a164a672a671a2717162) = box17156_14_gram29_run0 :=
  box17156_14_gram29_run0_eq

def box17156_14_gram29 : Tree 12 := .close 8 0x62a7a621a276a164a672a671a2717162
private theorem box17156_14_gram29_checked : box17156_14_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram29_run (by decide +kernel)

def box17156_14_gram25 : Tree 12 := .split 8 0x71647432b24373625132432182103210 1 6 (-132061714218580) box17156_14_gram26 box17156_14_gram29
private theorem box17156_14_gram25_checked : box17156_14_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram25_run box17156_14_gram25_left_eq box17156_14_gram25_right_eq box17156_14_gram26_checked box17156_14_gram29_checked

def box17156_14_gram19 : Tree 12 := .split 1 0xb164 1 2 (40855274049272) box17156_14_gram20 box17156_14_gram25
private theorem box17156_14_gram19_checked : box17156_14_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram19_run box17156_14_gram19_left_eq box17156_14_gram19_right_eq box17156_14_gram20_checked box17156_14_gram25_checked

def box17156_14_gram7 : Tree 12 := .split 0 0x0 1 6 (-143099958150569) box17156_14_gram8 box17156_14_gram19
theorem box17156_14_gram7_checked : box17156_14_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram7_run box17156_14_gram7_left_eq box17156_14_gram7_right_eq box17156_14_gram8_checked box17156_14_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
