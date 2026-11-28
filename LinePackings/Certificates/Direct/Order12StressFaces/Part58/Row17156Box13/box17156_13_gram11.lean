module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_13_gram11_run : box17156_13_gram10_left.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram10_left :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram10_left

private def box17156_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram10_left 0 0 1 6 (-142481401950509) false).map Grid.toRows)
private def box17156_13_gram11_left : Option (Grid 12) := box17156_13_gram11_leftRows.map Grid.ofRows
private theorem box17156_13_gram11_left_eq : splitChild? row17156Orientation.signs box17156_13_gram10_left 0 0 1 6 (-142481401950509) false = box17156_13_gram11_left := by decide +kernel

private def box17156_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram10_left 0 0 1 6 (-142481401950509) true).map Grid.toRows)
private def box17156_13_gram11_right : Option (Grid 12) := box17156_13_gram11_rightRows.map Grid.ofRows
private theorem box17156_13_gram11_right_eq : splitChild? row17156Orientation.signs box17156_13_gram10_left 0 0 1 6 (-142481401950509) true = box17156_13_gram11_right := by decide +kernel

private theorem box17156_13_gram12_run : box17156_13_gram11_left.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram11_left :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram11_left

private def box17156_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram11_left 0 0 1 2 (40039918403695) false).map Grid.toRows)
private def box17156_13_gram12_left : Option (Grid 12) := box17156_13_gram12_leftRows.map Grid.ofRows
private theorem box17156_13_gram12_left_eq : splitChild? row17156Orientation.signs box17156_13_gram11_left 0 0 1 2 (40039918403695) false = box17156_13_gram12_left := by decide +kernel

private def box17156_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram11_left 0 0 1 2 (40039918403695) true).map Grid.toRows)
private def box17156_13_gram12_right : Option (Grid 12) := box17156_13_gram12_rightRows.map Grid.ofRows
private theorem box17156_13_gram12_right_eq : splitChild? row17156Orientation.signs box17156_13_gram11_left 0 0 1 2 (40039918403695) true = box17156_13_gram12_right := by decide +kernel

private def box17156_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram12_left.bind (run row17156Orientation.signs 6 0x914394607352432140213210))).map Grid.toRows)
private def box17156_13_gram13_run0 : Option (Grid 12) := box17156_13_gram13_run0Rows.map Grid.ofRows
private theorem box17156_13_gram13_run0_eq : (box17156_13_gram12_left.bind (run row17156Orientation.signs 6 0x914394607352432140213210)) = box17156_13_gram13_run0 := by decide +kernel

private theorem box17156_13_gram13_run : box17156_13_gram12_left.bind (run row17156Orientation.signs 6 0x914394607352432140213210) = box17156_13_gram13_run0 :=
  box17156_13_gram13_run0_eq

private def box17156_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram13_run0 0 0 1 6 (-153561165931353) false).map Grid.toRows)
private def box17156_13_gram13_left : Option (Grid 12) := box17156_13_gram13_leftRows.map Grid.ofRows
private theorem box17156_13_gram13_left_eq : splitChild? row17156Orientation.signs box17156_13_gram13_run0 0 0 1 6 (-153561165931353) false = box17156_13_gram13_left := by decide +kernel

private def box17156_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram13_run0 0 0 1 6 (-153561165931353) true).map Grid.toRows)
private def box17156_13_gram13_right : Option (Grid 12) := box17156_13_gram13_rightRows.map Grid.ofRows
private theorem box17156_13_gram13_right_eq : splitChild? row17156Orientation.signs box17156_13_gram13_run0 0 0 1 6 (-153561165931353) true = box17156_13_gram13_right := by decide +kernel

private def box17156_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram13_left.bind (run row17156Orientation.signs 3 0x716294619160))).map Grid.toRows)
private def box17156_13_gram14_run0 : Option (Grid 12) := box17156_13_gram14_run0Rows.map Grid.ofRows
private theorem box17156_13_gram14_run0_eq : (box17156_13_gram13_left.bind (run row17156Orientation.signs 3 0x716294619160)) = box17156_13_gram14_run0 := by decide +kernel

private theorem box17156_13_gram14_run : box17156_13_gram13_left.bind (run row17156Orientation.signs 3 0x716294619160) = box17156_13_gram14_run0 :=
  box17156_13_gram14_run0_eq

private def box17156_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram14_run0 0 0 1 2 (33861105253011) false).map Grid.toRows)
private def box17156_13_gram14_left : Option (Grid 12) := box17156_13_gram14_leftRows.map Grid.ofRows
private theorem box17156_13_gram14_left_eq : splitChild? row17156Orientation.signs box17156_13_gram14_run0 0 0 1 2 (33861105253011) false = box17156_13_gram14_left := by decide +kernel

private def box17156_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram14_run0 0 0 1 2 (33861105253011) true).map Grid.toRows)
private def box17156_13_gram14_right : Option (Grid 12) := box17156_13_gram14_rightRows.map Grid.ofRows
private theorem box17156_13_gram14_right_eq : splitChild? row17156Orientation.signs box17156_13_gram14_run0 0 0 1 2 (33861105253011) true = box17156_13_gram14_right := by decide +kernel

private def box17156_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram14_left.bind (run row17156Orientation.signs 18 0xa182a172a28182a7a14287a1a2717164a142a27174217164749294609231402182103210))).map Grid.toRows)
private def box17156_13_gram15_run0 : Option (Grid 12) := box17156_13_gram15_run0Rows.map Grid.ofRows
private theorem box17156_13_gram15_run0_eq : (box17156_13_gram14_left.bind (run row17156Orientation.signs 18 0xa182a172a28182a7a14287a1a2717164a142a27174217164749294609231402182103210)) = box17156_13_gram15_run0 := by decide +kernel

private theorem box17156_13_gram15_run : box17156_13_gram14_left.bind (run row17156Orientation.signs 18 0xa182a172a28182a7a14287a1a2717164a142a27174217164749294609231402182103210) = box17156_13_gram15_run0 :=
  box17156_13_gram15_run0_eq

def box17156_13_gram15 : Tree 12 := .close 18 0xa182a172a28182a7a14287a1a2717164a142a27174217164749294609231402182103210
private theorem box17156_13_gram15_checked : box17156_13_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram15_run (by decide +kernel)

private def box17156_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram14_right.bind (run row17156Orientation.signs 32 0xa182a17282a1a281a2718251852151b7518782b57164b7838273a142b732b13287a1a27174217321b3a8b2a47164ba43b743b243a342a142a271742173214321716471625142743251324261732143213210))).map Grid.toRows)
private def box17156_13_gram16_run0 : Option (Grid 12) := box17156_13_gram16_run0Rows.map Grid.ofRows
private theorem box17156_13_gram16_run0_eq : (box17156_13_gram14_right.bind (run row17156Orientation.signs 32 0xa182a17282a1a281a2718251852151b7518782b57164b7838273a142b732b13287a1a27174217321b3a8b2a47164ba43b743b243a342a142a271742173214321716471625142743251324261732143213210)) = box17156_13_gram16_run0 := by decide +kernel

private def box17156_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram16_run0.bind (run row17156Orientation.signs 9 0xa182a17282a1a281a2718251852151b75187))).map Grid.toRows)
private def box17156_13_gram16_run32 : Option (Grid 12) := box17156_13_gram16_run32Rows.map Grid.ofRows
private theorem box17156_13_gram16_run32_eq : (box17156_13_gram16_run0.bind (run row17156Orientation.signs 9 0xa182a17282a1a281a2718251852151b75187)) = box17156_13_gram16_run32 := by decide +kernel

private theorem box17156_13_gram16_run : box17156_13_gram14_right.bind (run row17156Orientation.signs 41 0xa182a17282a1a281a2718251852151b7518782b57164b7838273a142b732b13287a1a27174217321b3a8b2a47164ba43b743b243a342a142a271742173214321716471625142743251324261732143213210) = box17156_13_gram16_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0xa182a17282a1a281a2718251852151b7518782b57164b7838273a142b732b13287a1a27174217321b3a8b2a47164ba43b743b243a342a142a271742173214321716471625142743251324261732143213210 box17156_13_gram16_run0_eq (box17156_13_gram16_run32_eq)

def box17156_13_gram16 : Tree 12 := .close 41 0xa182a17282a1a281a2718251852151b7518782b57164b7838273a142b732b13287a1a27174217321b3a8b2a47164ba43b743b243a342a142a271742173214321716471625142743251324261732143213210
private theorem box17156_13_gram16_checked : box17156_13_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram16_run (by decide +kernel)

def box17156_13_gram14 : Tree 12 := .split 3 0x716294619160 1 2 (33861105253011) box17156_13_gram15 box17156_13_gram16
private theorem box17156_13_gram14_checked : box17156_13_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram14_run box17156_13_gram14_left_eq box17156_13_gram14_right_eq box17156_13_gram15_checked box17156_13_gram16_checked

private def box17156_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram13_right.bind (run row17156Orientation.signs 1 0x9461))).map Grid.toRows)
private def box17156_13_gram17_run0 : Option (Grid 12) := box17156_13_gram17_run0Rows.map Grid.ofRows
private theorem box17156_13_gram17_run0_eq : (box17156_13_gram13_right.bind (run row17156Orientation.signs 1 0x9461)) = box17156_13_gram17_run0 := by decide +kernel

private theorem box17156_13_gram17_run : box17156_13_gram13_right.bind (run row17156Orientation.signs 1 0x9461) = box17156_13_gram17_run0 :=
  box17156_13_gram17_run0_eq

private def box17156_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram17_run0 0 0 1 2 (33861105253011) false).map Grid.toRows)
private def box17156_13_gram17_left : Option (Grid 12) := box17156_13_gram17_leftRows.map Grid.ofRows
private theorem box17156_13_gram17_left_eq : splitChild? row17156Orientation.signs box17156_13_gram17_run0 0 0 1 2 (33861105253011) false = box17156_13_gram17_left := by decide +kernel

private def box17156_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram17_run0 0 0 1 2 (33861105253011) true).map Grid.toRows)
private def box17156_13_gram17_right : Option (Grid 12) := box17156_13_gram17_rightRows.map Grid.ofRows
private theorem box17156_13_gram17_right_eq : splitChild? row17156Orientation.signs box17156_13_gram17_run0 0 0 1 2 (33861105253011) true = box17156_13_gram17_right := by decide +kernel

private def box17156_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram17_left.bind (run row17156Orientation.signs 32 0x218782b5b2a4ba63a6726372a34287a1a6718571a271872175217321b3a8519782b4b2a47364ba4391727162a3426342a142a271923174214321a2767164b243914374927162a642514242619231432182103210))).map Grid.toRows)
private def box17156_13_gram18_run0 : Option (Grid 12) := box17156_13_gram18_run0Rows.map Grid.ofRows
private theorem box17156_13_gram18_run0_eq : (box17156_13_gram17_left.bind (run row17156Orientation.signs 32 0x218782b5b2a4ba63a6726372a34287a1a6718571a271872175217321b3a8519782b4b2a47364ba4391727162a3426342a142a271923174214321a2767164b243914374927162a642514242619231432182103210)) = box17156_13_gram18_run0 := by decide +kernel

private def box17156_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram18_run0.bind (run row17156Orientation.signs 10 0x218782b5b2a4ba63a6726372a34287a1a6718571))).map Grid.toRows)
private def box17156_13_gram18_run32 : Option (Grid 12) := box17156_13_gram18_run32Rows.map Grid.ofRows
private theorem box17156_13_gram18_run32_eq : (box17156_13_gram18_run0.bind (run row17156Orientation.signs 10 0x218782b5b2a4ba63a6726372a34287a1a6718571)) = box17156_13_gram18_run32 := by decide +kernel

private theorem box17156_13_gram18_run : box17156_13_gram17_left.bind (run row17156Orientation.signs 42 0x218782b5b2a4ba63a6726372a34287a1a6718571a271872175217321b3a8519782b4b2a47364ba4391727162a3426342a142a271923174214321a2767164b243914374927162a642514242619231432182103210) = box17156_13_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 10 0x218782b5b2a4ba63a6726372a34287a1a6718571a271872175217321b3a8519782b4b2a47364ba4391727162a3426342a142a271923174214321a2767164b243914374927162a642514242619231432182103210 box17156_13_gram18_run0_eq (box17156_13_gram18_run32_eq)

def box17156_13_gram18 : Tree 12 := .close 42 0x218782b5b2a4ba63a6726372a34287a1a6718571a271872175217321b3a8519782b4b2a47364ba4391727162a3426342a142a271923174214321a2767164b243914374927162a642514242619231432182103210
private theorem box17156_13_gram18_checked : box17156_13_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram18_run (by decide +kernel)

private def box17156_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram17_right.bind (run row17156Orientation.signs 32 0x21b551b4b1a4a164b283ba82a672b13282a1a281a27182718721b3a8b1a682b5b2a4a164a672a14287a18571a271ba61a6727162a342a142b132a2717164b24374327362716251425132426143213210))).map Grid.toRows)
private def box17156_13_gram19_run0 : Option (Grid 12) := box17156_13_gram19_run0Rows.map Grid.ofRows
private theorem box17156_13_gram19_run0_eq : (box17156_13_gram17_right.bind (run row17156Orientation.signs 32 0x21b551b4b1a4a164b283ba82a672b13282a1a281a27182718721b3a8b1a682b5b2a4a164a672a14287a18571a271ba61a6727162a342a142b132a2717164b24374327362716251425132426143213210)) = box17156_13_gram19_run0 := by decide +kernel

private def box17156_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram19_run0.bind (run row17156Orientation.signs 8 0x21b551b4b1a4a164b283ba82a672b132))).map Grid.toRows)
private def box17156_13_gram19_run32 : Option (Grid 12) := box17156_13_gram19_run32Rows.map Grid.ofRows
private theorem box17156_13_gram19_run32_eq : (box17156_13_gram19_run0.bind (run row17156Orientation.signs 8 0x21b551b4b1a4a164b283ba82a672b132)) = box17156_13_gram19_run32 := by decide +kernel

private theorem box17156_13_gram19_run : box17156_13_gram17_right.bind (run row17156Orientation.signs 40 0x21b551b4b1a4a164b283ba82a672b13282a1a281a27182718721b3a8b1a682b5b2a4a164a672a14287a18571a271ba61a6727162a342a142b132a2717164b24374327362716251425132426143213210) = box17156_13_gram19_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0x21b551b4b1a4a164b283ba82a672b13282a1a281a27182718721b3a8b1a682b5b2a4a164a672a14287a18571a271ba61a6727162a342a142b132a2717164b24374327362716251425132426143213210 box17156_13_gram19_run0_eq (box17156_13_gram19_run32_eq)

def box17156_13_gram19 : Tree 12 := .close 40 0x21b551b4b1a4a164b283ba82a672b13282a1a281a27182718721b3a8b1a682b5b2a4a164a672a14287a18571a271ba61a6727162a342a142b132a2717164b24374327362716251425132426143213210
private theorem box17156_13_gram19_checked : box17156_13_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram19_run (by decide +kernel)

def box17156_13_gram17 : Tree 12 := .split 1 0x9461 1 2 (33861105253011) box17156_13_gram18 box17156_13_gram19
private theorem box17156_13_gram17_checked : box17156_13_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram17_run box17156_13_gram17_left_eq box17156_13_gram17_right_eq box17156_13_gram18_checked box17156_13_gram19_checked

def box17156_13_gram13 : Tree 12 := .split 6 0x914394607352432140213210 1 6 (-153561165931353) box17156_13_gram14 box17156_13_gram17
private theorem box17156_13_gram13_checked : box17156_13_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram13_run box17156_13_gram13_left_eq box17156_13_gram13_right_eq box17156_13_gram14_checked box17156_13_gram17_checked

private def box17156_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram12_right.bind (run row17156Orientation.signs 8 0x74327321b24371625142513243213210))).map Grid.toRows)
private def box17156_13_gram20_run0 : Option (Grid 12) := box17156_13_gram20_run0Rows.map Grid.ofRows
private theorem box17156_13_gram20_run0_eq : (box17156_13_gram12_right.bind (run row17156Orientation.signs 8 0x74327321b24371625142513243213210)) = box17156_13_gram20_run0 := by decide +kernel

private theorem box17156_13_gram20_run : box17156_13_gram12_right.bind (run row17156Orientation.signs 8 0x74327321b24371625142513243213210) = box17156_13_gram20_run0 :=
  box17156_13_gram20_run0_eq

private def box17156_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram20_run0 0 0 1 6 (-153561165931353) false).map Grid.toRows)
private def box17156_13_gram20_left : Option (Grid 12) := box17156_13_gram20_leftRows.map Grid.ofRows
private theorem box17156_13_gram20_left_eq : splitChild? row17156Orientation.signs box17156_13_gram20_run0 0 0 1 6 (-153561165931353) false = box17156_13_gram20_left := by decide +kernel

private def box17156_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram20_run0 0 0 1 6 (-153561165931353) true).map Grid.toRows)
private def box17156_13_gram20_right : Option (Grid 12) := box17156_13_gram20_rightRows.map Grid.ofRows
private theorem box17156_13_gram20_right_eq : splitChild? row17156Orientation.signs box17156_13_gram20_run0 0 0 1 6 (-153561165931353) true = box17156_13_gram20_right := by decide +kernel

private def box17156_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram20_left.bind (run row17156Orientation.signs 25 0x21a882b5a1b4b152ba32b1328571a3215187b2a4ba3287a1a271b3a87164ba43a342a142a27174217164b243716274324261))).map Grid.toRows)
private def box17156_13_gram21_run0 : Option (Grid 12) := box17156_13_gram21_run0Rows.map Grid.ofRows
private theorem box17156_13_gram21_run0_eq : (box17156_13_gram20_left.bind (run row17156Orientation.signs 25 0x21a882b5a1b4b152ba32b1328571a3215187b2a4ba3287a1a271b3a87164ba43a342a142a27174217164b243716274324261)) = box17156_13_gram21_run0 := by decide +kernel

private theorem box17156_13_gram21_run : box17156_13_gram20_left.bind (run row17156Orientation.signs 25 0x21a882b5a1b4b152ba32b1328571a3215187b2a4ba3287a1a271b3a87164ba43a342a142a27174217164b243716274324261) = box17156_13_gram21_run0 :=
  box17156_13_gram21_run0_eq

def box17156_13_gram21 : Tree 12 := .close 25 0x21a882b5a1b4b152ba32b1328571a3215187b2a4ba3287a1a271b3a87164ba43a342a142a27174217164b243716274324261
private theorem box17156_13_gram21_checked : box17156_13_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram21_run (by decide +kernel)

private def box17156_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram20_right.bind (run row17156Orientation.signs 32 0xb6a3ba6363a2a382a672a281a27182b5b2a46372a142ba328571a2717321b3a8a16471648273ba43a672a342a14287a1a2717421732173647164742171646341))).map Grid.toRows)
private def box17156_13_gram22_run0 : Option (Grid 12) := box17156_13_gram22_run0Rows.map Grid.ofRows
private theorem box17156_13_gram22_run0_eq : (box17156_13_gram20_right.bind (run row17156Orientation.signs 32 0xb6a3ba6363a2a382a672a281a27182b5b2a46372a142ba328571a2717321b3a8a16471648273ba43a672a342a14287a1a2717421732173647164742171646341)) = box17156_13_gram22_run0 := by decide +kernel

private theorem box17156_13_gram22_run : box17156_13_gram20_right.bind (run row17156Orientation.signs 32 0xb6a3ba6363a2a382a672a281a27182b5b2a46372a142ba328571a2717321b3a8a16471648273ba43a672a342a14287a1a2717421732173647164742171646341) = box17156_13_gram22_run0 :=
  box17156_13_gram22_run0_eq

def box17156_13_gram22 : Tree 12 := .close 32 0xb6a3ba6363a2a382a672a281a27182b5b2a46372a142ba328571a2717321b3a8a16471648273ba43a672a342a14287a1a2717421732173647164742171646341
private theorem box17156_13_gram22_checked : box17156_13_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram22_run (by decide +kernel)

def box17156_13_gram20 : Tree 12 := .split 8 0x74327321b24371625142513243213210 1 6 (-153561165931353) box17156_13_gram21 box17156_13_gram22
private theorem box17156_13_gram20_checked : box17156_13_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram20_run box17156_13_gram20_left_eq box17156_13_gram20_right_eq box17156_13_gram21_checked box17156_13_gram22_checked

def box17156_13_gram12 : Tree 12 := .split 0 0x0 1 2 (40039918403695) box17156_13_gram13 box17156_13_gram20
private theorem box17156_13_gram12_checked : box17156_13_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram12_run box17156_13_gram12_left_eq box17156_13_gram12_right_eq box17156_13_gram13_checked box17156_13_gram20_checked

private def box17156_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram11_right.bind (run row17156Orientation.signs 1 0xb164))).map Grid.toRows)
private def box17156_13_gram23_run0 : Option (Grid 12) := box17156_13_gram23_run0Rows.map Grid.ofRows
private theorem box17156_13_gram23_run0_eq : (box17156_13_gram11_right.bind (run row17156Orientation.signs 1 0xb164)) = box17156_13_gram23_run0 := by decide +kernel

private theorem box17156_13_gram23_run : box17156_13_gram11_right.bind (run row17156Orientation.signs 1 0xb164) = box17156_13_gram23_run0 :=
  box17156_13_gram23_run0_eq

private def box17156_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram23_run0 0 0 1 2 (40039918403695) false).map Grid.toRows)
private def box17156_13_gram23_left : Option (Grid 12) := box17156_13_gram23_leftRows.map Grid.ofRows
private theorem box17156_13_gram23_left_eq : splitChild? row17156Orientation.signs box17156_13_gram23_run0 0 0 1 2 (40039918403695) false = box17156_13_gram23_left := by decide +kernel

private def box17156_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram23_run0 0 0 1 2 (40039918403695) true).map Grid.toRows)
private def box17156_13_gram23_right : Option (Grid 12) := box17156_13_gram23_rightRows.map Grid.ofRows
private theorem box17156_13_gram23_right_eq : splitChild? row17156Orientation.signs box17156_13_gram23_run0 0 0 1 2 (40039918403695) true = box17156_13_gram23_right := by decide +kernel

private def box17156_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram23_left.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_13_gram24_run0 : Option (Grid 12) := box17156_13_gram24_run0Rows.map Grid.ofRows
private theorem box17156_13_gram24_run0_eq : (box17156_13_gram23_left.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_13_gram24_run0 := by decide +kernel

private theorem box17156_13_gram24_run : box17156_13_gram23_left.bind (run row17156Orientation.signs 2 0x43213210) = box17156_13_gram24_run0 :=
  box17156_13_gram24_run0_eq

private def box17156_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram24_run0 0 0 1 6 (-131401637969665) false).map Grid.toRows)
private def box17156_13_gram24_left : Option (Grid 12) := box17156_13_gram24_leftRows.map Grid.ofRows
private theorem box17156_13_gram24_left_eq : splitChild? row17156Orientation.signs box17156_13_gram24_run0 0 0 1 6 (-131401637969665) false = box17156_13_gram24_left := by decide +kernel

private def box17156_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram24_run0 0 0 1 6 (-131401637969665) true).map Grid.toRows)
private def box17156_13_gram24_right : Option (Grid 12) := box17156_13_gram24_rightRows.map Grid.ofRows
private theorem box17156_13_gram24_right_eq : splitChild? row17156Orientation.signs box17156_13_gram24_run0 0 0 1 6 (-131401637969665) true = box17156_13_gram24_right := by decide +kernel

private def box17156_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram24_left.bind (run row17156Orientation.signs 32 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a2767164a672a642ba61a32174a6a276a672a642a276a672a642a276a672a6429231a2769143a672a6429460a276b243a672a64243214021a2767462a64251424261))).map Grid.toRows)
private def box17156_13_gram25_run0 : Option (Grid 12) := box17156_13_gram25_run0Rows.map Grid.ofRows
private theorem box17156_13_gram25_run0_eq : (box17156_13_gram24_left.bind (run row17156Orientation.signs 32 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a2767164a672a642ba61a32174a6a276a672a642a276a672a642a276a672a6429231a2769143a672a6429460a276b243a672a64243214021a2767462a64251424261)) = box17156_13_gram25_run0 := by decide +kernel

private def box17156_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram25_run0.bind (run row17156Orientation.signs 25 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a276))).map Grid.toRows)
private def box17156_13_gram25_run32 : Option (Grid 12) := box17156_13_gram25_run32Rows.map Grid.ofRows
private theorem box17156_13_gram25_run32_eq : (box17156_13_gram25_run0.bind (run row17156Orientation.signs 25 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a276)) = box17156_13_gram25_run32 := by decide +kernel

private theorem box17156_13_gram25_run : box17156_13_gram24_left.bind (run row17156Orientation.signs 57 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a2767164a672a642ba61a32174a6a276a672a642a276a672a642a276a672a6429231a2769143a672a6429460a276b243a672a64243214021a2767462a64251424261) = box17156_13_gram25_run32 :=
  run_from_eq row17156Orientation.signs 32 25 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a2767164a672a642ba61a32174a6a276a672a642a276a672a642a276a672a6429231a2769143a672a6429460a276b243a672a64243214021a2767462a64251424261 box17156_13_gram25_run0_eq (box17156_13_gram25_run32_eq)

def box17156_13_gram25 : Tree 12 := .close 57 0xa672a2818271a261a62182a7a27682b5b2a4a164a672a14287a1a6718571a271ba615197b143a67291727162a142b3a8a2767164a672a642ba61a32174a6a276a672a642a276a672a642a276a672a6429231a2769143a672a6429460a276b243a672a64243214021a2767462a64251424261
private theorem box17156_13_gram25_checked : box17156_13_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram25_run (by decide +kernel)

private def box17156_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram24_right.bind (run row17156Orientation.signs 6 0x316263424261326163416321))).map Grid.toRows)
private def box17156_13_gram26_run0 : Option (Grid 12) := box17156_13_gram26_run0Rows.map Grid.ofRows
private theorem box17156_13_gram26_run0_eq : (box17156_13_gram24_right.bind (run row17156Orientation.signs 6 0x316263424261326163416321)) = box17156_13_gram26_run0 := by decide +kernel

private theorem box17156_13_gram26_run : box17156_13_gram24_right.bind (run row17156Orientation.signs 6 0x316263424261326163416321) = box17156_13_gram26_run0 :=
  box17156_13_gram26_run0_eq

def box17156_13_gram26 : Tree 12 := .close 6 0x316263424261326163416321
private theorem box17156_13_gram26_checked : box17156_13_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram26_run (by decide +kernel)

def box17156_13_gram24 : Tree 12 := .split 2 0x43213210 1 6 (-131401637969665) box17156_13_gram25 box17156_13_gram26
private theorem box17156_13_gram24_checked : box17156_13_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram24_run box17156_13_gram24_left_eq box17156_13_gram24_right_eq box17156_13_gram25_checked box17156_13_gram26_checked

private def box17156_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram23_right.bind (run row17156Orientation.signs 5 0x71647432736243213210))).map Grid.toRows)
private def box17156_13_gram27_run0 : Option (Grid 12) := box17156_13_gram27_run0Rows.map Grid.ofRows
private theorem box17156_13_gram27_run0_eq : (box17156_13_gram23_right.bind (run row17156Orientation.signs 5 0x71647432736243213210)) = box17156_13_gram27_run0 := by decide +kernel

private theorem box17156_13_gram27_run : box17156_13_gram23_right.bind (run row17156Orientation.signs 5 0x71647432736243213210) = box17156_13_gram27_run0 :=
  box17156_13_gram27_run0_eq

private def box17156_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram27_run0 0 0 1 6 (-131401637969665) false).map Grid.toRows)
private def box17156_13_gram27_left : Option (Grid 12) := box17156_13_gram27_leftRows.map Grid.ofRows
private theorem box17156_13_gram27_left_eq : splitChild? row17156Orientation.signs box17156_13_gram27_run0 0 0 1 6 (-131401637969665) false = box17156_13_gram27_left := by decide +kernel

private def box17156_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram27_run0 0 0 1 6 (-131401637969665) true).map Grid.toRows)
private def box17156_13_gram27_right : Option (Grid 12) := box17156_13_gram27_rightRows.map Grid.ofRows
private theorem box17156_13_gram27_right_eq : splitChild? row17156Orientation.signs box17156_13_gram27_run0 0 0 1 6 (-131401637969665) true = box17156_13_gram27_right := by decide +kernel

private def box17156_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram27_left.bind (run row17156Orientation.signs 31 0x82b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a47164ba43b243a672a642a3427432a2714321a2767164716274324261a641))).map Grid.toRows)
private def box17156_13_gram28_run0 : Option (Grid 12) := box17156_13_gram28_run0Rows.map Grid.ofRows
private theorem box17156_13_gram28_run0_eq : (box17156_13_gram27_left.bind (run row17156Orientation.signs 31 0x82b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a47164ba43b243a672a642a3427432a2714321a2767164716274324261a641)) = box17156_13_gram28_run0 := by decide +kernel

private theorem box17156_13_gram28_run : box17156_13_gram27_left.bind (run row17156Orientation.signs 31 0x82b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a47164ba43b243a672a642a3427432a2714321a2767164716274324261a641) = box17156_13_gram28_run0 :=
  box17156_13_gram28_run0_eq

private def box17156_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram28_run0 0 0 1 2 (46218731554379) false).map Grid.toRows)
private def box17156_13_gram28_left : Option (Grid 12) := box17156_13_gram28_leftRows.map Grid.ofRows
private theorem box17156_13_gram28_left_eq : splitChild? row17156Orientation.signs box17156_13_gram28_run0 0 0 1 2 (46218731554379) false = box17156_13_gram28_left := by decide +kernel

private def box17156_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram28_run0 0 0 1 2 (46218731554379) true).map Grid.toRows)
private def box17156_13_gram28_right : Option (Grid 12) := box17156_13_gram28_rightRows.map Grid.ofRows
private theorem box17156_13_gram28_right_eq : splitChild? row17156Orientation.signs box17156_13_gram28_run0 0 0 1 2 (46218731554379) true = box17156_13_gram28_right := by decide +kernel

private def box17156_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram28_left.bind (run row17156Orientation.signs 14 0x21a882b5b2a4a142a27185217162a1425142513282a1a27142618210))).map Grid.toRows)
private def box17156_13_gram29_run0 : Option (Grid 12) := box17156_13_gram29_run0Rows.map Grid.ofRows
private theorem box17156_13_gram29_run0_eq : (box17156_13_gram28_left.bind (run row17156Orientation.signs 14 0x21a882b5b2a4a142a27185217162a1425142513282a1a27142618210)) = box17156_13_gram29_run0 := by decide +kernel

private theorem box17156_13_gram29_run : box17156_13_gram28_left.bind (run row17156Orientation.signs 14 0x21a882b5b2a4a142a27185217162a1425142513282a1a27142618210) = box17156_13_gram29_run0 :=
  box17156_13_gram29_run0_eq

def box17156_13_gram29 : Tree 12 := .close 14 0x21a882b5b2a4a142a27185217162a1425142513282a1a27142618210
private theorem box17156_13_gram29_checked : box17156_13_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram29_run (by decide +kernel)

private def box17156_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram28_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a342ba32a2718521b243716282a14321716482b3514274325132426182103210))).map Grid.toRows)
private def box17156_13_gram30_run0 : Option (Grid 12) := box17156_13_gram30_run0Rows.map Grid.ofRows
private theorem box17156_13_gram30_run0_eq : (box17156_13_gram28_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a342ba32a2718521b243716282a14321716482b3514274325132426182103210)) = box17156_13_gram30_run0 := by decide +kernel

private theorem box17156_13_gram30_run : box17156_13_gram28_right.bind (run row17156Orientation.signs 19 0x32a882b5b2a4a342ba32a2718521b243716282a14321716482b3514274325132426182103210) = box17156_13_gram30_run0 :=
  box17156_13_gram30_run0_eq

def box17156_13_gram30 : Tree 12 := .close 19 0x32a882b5b2a4a342ba32a2718521b243716282a14321716482b3514274325132426182103210
private theorem box17156_13_gram30_checked : box17156_13_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram30_run (by decide +kernel)

def box17156_13_gram28 : Tree 12 := .split 31 0x82b3b3a8b2a4ba61b132b2a4ba61b132b2a4ba61b132b2a4ba61b132a321b2a47164ba43b243a672a642a3427432a2714321a2767164716274324261a641 1 2 (46218731554379) box17156_13_gram29 box17156_13_gram30
private theorem box17156_13_gram28_checked : box17156_13_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram28_run box17156_13_gram28_left_eq box17156_13_gram28_right_eq box17156_13_gram29_checked box17156_13_gram30_checked

private def box17156_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram27_right.bind (run row17156Orientation.signs 5 0x62a7a621a671a2717162))).map Grid.toRows)
private def box17156_13_gram31_run0 : Option (Grid 12) := box17156_13_gram31_run0Rows.map Grid.ofRows
private theorem box17156_13_gram31_run0_eq : (box17156_13_gram27_right.bind (run row17156Orientation.signs 5 0x62a7a621a671a2717162)) = box17156_13_gram31_run0 := by decide +kernel

private theorem box17156_13_gram31_run : box17156_13_gram27_right.bind (run row17156Orientation.signs 5 0x62a7a621a671a2717162) = box17156_13_gram31_run0 :=
  box17156_13_gram31_run0_eq

def box17156_13_gram31 : Tree 12 := .close 5 0x62a7a621a671a2717162
private theorem box17156_13_gram31_checked : box17156_13_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram31_run (by decide +kernel)

def box17156_13_gram27 : Tree 12 := .split 5 0x71647432736243213210 1 6 (-131401637969665) box17156_13_gram28 box17156_13_gram31
private theorem box17156_13_gram27_checked : box17156_13_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram27_run box17156_13_gram27_left_eq box17156_13_gram27_right_eq box17156_13_gram28_checked box17156_13_gram31_checked

def box17156_13_gram23 : Tree 12 := .split 1 0xb164 1 2 (40039918403695) box17156_13_gram24 box17156_13_gram27
private theorem box17156_13_gram23_checked : box17156_13_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram23_run box17156_13_gram23_left_eq box17156_13_gram23_right_eq box17156_13_gram24_checked box17156_13_gram27_checked

def box17156_13_gram11 : Tree 12 := .split 0 0x0 1 6 (-142481401950509) box17156_13_gram12 box17156_13_gram23
theorem box17156_13_gram11_checked : box17156_13_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram11_run box17156_13_gram11_left_eq box17156_13_gram11_right_eq box17156_13_gram12_checked box17156_13_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
