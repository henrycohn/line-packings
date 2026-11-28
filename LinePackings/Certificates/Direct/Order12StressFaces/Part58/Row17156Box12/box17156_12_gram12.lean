module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box12.Bounds

/-! # Gram checks for row 17156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_12_gram12_run : box17156_12_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram2_right

private def box17156_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram2_right 0 0 1 2 (51857285928527) false).map Grid.toRows)
private def box17156_12_gram12_left : Option (Grid 12) := box17156_12_gram12_leftRows.map Grid.ofRows
private theorem box17156_12_gram12_left_eq : splitChild? row17156Orientation.signs box17156_12_gram2_right 0 0 1 2 (51857285928527) false = box17156_12_gram12_left := by decide +kernel

private def box17156_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram2_right 0 0 1 2 (51857285928527) true).map Grid.toRows)
private def box17156_12_gram12_right : Option (Grid 12) := box17156_12_gram12_rightRows.map Grid.ofRows
private theorem box17156_12_gram12_right_eq : splitChild? row17156Orientation.signs box17156_12_gram2_right 0 0 1 2 (51857285928527) true = box17156_12_gram12_right := by decide +kernel

private theorem box17156_12_gram13_run : box17156_12_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram12_left

private def box17156_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram12_left 0 0 1 6 (-141863825270063) false).map Grid.toRows)
private def box17156_12_gram13_left : Option (Grid 12) := box17156_12_gram13_leftRows.map Grid.ofRows
private theorem box17156_12_gram13_left_eq : splitChild? row17156Orientation.signs box17156_12_gram12_left 0 0 1 6 (-141863825270063) false = box17156_12_gram13_left := by decide +kernel

private def box17156_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram12_left 0 0 1 6 (-141863825270063) true).map Grid.toRows)
private def box17156_12_gram13_right : Option (Grid 12) := box17156_12_gram13_rightRows.map Grid.ofRows
private theorem box17156_12_gram13_right_eq : splitChild? row17156Orientation.signs box17156_12_gram12_left 0 0 1 6 (-141863825270063) true = box17156_12_gram13_right := by decide +kernel

private theorem box17156_12_gram14_run : box17156_12_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram13_left

private def box17156_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram13_left 0 0 1 2 (39222723706492) false).map Grid.toRows)
private def box17156_12_gram14_left : Option (Grid 12) := box17156_12_gram14_leftRows.map Grid.ofRows
private theorem box17156_12_gram14_left_eq : splitChild? row17156Orientation.signs box17156_12_gram13_left 0 0 1 2 (39222723706492) false = box17156_12_gram14_left := by decide +kernel

private def box17156_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram13_left 0 0 1 2 (39222723706492) true).map Grid.toRows)
private def box17156_12_gram14_right : Option (Grid 12) := box17156_12_gram14_rightRows.map Grid.ofRows
private theorem box17156_12_gram14_right_eq : splitChild? row17156Orientation.signs box17156_12_gram13_left 0 0 1 2 (39222723706492) true = box17156_12_gram14_right := by decide +kernel

private def box17156_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210))).map Grid.toRows)
private def box17156_12_gram15_run0 : Option (Grid 12) := box17156_12_gram15_run0Rows.map Grid.ofRows
private theorem box17156_12_gram15_run0_eq : (box17156_12_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210)) = box17156_12_gram15_run0 := by decide +kernel

private theorem box17156_12_gram15_run : box17156_12_gram14_left.bind (run row17156Orientation.signs 6 0x914394607162432140213210) = box17156_12_gram15_run0 :=
  box17156_12_gram15_run0_eq

private def box17156_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram15_run0 0 0 1 6 (-152984946046493) false).map Grid.toRows)
private def box17156_12_gram15_left : Option (Grid 12) := box17156_12_gram15_leftRows.map Grid.ofRows
private theorem box17156_12_gram15_left_eq : splitChild? row17156Orientation.signs box17156_12_gram15_run0 0 0 1 6 (-152984946046493) false = box17156_12_gram15_left := by decide +kernel

private def box17156_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram15_run0 0 0 1 6 (-152984946046493) true).map Grid.toRows)
private def box17156_12_gram15_right : Option (Grid 12) := box17156_12_gram15_rightRows.map Grid.ofRows
private theorem box17156_12_gram15_right_eq : splitChild? row17156Orientation.signs box17156_12_gram15_run0 0 0 1 6 (-152984946046493) true = box17156_12_gram15_right := by decide +kernel

private def box17156_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram15_left.bind (run row17156Orientation.signs 3 0x946191647162))).map Grid.toRows)
private def box17156_12_gram16_run0 : Option (Grid 12) := box17156_12_gram16_run0Rows.map Grid.ofRows
private theorem box17156_12_gram16_run0_eq : (box17156_12_gram15_left.bind (run row17156Orientation.signs 3 0x946191647162)) = box17156_12_gram16_run0 := by decide +kernel

private theorem box17156_12_gram16_run : box17156_12_gram15_left.bind (run row17156Orientation.signs 3 0x946191647162) = box17156_12_gram16_run0 :=
  box17156_12_gram16_run0_eq

private def box17156_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram16_run0 0 0 1 2 (32905442595475) false).map Grid.toRows)
private def box17156_12_gram16_left : Option (Grid 12) := box17156_12_gram16_leftRows.map Grid.ofRows
private theorem box17156_12_gram16_left_eq : splitChild? row17156Orientation.signs box17156_12_gram16_run0 0 0 1 2 (32905442595475) false = box17156_12_gram16_left := by decide +kernel

private def box17156_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram16_run0 0 0 1 2 (32905442595475) true).map Grid.toRows)
private def box17156_12_gram16_right : Option (Grid 12) := box17156_12_gram16_rightRows.map Grid.ofRows
private theorem box17156_12_gram16_right_eq : splitChild? row17156Orientation.signs box17156_12_gram16_run0 0 0 1 2 (32905442595475) true = box17156_12_gram16_right := by decide +kernel

private def box17156_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a2717164742174a6a672a271716474927162923182103210))).map Grid.toRows)
private def box17156_12_gram17_run0 : Option (Grid 12) := box17156_12_gram17_run0Rows.map Grid.ofRows
private theorem box17156_12_gram17_run0_eq : (box17156_12_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a2717164742174a6a672a271716474927162923182103210)) = box17156_12_gram17_run0 := by decide +kernel

private theorem box17156_12_gram17_run : box17156_12_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a2717164742174a6a672a271716474927162923182103210) = box17156_12_gram17_run0 :=
  box17156_12_gram17_run0_eq

def box17156_12_gram17 : Tree 12 := .close 17 0xa172a28182a7a14287a1a2717164742174a6a672a271716474927162923182103210
private theorem box17156_12_gram17_checked : box17156_12_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram17_run (by decide +kernel)

private def box17156_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram16_right.bind (run row17156Orientation.signs 32 0xa182a17282a1a2818251852151b75187b1a6b7838273a672a142b732b13287a1a2717321b3a8b2a47164ba43b743b243a342a142a271742173217164716273525142743251327321432182103210))).map Grid.toRows)
private def box17156_12_gram18_run0 : Option (Grid 12) := box17156_12_gram18_run0Rows.map Grid.ofRows
private theorem box17156_12_gram18_run0_eq : (box17156_12_gram16_right.bind (run row17156Orientation.signs 32 0xa182a17282a1a2818251852151b75187b1a6b7838273a672a142b732b13287a1a2717321b3a8b2a47164ba43b743b243a342a142a271742173217164716273525142743251327321432182103210)) = box17156_12_gram18_run0 := by decide +kernel

private def box17156_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram18_run0.bind (run row17156Orientation.signs 7 0xa182a17282a1a2818251852151b7))).map Grid.toRows)
private def box17156_12_gram18_run32 : Option (Grid 12) := box17156_12_gram18_run32Rows.map Grid.ofRows
private theorem box17156_12_gram18_run32_eq : (box17156_12_gram18_run0.bind (run row17156Orientation.signs 7 0xa182a17282a1a2818251852151b7)) = box17156_12_gram18_run32 := by decide +kernel

private theorem box17156_12_gram18_run : box17156_12_gram16_right.bind (run row17156Orientation.signs 39 0xa182a17282a1a2818251852151b75187b1a6b7838273a672a142b732b13287a1a2717321b3a8b2a47164ba43b743b243a342a142a271742173217164716273525142743251327321432182103210) = box17156_12_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0xa182a17282a1a2818251852151b75187b1a6b7838273a672a142b732b13287a1a2717321b3a8b2a47164ba43b743b243a342a142a271742173217164716273525142743251327321432182103210 box17156_12_gram18_run0_eq (box17156_12_gram18_run32_eq)

def box17156_12_gram18 : Tree 12 := .close 39 0xa182a17282a1a2818251852151b75187b1a6b7838273a672a142b732b13287a1a2717321b3a8b2a47164ba43b743b243a342a142a271742173217164716273525142743251327321432182103210
private theorem box17156_12_gram18_checked : box17156_12_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram18_run (by decide +kernel)

def box17156_12_gram16 : Tree 12 := .split 3 0x946191647162 1 2 (32905442595475) box17156_12_gram17 box17156_12_gram18
private theorem box17156_12_gram16_checked : box17156_12_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram16_run box17156_12_gram16_left_eq box17156_12_gram16_right_eq box17156_12_gram17_checked box17156_12_gram18_checked

private def box17156_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram15_right.bind (run row17156Orientation.signs 3 0x716474969461))).map Grid.toRows)
private def box17156_12_gram19_run0 : Option (Grid 12) := box17156_12_gram19_run0Rows.map Grid.ofRows
private theorem box17156_12_gram19_run0_eq : (box17156_12_gram15_right.bind (run row17156Orientation.signs 3 0x716474969461)) = box17156_12_gram19_run0 := by decide +kernel

private theorem box17156_12_gram19_run : box17156_12_gram15_right.bind (run row17156Orientation.signs 3 0x716474969461) = box17156_12_gram19_run0 :=
  box17156_12_gram19_run0_eq

private def box17156_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram19_run0 0 0 1 2 (32905442595475) false).map Grid.toRows)
private def box17156_12_gram19_left : Option (Grid 12) := box17156_12_gram19_leftRows.map Grid.ofRows
private theorem box17156_12_gram19_left_eq : splitChild? row17156Orientation.signs box17156_12_gram19_run0 0 0 1 2 (32905442595475) false = box17156_12_gram19_left := by decide +kernel

private def box17156_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram19_run0 0 0 1 2 (32905442595475) true).map Grid.toRows)
private def box17156_12_gram19_right : Option (Grid 12) := box17156_12_gram19_rightRows.map Grid.ofRows
private theorem box17156_12_gram19_right_eq : splitChild? row17156Orientation.signs box17156_12_gram19_run0 0 0 1 2 (32905442595475) true = box17156_12_gram19_right := by decide +kernel

private def box17156_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram19_left.bind (run row17156Orientation.signs 17 0x21a882a782b5b2a4ba43b243a342a14287a18571a271716251425132426143213210))).map Grid.toRows)
private def box17156_12_gram20_run0 : Option (Grid 12) := box17156_12_gram20_run0Rows.map Grid.ofRows
private theorem box17156_12_gram20_run0_eq : (box17156_12_gram19_left.bind (run row17156Orientation.signs 17 0x21a882a782b5b2a4ba43b243a342a14287a18571a271716251425132426143213210)) = box17156_12_gram20_run0 := by decide +kernel

private theorem box17156_12_gram20_run : box17156_12_gram19_left.bind (run row17156Orientation.signs 17 0x21a882a782b5b2a4ba43b243a342a14287a18571a271716251425132426143213210) = box17156_12_gram20_run0 :=
  box17156_12_gram20_run0_eq

def box17156_12_gram20 : Tree 12 := .close 17 0x21a882a782b5b2a4ba43b243a342a14287a18571a271716251425132426143213210
private theorem box17156_12_gram20_checked : box17156_12_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram20_run (by decide +kernel)

private def box17156_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram19_right.bind (run row17156Orientation.signs 32 0xb285b25454b3b28382a18571a271b3a882737162a342a142ba3287a1a271b3a873647164ba43b243a342a1427432a2716341a276716473627162a6425342514274325432513242617321432182103210))).map Grid.toRows)
private def box17156_12_gram21_run0 : Option (Grid 12) := box17156_12_gram21_run0Rows.map Grid.ofRows
private theorem box17156_12_gram21_run0_eq : (box17156_12_gram19_right.bind (run row17156Orientation.signs 32 0xb285b25454b3b28382a18571a271b3a882737162a342a142ba3287a1a271b3a873647164ba43b243a342a1427432a2716341a276716473627162a6425342514274325432513242617321432182103210)) = box17156_12_gram21_run0 := by decide +kernel

private def box17156_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram21_run0.bind (run row17156Orientation.signs 8 0xb285b25454b3b28382a18571a271b3a8))).map Grid.toRows)
private def box17156_12_gram21_run32 : Option (Grid 12) := box17156_12_gram21_run32Rows.map Grid.ofRows
private theorem box17156_12_gram21_run32_eq : (box17156_12_gram21_run0.bind (run row17156Orientation.signs 8 0xb285b25454b3b28382a18571a271b3a8)) = box17156_12_gram21_run32 := by decide +kernel

private theorem box17156_12_gram21_run : box17156_12_gram19_right.bind (run row17156Orientation.signs 40 0xb285b25454b3b28382a18571a271b3a882737162a342a142ba3287a1a271b3a873647164ba43b243a342a1427432a2716341a276716473627162a6425342514274325432513242617321432182103210) = box17156_12_gram21_run32 :=
  run_from_eq row17156Orientation.signs 32 8 0xb285b25454b3b28382a18571a271b3a882737162a342a142ba3287a1a271b3a873647164ba43b243a342a1427432a2716341a276716473627162a6425342514274325432513242617321432182103210 box17156_12_gram21_run0_eq (box17156_12_gram21_run32_eq)

def box17156_12_gram21 : Tree 12 := .close 40 0xb285b25454b3b28382a18571a271b3a882737162a342a142ba3287a1a271b3a873647164ba43b243a342a1427432a2716341a276716473627162a6425342514274325432513242617321432182103210
private theorem box17156_12_gram21_checked : box17156_12_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram21_run (by decide +kernel)

def box17156_12_gram19 : Tree 12 := .split 3 0x716474969461 1 2 (32905442595475) box17156_12_gram20 box17156_12_gram21
private theorem box17156_12_gram19_checked : box17156_12_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram19_run box17156_12_gram19_left_eq box17156_12_gram19_right_eq box17156_12_gram20_checked box17156_12_gram21_checked

def box17156_12_gram15 : Tree 12 := .split 6 0x914394607162432140213210 1 6 (-152984946046493) box17156_12_gram16 box17156_12_gram19
private theorem box17156_12_gram15_checked : box17156_12_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram15_run box17156_12_gram15_left_eq box17156_12_gram15_right_eq box17156_12_gram16_checked box17156_12_gram19_checked

private def box17156_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram14_right.bind (run row17156Orientation.signs 13 0x743273217164743273219460b243914371625142513243213210))).map Grid.toRows)
private def box17156_12_gram22_run0 : Option (Grid 12) := box17156_12_gram22_run0Rows.map Grid.ofRows
private theorem box17156_12_gram22_run0_eq : (box17156_12_gram14_right.bind (run row17156Orientation.signs 13 0x743273217164743273219460b243914371625142513243213210)) = box17156_12_gram22_run0 := by decide +kernel

private theorem box17156_12_gram22_run : box17156_12_gram14_right.bind (run row17156Orientation.signs 13 0x743273217164743273219460b243914371625142513243213210) = box17156_12_gram22_run0 :=
  box17156_12_gram22_run0_eq

private def box17156_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram22_run0 0 0 1 6 (-152984946046493) false).map Grid.toRows)
private def box17156_12_gram22_left : Option (Grid 12) := box17156_12_gram22_leftRows.map Grid.ofRows
private theorem box17156_12_gram22_left_eq : splitChild? row17156Orientation.signs box17156_12_gram22_run0 0 0 1 6 (-152984946046493) false = box17156_12_gram22_left := by decide +kernel

private def box17156_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram22_run0 0 0 1 6 (-152984946046493) true).map Grid.toRows)
private def box17156_12_gram22_right : Option (Grid 12) := box17156_12_gram22_rightRows.map Grid.ofRows
private theorem box17156_12_gram22_right_eq : splitChild? row17156Orientation.signs box17156_12_gram22_run0 0 0 1 6 (-152984946046493) true = box17156_12_gram22_right := by decide +kernel

private def box17156_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram22_left.bind (run row17156Orientation.signs 31 0x21a882b5a1b4b25454b3b152ba32b13285715321b3a85187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a271732171647162743254324261))).map Grid.toRows)
private def box17156_12_gram23_run0 : Option (Grid 12) := box17156_12_gram23_run0Rows.map Grid.ofRows
private theorem box17156_12_gram23_run0_eq : (box17156_12_gram22_left.bind (run row17156Orientation.signs 31 0x21a882b5a1b4b25454b3b152ba32b13285715321b3a85187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a271732171647162743254324261)) = box17156_12_gram23_run0 := by decide +kernel

private theorem box17156_12_gram23_run : box17156_12_gram22_left.bind (run row17156Orientation.signs 31 0x21a882b5a1b4b25454b3b152ba32b13285715321b3a85187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a271732171647162743254324261) = box17156_12_gram23_run0 :=
  box17156_12_gram23_run0_eq

def box17156_12_gram23 : Tree 12 := .close 31 0x21a882b5a1b4b25454b3b152ba32b13285715321b3a85187b2a47164ba3287a1a2717421a321b3a87164ba43a3427432a271732171647162743254324261
private theorem box17156_12_gram23_checked : box17156_12_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram23_run (by decide +kernel)

private def box17156_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram22_right.bind (run row17156Orientation.signs 32 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a2819871a271a3217321432132a882b5b2a4a142ba3287a18571a271a321b3a8a16471648273ba43a672a342a14287a1a27174217321736471647421716494616341))).map Grid.toRows)
private def box17156_12_gram24_run0 : Option (Grid 12) := box17156_12_gram24_run0Rows.map Grid.ofRows
private theorem box17156_12_gram24_run0_eq : (box17156_12_gram22_right.bind (run row17156Orientation.signs 32 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a2819871a271a3217321432132a882b5b2a4a142ba3287a18571a271a321b3a8a16471648273ba43a672a342a14287a1a27174217321736471647421716494616341)) = box17156_12_gram24_run0 := by decide +kernel

private def box17156_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram24_run0.bind (run row17156Orientation.signs 16 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a281))).map Grid.toRows)
private def box17156_12_gram24_run32 : Option (Grid 12) := box17156_12_gram24_run32Rows.map Grid.ofRows
private theorem box17156_12_gram24_run32_eq : (box17156_12_gram24_run0.bind (run row17156Orientation.signs 16 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a281)) = box17156_12_gram24_run32 := by decide +kernel

private theorem box17156_12_gram24_run : box17156_12_gram22_right.bind (run row17156Orientation.signs 48 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a2819871a271a3217321432132a882b5b2a4a142ba3287a18571a271a321b3a8a16471648273ba43a672a342a14287a1a27174217321736471647421716494616341) = box17156_12_gram24_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a2819871a271a3217321432132a882b5b2a4a142ba3287a18571a271a321b3a8a16471648273ba43a672a342a14287a1a27174217321736471647421716494616341 box17156_12_gram24_run0_eq (box17156_12_gram24_run32_eq)

def box17156_12_gram24 : Tree 12 := .close 48 0x9183986391639843914386b284a263a243a281a2a382a6728672637282a1a2819871a271a3217321432132a882b5b2a4a142ba3287a18571a271a321b3a8a16471648273ba43a672a342a14287a1a27174217321736471647421716494616341
private theorem box17156_12_gram24_checked : box17156_12_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram24_run (by decide +kernel)

def box17156_12_gram22 : Tree 12 := .split 13 0x743273217164743273219460b243914371625142513243213210 1 6 (-152984946046493) box17156_12_gram23 box17156_12_gram24
private theorem box17156_12_gram22_checked : box17156_12_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram22_run box17156_12_gram22_left_eq box17156_12_gram22_right_eq box17156_12_gram23_checked box17156_12_gram24_checked

def box17156_12_gram14 : Tree 12 := .split 0 0x0 1 2 (39222723706492) box17156_12_gram15 box17156_12_gram22
private theorem box17156_12_gram14_checked : box17156_12_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram14_run box17156_12_gram14_left_eq box17156_12_gram14_right_eq box17156_12_gram15_checked box17156_12_gram22_checked

private def box17156_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram13_right.bind (run row17156Orientation.signs 1 0xb164))).map Grid.toRows)
private def box17156_12_gram25_run0 : Option (Grid 12) := box17156_12_gram25_run0Rows.map Grid.ofRows
private theorem box17156_12_gram25_run0_eq : (box17156_12_gram13_right.bind (run row17156Orientation.signs 1 0xb164)) = box17156_12_gram25_run0 := by decide +kernel

private theorem box17156_12_gram25_run : box17156_12_gram13_right.bind (run row17156Orientation.signs 1 0xb164) = box17156_12_gram25_run0 :=
  box17156_12_gram25_run0_eq

private def box17156_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram25_run0 0 0 1 2 (39222723706492) false).map Grid.toRows)
private def box17156_12_gram25_left : Option (Grid 12) := box17156_12_gram25_leftRows.map Grid.ofRows
private theorem box17156_12_gram25_left_eq : splitChild? row17156Orientation.signs box17156_12_gram25_run0 0 0 1 2 (39222723706492) false = box17156_12_gram25_left := by decide +kernel

private def box17156_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram25_run0 0 0 1 2 (39222723706492) true).map Grid.toRows)
private def box17156_12_gram25_right : Option (Grid 12) := box17156_12_gram25_rightRows.map Grid.ofRows
private theorem box17156_12_gram25_right_eq : splitChild? row17156Orientation.signs box17156_12_gram25_run0 0 0 1 2 (39222723706492) true = box17156_12_gram25_right := by decide +kernel

private def box17156_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram25_left.bind (run row17156Orientation.signs 4 0x9460432140213210))).map Grid.toRows)
private def box17156_12_gram26_run0 : Option (Grid 12) := box17156_12_gram26_run0Rows.map Grid.ofRows
private theorem box17156_12_gram26_run0_eq : (box17156_12_gram25_left.bind (run row17156Orientation.signs 4 0x9460432140213210)) = box17156_12_gram26_run0 := by decide +kernel

private theorem box17156_12_gram26_run : box17156_12_gram25_left.bind (run row17156Orientation.signs 4 0x9460432140213210) = box17156_12_gram26_run0 :=
  box17156_12_gram26_run0_eq

private def box17156_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram26_run0 0 0 1 6 (-130742704493634) false).map Grid.toRows)
private def box17156_12_gram26_left : Option (Grid 12) := box17156_12_gram26_leftRows.map Grid.ofRows
private theorem box17156_12_gram26_left_eq : splitChild? row17156Orientation.signs box17156_12_gram26_run0 0 0 1 6 (-130742704493634) false = box17156_12_gram26_left := by decide +kernel

private def box17156_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram26_run0 0 0 1 6 (-130742704493634) true).map Grid.toRows)
private def box17156_12_gram26_right : Option (Grid 12) := box17156_12_gram26_rightRows.map Grid.ofRows
private theorem box17156_12_gram26_right_eq : splitChild? row17156Orientation.signs box17156_12_gram26_run0 0 0 1 6 (-130742704493634) true = box17156_12_gram26_right := by decide +kernel

private def box17156_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram26_left.bind (run row17156Orientation.signs 32 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571a271ba615197b143a67291727162a142b3a8a2767164a672a642a3217496a276ba43a672a64294619231a276b2439143a672a3214321a2767462a64251424261))).map Grid.toRows)
private def box17156_12_gram27_run0 : Option (Grid 12) := box17156_12_gram27_run0Rows.map Grid.ofRows
private theorem box17156_12_gram27_run0_eq : (box17156_12_gram26_left.bind (run row17156Orientation.signs 32 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571a271ba615197b143a67291727162a142b3a8a2767164a672a642a3217496a276ba43a672a64294619231a276b2439143a672a3214321a2767462a64251424261)) = box17156_12_gram27_run0 := by decide +kernel

private def box17156_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram27_run0.bind (run row17156Orientation.signs 13 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571))).map Grid.toRows)
private def box17156_12_gram27_run32 : Option (Grid 12) := box17156_12_gram27_run32Rows.map Grid.ofRows
private theorem box17156_12_gram27_run32_eq : (box17156_12_gram27_run0.bind (run row17156Orientation.signs 13 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571)) = box17156_12_gram27_run32 := by decide +kernel

private theorem box17156_12_gram27_run : box17156_12_gram26_left.bind (run row17156Orientation.signs 45 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571a271ba615197b143a67291727162a142b3a8a2767164a672a642a3217496a276ba43a672a64294619231a276b2439143a672a3214321a2767462a64251424261) = box17156_12_gram27_run32 :=
  run_from_eq row17156Orientation.signs 32 13 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571a271ba615197b143a67291727162a142b3a8a2767164a672a642a3217496a276ba43a672a64294619231a276b2439143a672a3214321a2767462a64251424261 box17156_12_gram27_run0_eq (box17156_12_gram27_run32_eq)

def box17156_12_gram27 : Tree 12 := .close 45 0xa672a2818271a2618721a62182b582b4b2a4a672a14287a18571a271ba615197b143a67291727162a142b3a8a2767164a672a642a3217496a276ba43a672a64294619231a276b2439143a672a3214321a2767462a64251424261
private theorem box17156_12_gram27_checked : box17156_12_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram27_run (by decide +kernel)

private def box17156_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram26_right.bind (run row17156Orientation.signs 5 0x63424261326163416321))).map Grid.toRows)
private def box17156_12_gram28_run0 : Option (Grid 12) := box17156_12_gram28_run0Rows.map Grid.ofRows
private theorem box17156_12_gram28_run0_eq : (box17156_12_gram26_right.bind (run row17156Orientation.signs 5 0x63424261326163416321)) = box17156_12_gram28_run0 := by decide +kernel

private theorem box17156_12_gram28_run : box17156_12_gram26_right.bind (run row17156Orientation.signs 5 0x63424261326163416321) = box17156_12_gram28_run0 :=
  box17156_12_gram28_run0_eq

def box17156_12_gram28 : Tree 12 := .close 5 0x63424261326163416321
private theorem box17156_12_gram28_checked : box17156_12_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram28_run (by decide +kernel)

def box17156_12_gram26 : Tree 12 := .split 4 0x9460432140213210 1 6 (-130742704493634) box17156_12_gram27 box17156_12_gram28
private theorem box17156_12_gram26_checked : box17156_12_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram26_run box17156_12_gram26_left_eq box17156_12_gram26_right_eq box17156_12_gram27_checked box17156_12_gram28_checked

private def box17156_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram25_right.bind (run row17156Orientation.signs 11 0x736471647432b132b243736251326341432182103210))).map Grid.toRows)
private def box17156_12_gram29_run0 : Option (Grid 12) := box17156_12_gram29_run0Rows.map Grid.ofRows
private theorem box17156_12_gram29_run0_eq : (box17156_12_gram25_right.bind (run row17156Orientation.signs 11 0x736471647432b132b243736251326341432182103210)) = box17156_12_gram29_run0 := by decide +kernel

private theorem box17156_12_gram29_run : box17156_12_gram25_right.bind (run row17156Orientation.signs 11 0x736471647432b132b243736251326341432182103210) = box17156_12_gram29_run0 :=
  box17156_12_gram29_run0_eq

private def box17156_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram29_run0 0 0 1 6 (-130742704493634) false).map Grid.toRows)
private def box17156_12_gram29_left : Option (Grid 12) := box17156_12_gram29_leftRows.map Grid.ofRows
private theorem box17156_12_gram29_left_eq : splitChild? row17156Orientation.signs box17156_12_gram29_run0 0 0 1 6 (-130742704493634) false = box17156_12_gram29_left := by decide +kernel

private def box17156_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram29_run0 0 0 1 6 (-130742704493634) true).map Grid.toRows)
private def box17156_12_gram29_right : Option (Grid 12) := box17156_12_gram29_rightRows.map Grid.ofRows
private theorem box17156_12_gram29_right_eq : splitChild? row17156Orientation.signs box17156_12_gram29_run0 0 0 1 6 (-130742704493634) true = box17156_12_gram29_right := by decide +kernel

private def box17156_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram29_left.bind (run row17156Orientation.signs 28 0x82b5852182a182b3b132b3a8b2a4ba61b132a321b2a4a672a271ba617164b243a672a6427432a27163414321a2767164716251424261a641))).map Grid.toRows)
private def box17156_12_gram30_run0 : Option (Grid 12) := box17156_12_gram30_run0Rows.map Grid.ofRows
private theorem box17156_12_gram30_run0_eq : (box17156_12_gram29_left.bind (run row17156Orientation.signs 28 0x82b5852182a182b3b132b3a8b2a4ba61b132a321b2a4a672a271ba617164b243a672a6427432a27163414321a2767164716251424261a641)) = box17156_12_gram30_run0 := by decide +kernel

private theorem box17156_12_gram30_run : box17156_12_gram29_left.bind (run row17156Orientation.signs 28 0x82b5852182a182b3b132b3a8b2a4ba61b132a321b2a4a672a271ba617164b243a672a6427432a27163414321a2767164716251424261a641) = box17156_12_gram30_run0 :=
  box17156_12_gram30_run0_eq

private def box17156_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram30_run0 0 0 1 2 (45540004817509) false).map Grid.toRows)
private def box17156_12_gram30_left : Option (Grid 12) := box17156_12_gram30_leftRows.map Grid.ofRows
private theorem box17156_12_gram30_left_eq : splitChild? row17156Orientation.signs box17156_12_gram30_run0 0 0 1 2 (45540004817509) false = box17156_12_gram30_left := by decide +kernel

private def box17156_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram30_run0 0 0 1 2 (45540004817509) true).map Grid.toRows)
private def box17156_12_gram30_right : Option (Grid 12) := box17156_12_gram30_rightRows.map Grid.ofRows
private theorem box17156_12_gram30_right_eq : splitChild? row17156Orientation.signs box17156_12_gram30_run0 0 0 1 2 (45540004817509) true = box17156_12_gram30_right := by decide +kernel

private def box17156_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram30_left.bind (run row17156Orientation.signs 15 0xa172a142a281a27182b5b2a4b2637162a142a271ba614261852163213210))).map Grid.toRows)
private def box17156_12_gram31_run0 : Option (Grid 12) := box17156_12_gram31_run0Rows.map Grid.ofRows
private theorem box17156_12_gram31_run0_eq : (box17156_12_gram30_left.bind (run row17156Orientation.signs 15 0xa172a142a281a27182b5b2a4b2637162a142a271ba614261852163213210)) = box17156_12_gram31_run0 := by decide +kernel

private theorem box17156_12_gram31_run : box17156_12_gram30_left.bind (run row17156Orientation.signs 15 0xa172a142a281a27182b5b2a4b2637162a142a271ba614261852163213210) = box17156_12_gram31_run0 :=
  box17156_12_gram31_run0_eq

def box17156_12_gram31 : Tree 12 := .close 15 0xa172a142a281a27182b5b2a4b2637162a142a271ba614261852163213210
private theorem box17156_12_gram31_checked : box17156_12_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram31_run (by decide +kernel)

private def box17156_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram30_right.bind (run row17156Orientation.signs 32 0x8152813282a1a27151a7519782b5b2a47162a142ba32813282a1a271a521a5b882b5b2a471649163b243716251427432a271ba61426185217321632143213210))).map Grid.toRows)
private def box17156_12_gram32_run0 : Option (Grid 12) := box17156_12_gram32_run0Rows.map Grid.ofRows
private theorem box17156_12_gram32_run0_eq : (box17156_12_gram30_right.bind (run row17156Orientation.signs 32 0x8152813282a1a27151a7519782b5b2a47162a142ba32813282a1a271a521a5b882b5b2a471649163b243716251427432a271ba61426185217321632143213210)) = box17156_12_gram32_run0 := by decide +kernel

private theorem box17156_12_gram32_run : box17156_12_gram30_right.bind (run row17156Orientation.signs 32 0x8152813282a1a27151a7519782b5b2a47162a142ba32813282a1a271a521a5b882b5b2a471649163b243716251427432a271ba61426185217321632143213210) = box17156_12_gram32_run0 :=
  box17156_12_gram32_run0_eq

def box17156_12_gram32 : Tree 12 := .close 32 0x8152813282a1a27151a7519782b5b2a47162a142ba32813282a1a271a521a5b882b5b2a471649163b243716251427432a271ba61426185217321632143213210
private theorem box17156_12_gram32_checked : box17156_12_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram32_run (by decide +kernel)

def box17156_12_gram30 : Tree 12 := .split 28 0x82b5852182a182b3b132b3a8b2a4ba61b132a321b2a4a672a271ba617164b243a672a6427432a27163414321a2767164716251424261a641 1 2 (45540004817509) box17156_12_gram31 box17156_12_gram32
private theorem box17156_12_gram30_checked : box17156_12_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram30_run box17156_12_gram30_left_eq box17156_12_gram30_right_eq box17156_12_gram31_checked box17156_12_gram32_checked

private def box17156_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram29_right.bind (run row17156Orientation.signs 32 0x82b5b2a4b25454b35342ba3282a18571a2717120b3a851978273ba6342639163ba43a672a342a142703287a1a671a271b321a32163214321a276b16473627162a64251425432426132616341))).map Grid.toRows)
private def box17156_12_gram33_run0 : Option (Grid 12) := box17156_12_gram33_run0Rows.map Grid.ofRows
private theorem box17156_12_gram33_run0_eq : (box17156_12_gram29_right.bind (run row17156Orientation.signs 32 0x82b5b2a4b25454b35342ba3282a18571a2717120b3a851978273ba6342639163ba43a672a342a142703287a1a671a271b321a32163214321a276b16473627162a64251425432426132616341)) = box17156_12_gram33_run0 := by decide +kernel

private def box17156_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram33_run0.bind (run row17156Orientation.signs 6 0x82b5b2a4b25454b35342ba32))).map Grid.toRows)
private def box17156_12_gram33_run32 : Option (Grid 12) := box17156_12_gram33_run32Rows.map Grid.ofRows
private theorem box17156_12_gram33_run32_eq : (box17156_12_gram33_run0.bind (run row17156Orientation.signs 6 0x82b5b2a4b25454b35342ba32)) = box17156_12_gram33_run32 := by decide +kernel

private theorem box17156_12_gram33_run : box17156_12_gram29_right.bind (run row17156Orientation.signs 38 0x82b5b2a4b25454b35342ba3282a18571a2717120b3a851978273ba6342639163ba43a672a342a142703287a1a671a271b321a32163214321a276b16473627162a64251425432426132616341) = box17156_12_gram33_run32 :=
  run_from_eq row17156Orientation.signs 32 6 0x82b5b2a4b25454b35342ba3282a18571a2717120b3a851978273ba6342639163ba43a672a342a142703287a1a671a271b321a32163214321a276b16473627162a64251425432426132616341 box17156_12_gram33_run0_eq (box17156_12_gram33_run32_eq)

def box17156_12_gram33 : Tree 12 := .close 38 0x82b5b2a4b25454b35342ba3282a18571a2717120b3a851978273ba6342639163ba43a672a342a142703287a1a671a271b321a32163214321a276b16473627162a64251425432426132616341
private theorem box17156_12_gram33_checked : box17156_12_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram33_run (by decide +kernel)

def box17156_12_gram29 : Tree 12 := .split 11 0x736471647432b132b243736251326341432182103210 1 6 (-130742704493634) box17156_12_gram30 box17156_12_gram33
private theorem box17156_12_gram29_checked : box17156_12_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram29_run box17156_12_gram29_left_eq box17156_12_gram29_right_eq box17156_12_gram30_checked box17156_12_gram33_checked

def box17156_12_gram25 : Tree 12 := .split 1 0xb164 1 2 (39222723706492) box17156_12_gram26 box17156_12_gram29
private theorem box17156_12_gram25_checked : box17156_12_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram25_run box17156_12_gram25_left_eq box17156_12_gram25_right_eq box17156_12_gram26_checked box17156_12_gram29_checked

def box17156_12_gram13 : Tree 12 := .split 0 0x0 1 6 (-141863825270063) box17156_12_gram14 box17156_12_gram25
private theorem box17156_12_gram13_checked : box17156_12_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram13_run box17156_12_gram13_left_eq box17156_12_gram13_right_eq box17156_12_gram14_checked box17156_12_gram25_checked

private def box17156_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram12_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_12_gram34_run0 : Option (Grid 12) := box17156_12_gram34_run0Rows.map Grid.ofRows
private theorem box17156_12_gram34_run0_eq : (box17156_12_gram12_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_12_gram34_run0 := by decide +kernel

private theorem box17156_12_gram34_run : box17156_12_gram12_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_12_gram34_run0 :=
  box17156_12_gram34_run0_eq

private def box17156_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram34_run0 0 0 1 6 (-141863825270063) false).map Grid.toRows)
private def box17156_12_gram34_left : Option (Grid 12) := box17156_12_gram34_leftRows.map Grid.ofRows
private theorem box17156_12_gram34_left_eq : splitChild? row17156Orientation.signs box17156_12_gram34_run0 0 0 1 6 (-141863825270063) false = box17156_12_gram34_left := by decide +kernel

private def box17156_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram34_run0 0 0 1 6 (-141863825270063) true).map Grid.toRows)
private def box17156_12_gram34_right : Option (Grid 12) := box17156_12_gram34_rightRows.map Grid.ofRows
private theorem box17156_12_gram34_right_eq : splitChild? row17156Orientation.signs box17156_12_gram34_run0 0 0 1 6 (-141863825270063) true = box17156_12_gram34_right := by decide +kernel

private def box17156_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram34_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_12_gram35_run0 : Option (Grid 12) := box17156_12_gram35_run0Rows.map Grid.ofRows
private theorem box17156_12_gram35_run0_eq : (box17156_12_gram34_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_12_gram35_run0 := by decide +kernel

private theorem box17156_12_gram35_run : box17156_12_gram34_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_12_gram35_run0 :=
  box17156_12_gram35_run0_eq

private def box17156_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram35_run0 0 0 1 2 (64491848150561) false).map Grid.toRows)
private def box17156_12_gram35_left : Option (Grid 12) := box17156_12_gram35_leftRows.map Grid.ofRows
private theorem box17156_12_gram35_left_eq : splitChild? row17156Orientation.signs box17156_12_gram35_run0 0 0 1 2 (64491848150561) false = box17156_12_gram35_left := by decide +kernel

private def box17156_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram35_run0 0 0 1 2 (64491848150561) true).map Grid.toRows)
private def box17156_12_gram35_right : Option (Grid 12) := box17156_12_gram35_rightRows.map Grid.ofRows
private theorem box17156_12_gram35_right_eq : splitChild? row17156Orientation.signs box17156_12_gram35_run0 0 0 1 2 (64491848150561) true = box17156_12_gram35_right := by decide +kernel

private def box17156_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram35_left.bind (run row17156Orientation.signs 32 0x532153a851a7519751879164948384a243a2a382a18284328132a52185215321a5b8518782b5b2a4ba3298718571a2718271b3a882a7b2a47164ba43a34287a1a27174217164b243716274325132a321732143213210))).map Grid.toRows)
private def box17156_12_gram36_run0 : Option (Grid 12) := box17156_12_gram36_run0Rows.map Grid.ofRows
private theorem box17156_12_gram36_run0_eq : (box17156_12_gram35_left.bind (run row17156Orientation.signs 32 0x532153a851a7519751879164948384a243a2a382a18284328132a52185215321a5b8518782b5b2a4ba3298718571a2718271b3a882a7b2a47164ba43a34287a1a27174217164b243716274325132a321732143213210)) = box17156_12_gram36_run0 := by decide +kernel

private def box17156_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram36_run0.bind (run row17156Orientation.signs 11 0x532153a851a7519751879164948384a243a2a382a182))).map Grid.toRows)
private def box17156_12_gram36_run32 : Option (Grid 12) := box17156_12_gram36_run32Rows.map Grid.ofRows
private theorem box17156_12_gram36_run32_eq : (box17156_12_gram36_run0.bind (run row17156Orientation.signs 11 0x532153a851a7519751879164948384a243a2a382a182)) = box17156_12_gram36_run32 := by decide +kernel

private theorem box17156_12_gram36_run : box17156_12_gram35_left.bind (run row17156Orientation.signs 43 0x532153a851a7519751879164948384a243a2a382a18284328132a52185215321a5b8518782b5b2a4ba3298718571a2718271b3a882a7b2a47164ba43a34287a1a27174217164b243716274325132a321732143213210) = box17156_12_gram36_run32 :=
  run_from_eq row17156Orientation.signs 32 11 0x532153a851a7519751879164948384a243a2a382a18284328132a52185215321a5b8518782b5b2a4ba3298718571a2718271b3a882a7b2a47164ba43a34287a1a27174217164b243716274325132a321732143213210 box17156_12_gram36_run0_eq (box17156_12_gram36_run32_eq)

def box17156_12_gram36 : Tree 12 := .close 43 0x532153a851a7519751879164948384a243a2a382a18284328132a52185215321a5b8518782b5b2a4ba3298718571a2718271b3a882a7b2a47164ba43a34287a1a27174217164b243716274325132a321732143213210
private theorem box17156_12_gram36_checked : box17156_12_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram36_run (by decide +kernel)

private def box17156_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram35_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_12_gram37_run0 : Option (Grid 12) := box17156_12_gram37_run0Rows.map Grid.ofRows
private theorem box17156_12_gram37_run0_eq : (box17156_12_gram35_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_12_gram37_run0 := by decide +kernel

private theorem box17156_12_gram37_run : box17156_12_gram35_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_12_gram37_run0 :=
  box17156_12_gram37_run0_eq

def box17156_12_gram37 : Tree 12 := .close 1 0x6021
private theorem box17156_12_gram37_checked : box17156_12_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram35_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram37_run (by decide +kernel)

def box17156_12_gram35 : Tree 12 := .split 1 0x7162 1 2 (64491848150561) box17156_12_gram36 box17156_12_gram37
private theorem box17156_12_gram35_checked : box17156_12_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram35_run box17156_12_gram35_left_eq box17156_12_gram35_right_eq box17156_12_gram36_checked box17156_12_gram37_checked

private theorem box17156_12_gram38_run : box17156_12_gram34_right.bind (run row17156Orientation.signs 0 0x0) = box17156_12_gram34_right :=
  run_from_zero row17156Orientation.signs 0 box17156_12_gram34_right

private def box17156_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram34_right 0 0 1 2 (64491848150561) false).map Grid.toRows)
private def box17156_12_gram38_left : Option (Grid 12) := box17156_12_gram38_leftRows.map Grid.ofRows
private theorem box17156_12_gram38_left_eq : splitChild? row17156Orientation.signs box17156_12_gram34_right 0 0 1 2 (64491848150561) false = box17156_12_gram38_left := by decide +kernel

private def box17156_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram34_right 0 0 1 2 (64491848150561) true).map Grid.toRows)
private def box17156_12_gram38_right : Option (Grid 12) := box17156_12_gram38_rightRows.map Grid.ofRows
private theorem box17156_12_gram38_right_eq : splitChild? row17156Orientation.signs box17156_12_gram34_right 0 0 1 2 (64491848150561) true = box17156_12_gram38_right := by decide +kernel

private def box17156_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram38_left.bind (run row17156Orientation.signs 6 0xb24391435132432173203210))).map Grid.toRows)
private def box17156_12_gram39_run0 : Option (Grid 12) := box17156_12_gram39_run0Rows.map Grid.ofRows
private theorem box17156_12_gram39_run0_eq : (box17156_12_gram38_left.bind (run row17156Orientation.signs 6 0xb24391435132432173203210)) = box17156_12_gram39_run0 := by decide +kernel

private theorem box17156_12_gram39_run : box17156_12_gram38_left.bind (run row17156Orientation.signs 6 0xb24391435132432173203210) = box17156_12_gram39_run0 :=
  box17156_12_gram39_run0_eq

private def box17156_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram39_run0 0 0 1 6 (-130742704493634) false).map Grid.toRows)
private def box17156_12_gram39_left : Option (Grid 12) := box17156_12_gram39_leftRows.map Grid.ofRows
private theorem box17156_12_gram39_left_eq : splitChild? row17156Orientation.signs box17156_12_gram39_run0 0 0 1 6 (-130742704493634) false = box17156_12_gram39_left := by decide +kernel

private def box17156_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram39_run0 0 0 1 6 (-130742704493634) true).map Grid.toRows)
private def box17156_12_gram39_right : Option (Grid 12) := box17156_12_gram39_rightRows.map Grid.ofRows
private theorem box17156_12_gram39_right_eq : splitChild? row17156Orientation.signs box17156_12_gram39_run0 0 0 1 6 (-130742704493634) true = box17156_12_gram39_right := by decide +kernel

private def box17156_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram39_left.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571a271b2a4716487a1a271ba617421a164716482b3a672a642b132a2717421b3a8b2a47164ba617421a321b02174a6b1a6a672a271716474327321a2767162a641))).map Grid.toRows)
private def box17156_12_gram40_run0 : Option (Grid 12) := box17156_12_gram40_run0Rows.map Grid.ofRows
private theorem box17156_12_gram40_run0_eq : (box17156_12_gram39_left.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571a271b2a4716487a1a271ba617421a164716482b3a672a642b132a2717421b3a8b2a47164ba617421a321b02174a6b1a6a672a271716474327321a2767162a641)) = box17156_12_gram40_run0 := by decide +kernel

private def box17156_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram40_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571))).map Grid.toRows)
private def box17156_12_gram40_run32 : Option (Grid 12) := box17156_12_gram40_run32Rows.map Grid.ofRows
private theorem box17156_12_gram40_run32_eq : (box17156_12_gram40_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571)) = box17156_12_gram40_run32 := by decide +kernel

private def box17156_12_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram40_run32.bind (run row17156Orientation.signs 21 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281))).map Grid.toRows)
private def box17156_12_gram40_run64 : Option (Grid 12) := box17156_12_gram40_run64Rows.map Grid.ofRows
private theorem box17156_12_gram40_run64_eq : (box17156_12_gram40_run32.bind (run row17156Orientation.signs 21 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281)) = box17156_12_gram40_run64 := by decide +kernel

private theorem box17156_12_gram40_run : box17156_12_gram39_left.bind (run row17156Orientation.signs 85 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571a271b2a4716487a1a271ba617421a164716482b3a672a642b132a2717421b3a8b2a47164ba617421a321b02174a6b1a6a672a271716474327321a2767162a641) = box17156_12_gram40_run64 :=
  run_from_eq row17156Orientation.signs 32 53 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571a271b2a4716487a1a271ba617421a164716482b3a672a642b132a2717421b3a8b2a47164ba617421a321b02174a6b1a6a672a271716474327321a2767162a641 box17156_12_gram40_run0_eq (run_from_eq row17156Orientation.signs 32 21 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571 box17156_12_gram40_run32_eq (box17156_12_gram40_run64_eq))

def box17156_12_gram40 : Tree 12 := .close 85 0xb6a363a2a382a672a281a271825163b951a7519791a6b975a164a98363a2a382a672a642813282a1a281a5b8b7a882b5b2a498b3813287a182a1a281a2718721a5218521b960a5b8b3a882b5b2a4ba84a164716484a2a382a6728432813285217421a32182b582a18571a271b2a4716487a1a271ba617421a164716482b3a672a642b132a2717421b3a8b2a47164ba617421a321b02174a6b1a6a672a271716474327321a2767162a641
private theorem box17156_12_gram40_checked : box17156_12_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram40_run (by decide +kernel)

private def box17156_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram39_right.bind (run row17156Orientation.signs 32 0xa672a281a271a62182b5a1b4b2a4a164a672b1328571a271ba61b1a6b2a4a164a67287a1a671a271ba61a67271627164a271742071207032736273647164b2437432634143214021a2764261a641))).map Grid.toRows)
private def box17156_12_gram41_run0 : Option (Grid 12) := box17156_12_gram41_run0Rows.map Grid.ofRows
private theorem box17156_12_gram41_run0_eq : (box17156_12_gram39_right.bind (run row17156Orientation.signs 32 0xa672a281a271a62182b5a1b4b2a4a164a672b1328571a271ba61b1a6b2a4a164a67287a1a671a271ba61a67271627164a271742071207032736273647164b2437432634143214021a2764261a641)) = box17156_12_gram41_run0 := by decide +kernel

private def box17156_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram41_run0.bind (run row17156Orientation.signs 7 0xa672a281a271a62182b5a1b4b2a4))).map Grid.toRows)
private def box17156_12_gram41_run32 : Option (Grid 12) := box17156_12_gram41_run32Rows.map Grid.ofRows
private theorem box17156_12_gram41_run32_eq : (box17156_12_gram41_run0.bind (run row17156Orientation.signs 7 0xa672a281a271a62182b5a1b4b2a4)) = box17156_12_gram41_run32 := by decide +kernel

private theorem box17156_12_gram41_run : box17156_12_gram39_right.bind (run row17156Orientation.signs 39 0xa672a281a271a62182b5a1b4b2a4a164a672b1328571a271ba61b1a6b2a4a164a67287a1a671a271ba61a67271627164a271742071207032736273647164b2437432634143214021a2764261a641) = box17156_12_gram41_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0xa672a281a271a62182b5a1b4b2a4a164a672b1328571a271ba61b1a6b2a4a164a67287a1a671a271ba61a67271627164a271742071207032736273647164b2437432634143214021a2764261a641 box17156_12_gram41_run0_eq (box17156_12_gram41_run32_eq)

def box17156_12_gram41 : Tree 12 := .close 39 0xa672a281a271a62182b5a1b4b2a4a164a672b1328571a271ba61b1a6b2a4a164a67287a1a671a271ba61a67271627164a271742071207032736273647164b2437432634143214021a2764261a641
private theorem box17156_12_gram41_checked : box17156_12_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram41_run (by decide +kernel)

def box17156_12_gram39 : Tree 12 := .split 6 0xb24391435132432173203210 1 6 (-130742704493634) box17156_12_gram40 box17156_12_gram41
private theorem box17156_12_gram39_checked : box17156_12_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box17156_12_gram39_run box17156_12_gram39_left_eq box17156_12_gram39_right_eq box17156_12_gram40_checked box17156_12_gram41_checked

private def box17156_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210))).map Grid.toRows)
private def box17156_12_gram42_run0 : Option (Grid 12) := box17156_12_gram42_run0Rows.map Grid.ofRows
private theorem box17156_12_gram42_run0_eq : (box17156_12_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210)) = box17156_12_gram42_run0 := by decide +kernel

private theorem box17156_12_gram42_run : box17156_12_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210) = box17156_12_gram42_run0 :=
  box17156_12_gram42_run0_eq

private def box17156_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram42_run0 0 0 1 6 (-130742704493634) false).map Grid.toRows)
private def box17156_12_gram42_left : Option (Grid 12) := box17156_12_gram42_leftRows.map Grid.ofRows
private theorem box17156_12_gram42_left_eq : splitChild? row17156Orientation.signs box17156_12_gram42_run0 0 0 1 6 (-130742704493634) false = box17156_12_gram42_left := by decide +kernel

private def box17156_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram42_run0 0 0 1 6 (-130742704493634) true).map Grid.toRows)
private def box17156_12_gram42_right : Option (Grid 12) := box17156_12_gram42_rightRows.map Grid.ofRows
private theorem box17156_12_gram42_right_eq : splitChild? row17156Orientation.signs box17156_12_gram42_run0 0 0 1 6 (-130742704493634) true = box17156_12_gram42_right := by decide +kernel

private def box17156_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram42_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32b1328571a2718271a321b3a85187b1a6b2a4a1648273a672a642ba3287a1a271a3217321b3a8a1647164ba4373a2a672a3427432a2717321a27671647162a641))).map Grid.toRows)
private def box17156_12_gram43_run0 : Option (Grid 12) := box17156_12_gram43_run0Rows.map Grid.ofRows
private theorem box17156_12_gram43_run0_eq : (box17156_12_gram42_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32b1328571a2718271a321b3a85187b1a6b2a4a1648273a672a642ba3287a1a271a3217321b3a8a1647164ba4373a2a672a3427432a2717321a27671647162a641)) = box17156_12_gram43_run0 := by decide +kernel

private def box17156_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram43_run0.bind (run row17156Orientation.signs 14 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32))).map Grid.toRows)
private def box17156_12_gram43_run32 : Option (Grid 12) := box17156_12_gram43_run32Rows.map Grid.ofRows
private theorem box17156_12_gram43_run32_eq : (box17156_12_gram43_run0.bind (run row17156Orientation.signs 14 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32)) = box17156_12_gram43_run32 := by decide +kernel

private theorem box17156_12_gram43_run : box17156_12_gram42_left.bind (run row17156Orientation.signs 46 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32b1328571a2718271a321b3a85187b1a6b2a4a1648273a672a642ba3287a1a271a3217321b3a8a1647164ba4373a2a672a3427432a2717321a27671647162a641) = box17156_12_gram43_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32b1328571a2718271a321b3a85187b1a6b2a4a1648273a672a642ba3287a1a271a3217321b3a8a1647164ba4373a2a672a3427432a2717321a27671647162a641 box17156_12_gram43_run0_eq (box17156_12_gram43_run32_eq)

def box17156_12_gram43 : Tree 12 := .close 46 0x312032a882b5b2a3b24343a2a3828521a321b3a882b5a1b4b2a4ba32b1328571a2718271a321b3a85187b1a6b2a4a1648273a672a642ba3287a1a271a3217321b3a8a1647164ba4373a2a672a3427432a2717321a27671647162a641
private theorem box17156_12_gram43_checked : box17156_12_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram43_run (by decide +kernel)

private def box17156_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram42_right.bind (run row17156Orientation.signs 4 0xa271a2767164a641))).map Grid.toRows)
private def box17156_12_gram44_run0 : Option (Grid 12) := box17156_12_gram44_run0Rows.map Grid.ofRows
private theorem box17156_12_gram44_run0_eq : (box17156_12_gram42_right.bind (run row17156Orientation.signs 4 0xa271a2767164a641)) = box17156_12_gram44_run0 := by decide +kernel

private theorem box17156_12_gram44_run : box17156_12_gram42_right.bind (run row17156Orientation.signs 4 0xa271a2767164a641) = box17156_12_gram44_run0 :=
  box17156_12_gram44_run0_eq

private def box17156_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram44_run0 0 0 1 2 (70809129261578) false).map Grid.toRows)
private def box17156_12_gram44_left : Option (Grid 12) := box17156_12_gram44_leftRows.map Grid.ofRows
private theorem box17156_12_gram44_left_eq : splitChild? row17156Orientation.signs box17156_12_gram44_run0 0 0 1 2 (70809129261578) false = box17156_12_gram44_left := by decide +kernel

private def box17156_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_12_gram44_run0 0 0 1 2 (70809129261578) true).map Grid.toRows)
private def box17156_12_gram44_right : Option (Grid 12) := box17156_12_gram44_rightRows.map Grid.ofRows
private theorem box17156_12_gram44_right_eq : splitChild? row17156Orientation.signs box17156_12_gram44_run0 0 0 1 2 (70809129261578) true = box17156_12_gram44_right := by decide +kernel

private def box17156_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram44_left.bind (run row17156Orientation.signs 32 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571a27174617120b3a8b1a6b2a4a1647164a672703287a1a271ba61742173217120b1a6a16471647064b243a6727432b132513273a1a271a3214321402173203210))).map Grid.toRows)
private def box17156_12_gram45_run0 : Option (Grid 12) := box17156_12_gram45_run0Rows.map Grid.ofRows
private theorem box17156_12_gram45_run0_eq : (box17156_12_gram44_left.bind (run row17156Orientation.signs 32 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571a27174617120b3a8b1a6b2a4a1647164a672703287a1a271ba61742173217120b1a6a16471647064b243a6727432b132513273a1a271a3214321402173203210)) = box17156_12_gram45_run0 := by decide +kernel

private def box17156_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram45_run0.bind (run row17156Orientation.signs 23 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571))).map Grid.toRows)
private def box17156_12_gram45_run32 : Option (Grid 12) := box17156_12_gram45_run32Rows.map Grid.ofRows
private theorem box17156_12_gram45_run32_eq : (box17156_12_gram45_run0.bind (run row17156Orientation.signs 23 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571)) = box17156_12_gram45_run32 := by decide +kernel

private theorem box17156_12_gram45_run : box17156_12_gram44_left.bind (run row17156Orientation.signs 55 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571a27174617120b3a8b1a6b2a4a1647164a672703287a1a271ba61742173217120b1a6a16471647064b243a6727432b132513273a1a271a3214321402173203210) = box17156_12_gram45_run32 :=
  run_from_eq row17156Orientation.signs 32 23 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571a27174617120b3a8b1a6b2a4a1647164a672703287a1a271ba61742173217120b1a6a16471647064b243a6727432b132513273a1a271a3214321402173203210 box17156_12_gram45_run0_eq (box17156_12_gram45_run32_eq)

def box17156_12_gram45 : Tree 12 := .close 55 0x82b5b2a482a4ba84b2a342a3a28384a243a2a382843282a1a271a32182b5a1b4b2a4a1647164a672ba32b1328571a27174617120b3a8b1a6b2a4a1647164a672703287a1a271ba61742173217120b1a6a16471647064b243a6727432b132513273a1a271a3214321402173203210
private theorem box17156_12_gram45_checked : box17156_12_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box17156_12_gram45_run (by decide +kernel)

private def box17156_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram44_right.bind (run row17156Orientation.signs 32 0x32a7a283a382738287a182a1a32182b5a1b4b2a4ba32b1328571a27173217120b3a8b1a6b2a4a164a672703287a1a271ba617120a16471647064b243a67273627432513273a16341a3214321402173203210))).map Grid.toRows)
private def box17156_12_gram46_run0 : Option (Grid 12) := box17156_12_gram46_run0Rows.map Grid.ofRows
private theorem box17156_12_gram46_run0_eq : (box17156_12_gram44_right.bind (run row17156Orientation.signs 32 0x32a7a283a382738287a182a1a32182b5a1b4b2a4ba32b1328571a27173217120b3a8b1a6b2a4a164a672703287a1a271ba617120a16471647064b243a67273627432513273a16341a3214321402173203210)) = box17156_12_gram46_run0 := by decide +kernel

private def box17156_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_12_gram46_run0.bind (run row17156Orientation.signs 9 0x32a7a283a382738287a182a1a32182b5a1b4))).map Grid.toRows)
private def box17156_12_gram46_run32 : Option (Grid 12) := box17156_12_gram46_run32Rows.map Grid.ofRows
private theorem box17156_12_gram46_run32_eq : (box17156_12_gram46_run0.bind (run row17156Orientation.signs 9 0x32a7a283a382738287a182a1a32182b5a1b4)) = box17156_12_gram46_run32 := by decide +kernel

private theorem box17156_12_gram46_run : box17156_12_gram44_right.bind (run row17156Orientation.signs 41 0x32a7a283a382738287a182a1a32182b5a1b4b2a4ba32b1328571a27173217120b3a8b1a6b2a4a164a672703287a1a271ba617120a16471647064b243a67273627432513273a16341a3214321402173203210) = box17156_12_gram46_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0x32a7a283a382738287a182a1a32182b5a1b4b2a4ba32b1328571a27173217120b3a8b1a6b2a4a164a672703287a1a271ba617120a16471647064b243a67273627432513273a16341a3214321402173203210 box17156_12_gram46_run0_eq (box17156_12_gram46_run32_eq)

def box17156_12_gram46 : Tree 12 := .close 41 0x32a7a283a382738287a182a1a32182b5a1b4b2a4ba32b1328571a27173217120b3a8b1a6b2a4a164a672703287a1a271ba617120a16471647064b243a67273627432513273a16341a3214321402173203210
private theorem box17156_12_gram46_checked : box17156_12_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box17156_12_gram46_run (by decide +kernel)

def box17156_12_gram44 : Tree 12 := .split 4 0xa271a2767164a641 1 2 (70809129261578) box17156_12_gram45 box17156_12_gram46
private theorem box17156_12_gram44_checked : box17156_12_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram44_run box17156_12_gram44_left_eq box17156_12_gram44_right_eq box17156_12_gram45_checked box17156_12_gram46_checked

def box17156_12_gram42 : Tree 12 := .split 7 0xb243716274325132432173203210 1 6 (-130742704493634) box17156_12_gram43 box17156_12_gram44
private theorem box17156_12_gram42_checked : box17156_12_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram42_run box17156_12_gram42_left_eq box17156_12_gram42_right_eq box17156_12_gram43_checked box17156_12_gram44_checked

def box17156_12_gram38 : Tree 12 := .split 0 0x0 1 2 (64491848150561) box17156_12_gram39 box17156_12_gram42
private theorem box17156_12_gram38_checked : box17156_12_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram38_run box17156_12_gram38_left_eq box17156_12_gram38_right_eq box17156_12_gram39_checked box17156_12_gram42_checked

def box17156_12_gram34 : Tree 12 := .split 1 0x5142 1 6 (-141863825270063) box17156_12_gram35 box17156_12_gram38
private theorem box17156_12_gram34_checked : box17156_12_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram34_run box17156_12_gram34_left_eq box17156_12_gram34_right_eq box17156_12_gram35_checked box17156_12_gram38_checked

def box17156_12_gram12 : Tree 12 := .split 0 0x0 1 2 (51857285928527) box17156_12_gram13 box17156_12_gram34
theorem box17156_12_gram12_checked : box17156_12_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_12_gram12_run box17156_12_gram12_left_eq box17156_12_gram12_right_eq box17156_12_gram13_checked box17156_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
