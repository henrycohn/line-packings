module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_24_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram13_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box19941_24_gram14_run0 : Option (Grid 12) := box19941_24_gram14_run0Rows.map Grid.ofRows
private theorem box19941_24_gram14_run0_eq : (box19941_24_gram13_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_24_gram14_run0 := by decide +kernel

private theorem box19941_24_gram14_run : box19941_24_gram13_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_24_gram14_run0 :=
  box19941_24_gram14_run0_eq

private def box19941_24_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram14_run0 0 0 1 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram14_left : Option (Grid 12) := box19941_24_gram14_leftRows.map Grid.ofRows
private theorem box19941_24_gram14_left_eq : splitChild? row19941Orientation.signs box19941_24_gram14_run0 0 0 1 11 (49315370295797) false = box19941_24_gram14_left := by decide +kernel

private def box19941_24_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram14_run0 0 0 1 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram14_right : Option (Grid 12) := box19941_24_gram14_rightRows.map Grid.ofRows
private theorem box19941_24_gram14_right_eq : splitChild? row19941Orientation.signs box19941_24_gram14_run0 0 0 1 11 (49315370295797) true = box19941_24_gram14_right := by decide +kernel

private def box19941_24_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram14_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_24_gram15_run0 : Option (Grid 12) := box19941_24_gram15_run0Rows.map Grid.ofRows
private theorem box19941_24_gram15_run0_eq : (box19941_24_gram14_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_24_gram15_run0 := by decide +kernel

private theorem box19941_24_gram15_run : box19941_24_gram14_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_24_gram15_run0 :=
  box19941_24_gram15_run0_eq

private def box19941_24_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram15_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram15_left : Option (Grid 12) := box19941_24_gram15_leftRows.map Grid.ofRows
private theorem box19941_24_gram15_left_eq : splitChild? row19941Orientation.signs box19941_24_gram15_run0 0 0 4 11 (49315370295797) false = box19941_24_gram15_left := by decide +kernel

private def box19941_24_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram15_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram15_right : Option (Grid 12) := box19941_24_gram15_rightRows.map Grid.ofRows
private theorem box19941_24_gram15_right_eq : splitChild? row19941Orientation.signs box19941_24_gram15_run0 0 0 4 11 (49315370295797) true = box19941_24_gram15_right := by decide +kernel

private theorem box19941_24_gram16_run : box19941_24_gram15_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram15_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram15_left

private def box19941_24_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram15_left 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram16_left : Option (Grid 12) := box19941_24_gram16_leftRows.map Grid.ofRows
private theorem box19941_24_gram16_left_eq : splitChild? row19941Orientation.signs box19941_24_gram15_left 0 0 1 11 (37951765890127) false = box19941_24_gram16_left := by decide +kernel

private def box19941_24_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram15_left 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram16_right : Option (Grid 12) := box19941_24_gram16_rightRows.map Grid.ofRows
private theorem box19941_24_gram16_right_eq : splitChild? row19941Orientation.signs box19941_24_gram15_left 0 0 1 11 (37951765890127) true = box19941_24_gram16_right := by decide +kernel

private def box19941_24_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram16_left.bind (run row19941Orientation.signs 32 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b2512130321021536152653263b1b6526152653263b1b251213032102153b652213061203210215354b153b1b251))).map Grid.toRows)
private def box19941_24_gram17_run0 : Option (Grid 12) := box19941_24_gram17_run0Rows.map Grid.ofRows
private theorem box19941_24_gram17_run0_eq : (box19941_24_gram16_left.bind (run row19941Orientation.signs 32 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b2512130321021536152653263b1b6526152653263b1b251213032102153b652213061203210215354b153b1b251)) = box19941_24_gram17_run0 := by decide +kernel

private def box19941_24_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram17_run0.bind (run row19941Orientation.signs 21 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b65261526532))).map Grid.toRows)
private def box19941_24_gram17_run32 : Option (Grid 12) := box19941_24_gram17_run32Rows.map Grid.ofRows
private theorem box19941_24_gram17_run32_eq : (box19941_24_gram17_run0.bind (run row19941Orientation.signs 21 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b65261526532)) = box19941_24_gram17_run32 := by decide +kernel

private theorem box19941_24_gram17_run : box19941_24_gram16_left.bind (run row19941Orientation.signs 53 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b2512130321021536152653263b1b6526152653263b1b251213032102153b652213061203210215354b153b1b251) = box19941_24_gram17_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b2512130321021536152653263b1b6526152653263b1b251213032102153b652213061203210215354b153b1b251 box19941_24_gram17_run0_eq (box19941_24_gram17_run32_eq)

private def box19941_24_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram17_run32 0 0 3 11 (-151587809946826) false).map Grid.toRows)
private def box19941_24_gram17_left : Option (Grid 12) := box19941_24_gram17_leftRows.map Grid.ofRows
private theorem box19941_24_gram17_left_eq : splitChild? row19941Orientation.signs box19941_24_gram17_run32 0 0 3 11 (-151587809946826) false = box19941_24_gram17_left := by decide +kernel

private def box19941_24_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram17_run32 0 0 3 11 (-151587809946826) true).map Grid.toRows)
private def box19941_24_gram17_right : Option (Grid 12) := box19941_24_gram17_rightRows.map Grid.ofRows
private theorem box19941_24_gram17_right_eq : splitChild? row19941Orientation.signs box19941_24_gram17_run32 0 0 3 11 (-151587809946826) true = box19941_24_gram17_right := by decide +kernel

private def box19941_24_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram17_left.bind (run row19941Orientation.signs 32 0xb641b63163b86498849661b48694b6526152653286b164b163b1b671b25184b02130321061b481b3b073615321536152653263b153b170b140b1b671b731b0313210))).map Grid.toRows)
private def box19941_24_gram18_run0 : Option (Grid 12) := box19941_24_gram18_run0Rows.map Grid.ofRows
private theorem box19941_24_gram18_run0_eq : (box19941_24_gram17_left.bind (run row19941Orientation.signs 32 0xb641b63163b86498849661b48694b6526152653286b164b163b1b671b25184b02130321061b481b3b073615321536152653263b153b170b140b1b671b731b0313210)) = box19941_24_gram18_run0 := by decide +kernel

private def box19941_24_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram18_run0.bind (run row19941Orientation.signs 1 0xb641))).map Grid.toRows)
private def box19941_24_gram18_run32 : Option (Grid 12) := box19941_24_gram18_run32Rows.map Grid.ofRows
private theorem box19941_24_gram18_run32_eq : (box19941_24_gram18_run0.bind (run row19941Orientation.signs 1 0xb641)) = box19941_24_gram18_run32 := by decide +kernel

private theorem box19941_24_gram18_run : box19941_24_gram17_left.bind (run row19941Orientation.signs 33 0xb641b63163b86498849661b48694b6526152653286b164b163b1b671b25184b02130321061b481b3b073615321536152653263b153b170b140b1b671b731b0313210) = box19941_24_gram18_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb641b63163b86498849661b48694b6526152653286b164b163b1b671b25184b02130321061b481b3b073615321536152653263b153b170b140b1b671b731b0313210 box19941_24_gram18_run0_eq (box19941_24_gram18_run32_eq)

def box19941_24_gram18 : Tree 12 := .close 33 0xb641b63163b86498849661b48694b6526152653286b164b163b1b671b25184b02130321061b481b3b073615321536152653263b153b170b140b1b671b731b0313210
private theorem box19941_24_gram18_checked : box19941_24_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram17_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram18_run (by decide +kernel)

private def box19941_24_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram17_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b492439041803181b34253605243b142b164b081b0431040b1b671b031))).map Grid.toRows)
private def box19941_24_gram19_run0 : Option (Grid 12) := box19941_24_gram19_run0Rows.map Grid.ofRows
private theorem box19941_24_gram19_run0_eq : (box19941_24_gram17_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b492439041803181b34253605243b142b164b081b0431040b1b671b031)) = box19941_24_gram19_run0 := by decide +kernel

private theorem box19941_24_gram19_run : box19941_24_gram17_right.bind (run row19941Orientation.signs 28 0x813080949062609492439043903193b8b9409184906260b184b061b492439041803181b34253605243b142b164b081b0431040b1b671b031) = box19941_24_gram19_run0 :=
  box19941_24_gram19_run0_eq

def box19941_24_gram19 : Tree 12 := .close 28 0x813080949062609492439043903193b8b9409184906260b184b061b492439041803181b34253605243b142b164b081b0431040b1b671b031
private theorem box19941_24_gram19_checked : box19941_24_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram17_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram19_run (by decide +kernel)

def box19941_24_gram17 : Tree 12 := .split 53 0xb6526152b052653263b1b2515021213032102153b6526152653263b1b251213032102153b6526152653263b1b251213032102153b6526152653263b1b2512130321021536152653263b1b6526152653263b1b251213032102153b652213061203210215354b153b1b251 3 11 (-151587809946826) box19941_24_gram18 box19941_24_gram19
private theorem box19941_24_gram17_checked : box19941_24_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram17_run box19941_24_gram17_left_eq box19941_24_gram17_right_eq box19941_24_gram18_checked box19941_24_gram19_checked

private def box19941_24_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram16_right.bind (run row19941Orientation.signs 9 0x70812130321087b381b3215353b1b731b031))).map Grid.toRows)
private def box19941_24_gram20_run0 : Option (Grid 12) := box19941_24_gram20_run0Rows.map Grid.ofRows
private theorem box19941_24_gram20_run0_eq : (box19941_24_gram16_right.bind (run row19941Orientation.signs 9 0x70812130321087b381b3215353b1b731b031)) = box19941_24_gram20_run0 := by decide +kernel

private theorem box19941_24_gram20_run : box19941_24_gram16_right.bind (run row19941Orientation.signs 9 0x70812130321087b381b3215353b1b731b031) = box19941_24_gram20_run0 :=
  box19941_24_gram20_run0_eq

private def box19941_24_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram20_run0 0 0 3 11 (-151587809946826) false).map Grid.toRows)
private def box19941_24_gram20_left : Option (Grid 12) := box19941_24_gram20_leftRows.map Grid.ofRows
private theorem box19941_24_gram20_left_eq : splitChild? row19941Orientation.signs box19941_24_gram20_run0 0 0 3 11 (-151587809946826) false = box19941_24_gram20_left := by decide +kernel

private def box19941_24_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram20_run0 0 0 3 11 (-151587809946826) true).map Grid.toRows)
private def box19941_24_gram20_right : Option (Grid 12) := box19941_24_gram20_rightRows.map Grid.ofRows
private theorem box19941_24_gram20_right_eq : splitChild? row19941Orientation.signs box19941_24_gram20_run0 0 0 3 11 (-151587809946826) true = box19941_24_gram20_right := by decide +kernel

private def box19941_24_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram20_left.bind (run row19941Orientation.signs 11 0x536253212130321021535362653221303210215353b1))).map Grid.toRows)
private def box19941_24_gram21_run0 : Option (Grid 12) := box19941_24_gram21_run0Rows.map Grid.ofRows
private theorem box19941_24_gram21_run0_eq : (box19941_24_gram20_left.bind (run row19941Orientation.signs 11 0x536253212130321021535362653221303210215353b1)) = box19941_24_gram21_run0 := by decide +kernel

private theorem box19941_24_gram21_run : box19941_24_gram20_left.bind (run row19941Orientation.signs 11 0x536253212130321021535362653221303210215353b1) = box19941_24_gram21_run0 :=
  box19941_24_gram21_run0_eq

def box19941_24_gram21 : Tree 12 := .close 11 0x536253212130321021535362653221303210215353b1
private theorem box19941_24_gram21_checked : box19941_24_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram21_run (by decide +kernel)

private def box19941_24_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram20_right.bind (run row19941Orientation.signs 18 0xb073b652605270b1b25150212130321071838173b073215370b187b381b3b07321303210))).map Grid.toRows)
private def box19941_24_gram22_run0 : Option (Grid 12) := box19941_24_gram22_run0Rows.map Grid.ofRows
private theorem box19941_24_gram22_run0_eq : (box19941_24_gram20_right.bind (run row19941Orientation.signs 18 0xb073b652605270b1b25150212130321071838173b073215370b187b381b3b07321303210)) = box19941_24_gram22_run0 := by decide +kernel

private theorem box19941_24_gram22_run : box19941_24_gram20_right.bind (run row19941Orientation.signs 18 0xb073b652605270b1b25150212130321071838173b073215370b187b381b3b07321303210) = box19941_24_gram22_run0 :=
  box19941_24_gram22_run0_eq

private def box19941_24_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram22_run0 0 0 4 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram22_left : Option (Grid 12) := box19941_24_gram22_leftRows.map Grid.ofRows
private theorem box19941_24_gram22_left_eq : splitChild? row19941Orientation.signs box19941_24_gram22_run0 0 0 4 11 (37951765890127) false = box19941_24_gram22_left := by decide +kernel

private def box19941_24_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram22_run0 0 0 4 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram22_right : Option (Grid 12) := box19941_24_gram22_rightRows.map Grid.ofRows
private theorem box19941_24_gram22_right_eq : splitChild? row19941Orientation.signs box19941_24_gram22_run0 0 0 4 11 (37951765890127) true = box19941_24_gram22_right := by decide +kernel

private def box19941_24_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram22_left.bind (run row19941Orientation.signs 7 0x612060b4b671612060b4b67140b1))).map Grid.toRows)
private def box19941_24_gram23_run0 : Option (Grid 12) := box19941_24_gram23_run0Rows.map Grid.ofRows
private theorem box19941_24_gram23_run0_eq : (box19941_24_gram22_left.bind (run row19941Orientation.signs 7 0x612060b4b671612060b4b67140b1)) = box19941_24_gram23_run0 := by decide +kernel

private theorem box19941_24_gram23_run : box19941_24_gram22_left.bind (run row19941Orientation.signs 7 0x612060b4b671612060b4b67140b1) = box19941_24_gram23_run0 :=
  box19941_24_gram23_run0_eq

private def box19941_24_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram23_run0 0 0 1 11 (43633568092962) false).map Grid.toRows)
private def box19941_24_gram23_left : Option (Grid 12) := box19941_24_gram23_leftRows.map Grid.ofRows
private theorem box19941_24_gram23_left_eq : splitChild? row19941Orientation.signs box19941_24_gram23_run0 0 0 1 11 (43633568092962) false = box19941_24_gram23_left := by decide +kernel

private def box19941_24_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram23_run0 0 0 1 11 (43633568092962) true).map Grid.toRows)
private def box19941_24_gram23_right : Option (Grid 12) := box19941_24_gram23_rightRows.map Grid.ofRows
private theorem box19941_24_gram23_right_eq : splitChild? row19941Orientation.signs box19941_24_gram23_run0 0 0 1 11 (43633568092962) true = box19941_24_gram23_right := by decide +kernel

private def box19941_24_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram23_left.bind (run row19941Orientation.signs 24 0x5362653263b1536161b0b680321063b861b48694b652b25184b064b02130321021536052653263b153b150b140b1b031))).map Grid.toRows)
private def box19941_24_gram24_run0 : Option (Grid 12) := box19941_24_gram24_run0Rows.map Grid.ofRows
private theorem box19941_24_gram24_run0_eq : (box19941_24_gram23_left.bind (run row19941Orientation.signs 24 0x5362653263b1536161b0b680321063b861b48694b652b25184b064b02130321021536052653263b153b150b140b1b031)) = box19941_24_gram24_run0 := by decide +kernel

private theorem box19941_24_gram24_run : box19941_24_gram23_left.bind (run row19941Orientation.signs 24 0x5362653263b1536161b0b680321063b861b48694b652b25184b064b02130321021536052653263b153b150b140b1b031) = box19941_24_gram24_run0 :=
  box19941_24_gram24_run0_eq

def box19941_24_gram24 : Tree 12 := .close 24 0x5362653263b1536161b0b680321063b861b48694b652b25184b064b02130321021536052653263b153b150b140b1b031
private theorem box19941_24_gram24_checked : box19941_24_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram24_run (by decide +kernel)

private def box19941_24_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram23_right.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b25190412130321061b49184718321535362b6526152653264b163b1b671b25184b021306120321061b460b481b32153b652605264b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram25_run0 : Option (Grid 12) := box19941_24_gram25_run0Rows.map Grid.ofRows
private theorem box19941_24_gram25_run0_eq : (box19941_24_gram23_right.bind (run row19941Orientation.signs 32 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b25190412130321061b49184718321535362b6526152653264b163b1b671b25184b021306120321061b460b481b32153b652605264b153b150b140b1b671b251b731b031)) = box19941_24_gram25_run0 := by decide +kernel

private def box19941_24_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram25_run0.bind (run row19941Orientation.signs 17 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b2519041))).map Grid.toRows)
private def box19941_24_gram25_run32 : Option (Grid 12) := box19941_24_gram25_run32Rows.map Grid.ofRows
private theorem box19941_24_gram25_run32_eq : (box19941_24_gram25_run0.bind (run row19941Orientation.signs 17 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b2519041)) = box19941_24_gram25_run32 := by decide +kernel

private theorem box19941_24_gram25_run : box19941_24_gram23_right.bind (run row19941Orientation.signs 49 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b25190412130321061b49184718321535362b6526152653264b163b1b671b25184b021306120321061b460b481b32153b652605264b153b150b140b1b671b251b731b031) = box19941_24_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b25190412130321061b49184718321535362b6526152653264b163b1b671b25184b021306120321061b460b481b32153b652605264b153b150b140b1b671b251b731b031 box19941_24_gram25_run0_eq (box19941_24_gram25_run32_eq)

def box19941_24_gram25 : Tree 12 := .close 49 0x809490626052923150212130321093b860b4b96421535362b65264b1b671b25190412130321061b49184718321535362b6526152653264b163b1b671b25184b021306120321061b460b481b32153b652605264b153b150b140b1b671b251b731b031
private theorem box19941_24_gram25_checked : box19941_24_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram25_run (by decide +kernel)

def box19941_24_gram23 : Tree 12 := .split 7 0x612060b4b671612060b4b67140b1 1 11 (43633568092962) box19941_24_gram24 box19941_24_gram25
private theorem box19941_24_gram23_checked : box19941_24_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram23_run box19941_24_gram23_left_eq box19941_24_gram23_right_eq box19941_24_gram24_checked box19941_24_gram25_checked

private def box19941_24_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram22_right.bind (run row19941Orientation.signs 4 0x612060b4b67140b1))).map Grid.toRows)
private def box19941_24_gram26_run0 : Option (Grid 12) := box19941_24_gram26_run0Rows.map Grid.ofRows
private theorem box19941_24_gram26_run0_eq : (box19941_24_gram22_right.bind (run row19941Orientation.signs 4 0x612060b4b67140b1)) = box19941_24_gram26_run0 := by decide +kernel

private theorem box19941_24_gram26_run : box19941_24_gram22_right.bind (run row19941Orientation.signs 4 0x612060b4b67140b1) = box19941_24_gram26_run0 :=
  box19941_24_gram26_run0_eq

private def box19941_24_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram26_run0 0 0 1 11 (43633568092962) false).map Grid.toRows)
private def box19941_24_gram26_left : Option (Grid 12) := box19941_24_gram26_leftRows.map Grid.ofRows
private theorem box19941_24_gram26_left_eq : splitChild? row19941Orientation.signs box19941_24_gram26_run0 0 0 1 11 (43633568092962) false = box19941_24_gram26_left := by decide +kernel

private def box19941_24_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram26_run0 0 0 1 11 (43633568092962) true).map Grid.toRows)
private def box19941_24_gram26_right : Option (Grid 12) := box19941_24_gram26_rightRows.map Grid.ofRows
private theorem box19941_24_gram26_right_eq : splitChild? row19941Orientation.signs box19941_24_gram26_run0 0 0 1 11 (43633568092962) true = box19941_24_gram26_right := by decide +kernel

private def box19941_24_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram26_left.bind (run row19941Orientation.signs 30 0x8094906260b192719761726161b0b6802130321061b4869491849764215384b064b074bab6526052653274b163b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram27_run0 : Option (Grid 12) := box19941_24_gram27_run0Rows.map Grid.ofRows
private theorem box19941_24_gram27_run0_eq : (box19941_24_gram26_left.bind (run row19941Orientation.signs 30 0x8094906260b192719761726161b0b6802130321061b4869491849764215384b064b074bab6526052653274b163b153b150b140b1b671b251b731b031)) = box19941_24_gram27_run0 := by decide +kernel

private theorem box19941_24_gram27_run : box19941_24_gram26_left.bind (run row19941Orientation.signs 30 0x8094906260b192719761726161b0b6802130321061b4869491849764215384b064b074bab6526052653274b163b153b150b140b1b671b251b731b031) = box19941_24_gram27_run0 :=
  box19941_24_gram27_run0_eq

def box19941_24_gram27 : Tree 12 := .close 30 0x8094906260b192719761726161b0b6802130321061b4869491849764215384b064b074bab6526052653274b163b153b150b140b1b671b251b731b031
private theorem box19941_24_gram27_checked : box19941_24_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram27_run (by decide +kernel)

private def box19941_24_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram26_right.bind (run row19941Orientation.signs 32 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b2512130321061b4215353626152653264b163b1b6712130321021535362b6526152653263b1b25184b021306120321060b42153b652605253b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram28_run0 : Option (Grid 12) := box19941_24_gram28_run0Rows.map Grid.ofRows
private theorem box19941_24_gram28_run0_eq : (box19941_24_gram26_right.bind (run row19941Orientation.signs 32 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b2512130321061b4215353626152653264b163b1b6712130321021535362b6526152653263b1b25184b021306120321060b42153b652605253b150b140b1b671b251b731b031)) = box19941_24_gram28_run0 := by decide +kernel

private def box19941_24_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram28_run0.bind (run row19941Orientation.signs 20 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b25121303210))).map Grid.toRows)
private def box19941_24_gram28_run32 : Option (Grid 12) := box19941_24_gram28_run32Rows.map Grid.ofRows
private theorem box19941_24_gram28_run32_eq : (box19941_24_gram28_run0.bind (run row19941Orientation.signs 20 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b25121303210)) = box19941_24_gram28_run32 := by decide +kernel

private theorem box19941_24_gram28_run : box19941_24_gram26_right.bind (run row19941Orientation.signs 52 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b2512130321061b4215353626152653264b163b1b6712130321021535362b6526152653263b1b25184b021306120321060b42153b652605253b150b140b1b671b251b731b031) = box19941_24_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b2512130321061b4215353626152653264b163b1b6712130321021535362b6526152653263b1b25184b021306120321060b42153b652605253b150b140b1b671b251b731b031 box19941_24_gram28_run0_eq (box19941_24_gram28_run32_eq)

def box19941_24_gram28 : Tree 12 := .close 52 0x605265326032635132515321502121306120321063b860b4869421535362b65264b1b2512130321061b4215353626152653264b163b1b6712130321021535362b6526152653263b1b25184b021306120321060b42153b652605253b150b140b1b671b251b731b031
private theorem box19941_24_gram28_checked : box19941_24_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram28_run (by decide +kernel)

def box19941_24_gram26 : Tree 12 := .split 4 0x612060b4b67140b1 1 11 (43633568092962) box19941_24_gram27 box19941_24_gram28
private theorem box19941_24_gram26_checked : box19941_24_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram26_run box19941_24_gram26_left_eq box19941_24_gram26_right_eq box19941_24_gram27_checked box19941_24_gram28_checked

def box19941_24_gram22 : Tree 12 := .split 18 0xb073b652605270b1b25150212130321071838173b073215370b187b381b3b07321303210 4 11 (37951765890127) box19941_24_gram23 box19941_24_gram26
private theorem box19941_24_gram22_checked : box19941_24_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram22_run box19941_24_gram22_left_eq box19941_24_gram22_right_eq box19941_24_gram23_checked box19941_24_gram26_checked

def box19941_24_gram20 : Tree 12 := .split 9 0x70812130321087b381b3215353b1b731b031 3 11 (-151587809946826) box19941_24_gram21 box19941_24_gram22
private theorem box19941_24_gram20_checked : box19941_24_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram20_run box19941_24_gram20_left_eq box19941_24_gram20_right_eq box19941_24_gram21_checked box19941_24_gram22_checked

def box19941_24_gram16 : Tree 12 := .split 0 0x0 1 11 (37951765890127) box19941_24_gram17 box19941_24_gram20
private theorem box19941_24_gram16_checked : box19941_24_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram15_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram16_run box19941_24_gram16_left_eq box19941_24_gram16_right_eq box19941_24_gram17_checked box19941_24_gram20_checked

private def box19941_24_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram15_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_24_gram29_run0 : Option (Grid 12) := box19941_24_gram29_run0Rows.map Grid.ofRows
private theorem box19941_24_gram29_run0_eq : (box19941_24_gram15_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_24_gram29_run0 := by decide +kernel

private theorem box19941_24_gram29_run : box19941_24_gram15_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_24_gram29_run0 :=
  box19941_24_gram29_run0_eq

private def box19941_24_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram29_run0 0 0 1 11 (37951765890127) false).map Grid.toRows)
private def box19941_24_gram29_left : Option (Grid 12) := box19941_24_gram29_leftRows.map Grid.ofRows
private theorem box19941_24_gram29_left_eq : splitChild? row19941Orientation.signs box19941_24_gram29_run0 0 0 1 11 (37951765890127) false = box19941_24_gram29_left := by decide +kernel

private def box19941_24_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram29_run0 0 0 1 11 (37951765890127) true).map Grid.toRows)
private def box19941_24_gram29_right : Option (Grid 12) := box19941_24_gram29_rightRows.map Grid.ofRows
private theorem box19941_24_gram29_right_eq : splitChild? row19941Orientation.signs box19941_24_gram29_run0 0 0 1 11 (37951765890127) true = box19941_24_gram29_right := by decide +kernel

private def box19941_24_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram29_left.bind (run row19941Orientation.signs 9 0x215375312130321074ba215353b1b051b731))).map Grid.toRows)
private def box19941_24_gram30_run0 : Option (Grid 12) := box19941_24_gram30_run0Rows.map Grid.ofRows
private theorem box19941_24_gram30_run0_eq : (box19941_24_gram29_left.bind (run row19941Orientation.signs 9 0x215375312130321074ba215353b1b051b731)) = box19941_24_gram30_run0 := by decide +kernel

private theorem box19941_24_gram30_run : box19941_24_gram29_left.bind (run row19941Orientation.signs 9 0x215375312130321074ba215353b1b051b731) = box19941_24_gram30_run0 :=
  box19941_24_gram30_run0_eq

private def box19941_24_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram30_run0 0 0 3 11 (-151587809946826) false).map Grid.toRows)
private def box19941_24_gram30_left : Option (Grid 12) := box19941_24_gram30_leftRows.map Grid.ofRows
private theorem box19941_24_gram30_left_eq : splitChild? row19941Orientation.signs box19941_24_gram30_run0 0 0 3 11 (-151587809946826) false = box19941_24_gram30_left := by decide +kernel

private def box19941_24_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram30_run0 0 0 3 11 (-151587809946826) true).map Grid.toRows)
private def box19941_24_gram30_right : Option (Grid 12) := box19941_24_gram30_rightRows.map Grid.ofRows
private theorem box19941_24_gram30_right_eq : splitChild? row19941Orientation.signs box19941_24_gram30_run0 0 0 3 11 (-151587809946826) true = box19941_24_gram30_right := by decide +kernel

private def box19941_24_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram30_left.bind (run row19941Orientation.signs 18 0x5362532121303210637521535362653263b17531213032102153b65253b1b25121303210))).map Grid.toRows)
private def box19941_24_gram31_run0 : Option (Grid 12) := box19941_24_gram31_run0Rows.map Grid.ofRows
private theorem box19941_24_gram31_run0_eq : (box19941_24_gram30_left.bind (run row19941Orientation.signs 18 0x5362532121303210637521535362653263b17531213032102153b65253b1b25121303210)) = box19941_24_gram31_run0 := by decide +kernel

private theorem box19941_24_gram31_run : box19941_24_gram30_left.bind (run row19941Orientation.signs 18 0x5362532121303210637521535362653263b17531213032102153b65253b1b25121303210) = box19941_24_gram31_run0 :=
  box19941_24_gram31_run0_eq

def box19941_24_gram31 : Tree 12 := .close 18 0x5362532121303210637521535362653263b17531213032102153b65253b1b25121303210
private theorem box19941_24_gram31_checked : box19941_24_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram31_run (by decide +kernel)

private def box19941_24_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram30_right.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653285b163b1803181b3b65261526052653263b1b251502143b081b0213032102153b65240b1b251b03121303210))).map Grid.toRows)
private def box19941_24_gram32_run0 : Option (Grid 12) := box19941_24_gram32_run0Rows.map Grid.ofRows
private theorem box19941_24_gram32_run0_eq : (box19941_24_gram30_right.bind (run row19941Orientation.signs 32 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653285b163b1803181b3b65261526052653263b1b251502143b081b0213032102153b65240b1b251b03121303210)) = box19941_24_gram32_run0 := by decide +kernel

private def box19941_24_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram32_run0.bind (run row19941Orientation.signs 13 0x6152653263b16152653263b16152653263b16152653263b16152))).map Grid.toRows)
private def box19941_24_gram32_run32 : Option (Grid 12) := box19941_24_gram32_run32Rows.map Grid.ofRows
private theorem box19941_24_gram32_run32_eq : (box19941_24_gram32_run0.bind (run row19941Orientation.signs 13 0x6152653263b16152653263b16152653263b16152653263b16152)) = box19941_24_gram32_run32 := by decide +kernel

private theorem box19941_24_gram32_run : box19941_24_gram30_right.bind (run row19941Orientation.signs 45 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653285b163b1803181b3b65261526052653263b1b251502143b081b0213032102153b65240b1b251b03121303210) = box19941_24_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653285b163b1803181b3b65261526052653263b1b251502143b081b0213032102153b65240b1b251b03121303210 box19941_24_gram32_run0_eq (box19941_24_gram32_run32_eq)

private def box19941_24_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram32_run32 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram32_left : Option (Grid 12) := box19941_24_gram32_leftRows.map Grid.ofRows
private theorem box19941_24_gram32_left_eq : splitChild? row19941Orientation.signs box19941_24_gram32_run32 0 0 4 11 (60678974701466) false = box19941_24_gram32_left := by decide +kernel

private def box19941_24_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram32_run32 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram32_right : Option (Grid 12) := box19941_24_gram32_rightRows.map Grid.ofRows
private theorem box19941_24_gram32_right_eq : splitChild? row19941Orientation.signs box19941_24_gram32_run32 0 0 4 11 (60678974701466) true = box19941_24_gram32_right := by decide +kernel

private def box19941_24_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram32_left.bind (run row19941Orientation.signs 32 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b073653274b163b160b140b1b7a1b67184b064b061b075ba74ba71ba61b460b4b073956270b1b7a1b67164b071baa5b4a1b4b7a46152653274b154b163b143b140b1b671))).map Grid.toRows)
private def box19941_24_gram33_run0 : Option (Grid 12) := box19941_24_gram33_run0Rows.map Grid.ofRows
private theorem box19941_24_gram33_run0_eq : (box19941_24_gram32_left.bind (run row19941Orientation.signs 32 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b073653274b163b160b140b1b7a1b67184b064b061b075ba74ba71ba61b460b4b073956270b1b7a1b67164b071baa5b4a1b4b7a46152653274b154b163b143b140b1b671)) = box19941_24_gram33_run0 := by decide +kernel

private def box19941_24_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram33_run0.bind (run row19941Orientation.signs 17 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b0736532))).map Grid.toRows)
private def box19941_24_gram33_run32 : Option (Grid 12) := box19941_24_gram33_run32Rows.map Grid.ofRows
private theorem box19941_24_gram33_run32_eq : (box19941_24_gram33_run0.bind (run row19941Orientation.signs 17 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b0736532)) = box19941_24_gram33_run32 := by decide +kernel

private theorem box19941_24_gram33_run : box19941_24_gram32_left.bind (run row19941Orientation.signs 49 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b073653274b163b160b140b1b7a1b67184b064b061b075ba74ba71ba61b460b4b073956270b1b7a1b67164b071baa5b4a1b4b7a46152653274b154b163b143b140b1b671) = box19941_24_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b073653274b163b160b140b1b7a1b67184b064b061b075ba74ba71ba61b460b4b073956270b1b7a1b67164b071baa5b4a1b4b7a46152653274b154b163b143b140b1b671 box19941_24_gram33_run0_eq (box19941_24_gram33_run32_eq)

def box19941_24_gram33 : Tree 12 := .close 49 0x905495639543653263b161b0b64093b86498849686758694b974976487b3b073653274b163b160b140b1b7a1b67184b064b061b075ba74ba71ba61b460b4b073956270b1b7a1b67164b071baa5b4a1b4b7a46152653274b154b163b143b140b1b671
private theorem box19941_24_gram33_checked : box19941_24_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram33_run (by decide +kernel)

private def box19941_24_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram32_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_24_gram34_run0 : Option (Grid 12) := box19941_24_gram34_run0Rows.map Grid.ofRows
private theorem box19941_24_gram34_run0_eq : (box19941_24_gram32_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4)) = box19941_24_gram34_run0 := by decide +kernel

private theorem box19941_24_gram34_run : box19941_24_gram32_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4) = box19941_24_gram34_run0 :=
  box19941_24_gram34_run0_eq

def box19941_24_gram34 : Tree 12 := .close 5 0xb7a1b74174ba71baa1b4
private theorem box19941_24_gram34_checked : box19941_24_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram34_run (by decide +kernel)

def box19941_24_gram32 : Tree 12 := .split 45 0x6152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653263b16152653285b163b1803181b3b65261526052653263b1b251502143b081b0213032102153b65240b1b251b03121303210 4 11 (60678974701466) box19941_24_gram33 box19941_24_gram34
private theorem box19941_24_gram32_checked : box19941_24_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram30_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram32_run box19941_24_gram32_left_eq box19941_24_gram32_right_eq box19941_24_gram33_checked box19941_24_gram34_checked

def box19941_24_gram30 : Tree 12 := .split 9 0x215375312130321074ba215353b1b051b731 3 11 (-151587809946826) box19941_24_gram31 box19941_24_gram32
private theorem box19941_24_gram30_checked : box19941_24_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram30_run box19941_24_gram30_left_eq box19941_24_gram30_right_eq box19941_24_gram31_checked box19941_24_gram32_checked

private def box19941_24_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram29_right.bind (run row19941Orientation.signs 11 0x703174ba71baa1b470b4215354b153b1b051b731b031))).map Grid.toRows)
private def box19941_24_gram35_run0 : Option (Grid 12) := box19941_24_gram35_run0Rows.map Grid.ofRows
private theorem box19941_24_gram35_run0_eq : (box19941_24_gram29_right.bind (run row19941Orientation.signs 11 0x703174ba71baa1b470b4215354b153b1b051b731b031)) = box19941_24_gram35_run0 := by decide +kernel

private theorem box19941_24_gram35_run : box19941_24_gram29_right.bind (run row19941Orientation.signs 11 0x703174ba71baa1b470b4215354b153b1b051b731b031) = box19941_24_gram35_run0 :=
  box19941_24_gram35_run0_eq

private def box19941_24_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram35_run0 0 0 3 11 (-151587809946826) false).map Grid.toRows)
private def box19941_24_gram35_left : Option (Grid 12) := box19941_24_gram35_leftRows.map Grid.ofRows
private theorem box19941_24_gram35_left_eq : splitChild? row19941Orientation.signs box19941_24_gram35_run0 0 0 3 11 (-151587809946826) false = box19941_24_gram35_left := by decide +kernel

private def box19941_24_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram35_run0 0 0 3 11 (-151587809946826) true).map Grid.toRows)
private def box19941_24_gram35_right : Option (Grid 12) := box19941_24_gram35_rightRows.map Grid.ofRows
private theorem box19941_24_gram35_right_eq : splitChild? row19941Orientation.signs box19941_24_gram35_run0 0 0 3 11 (-151587809946826) true = box19941_24_gram35_right := by decide +kernel

private def box19941_24_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram35_left.bind (run row19941Orientation.signs 32 0xb652b671b251b74121306120321074ba71bab1a760b4b7a4b073215353626052653274b1b7a1b6714051b7415031502121306120321074ba71ba60b4b0732153b65253b140b1b671b251b731b03121303210))).map Grid.toRows)
private def box19941_24_gram36_run0 : Option (Grid 12) := box19941_24_gram36_run0Rows.map Grid.ofRows
private theorem box19941_24_gram36_run0_eq : (box19941_24_gram35_left.bind (run row19941Orientation.signs 32 0xb652b671b251b74121306120321074ba71bab1a760b4b7a4b073215353626052653274b1b7a1b6714051b7415031502121306120321074ba71ba60b4b0732153b65253b140b1b671b251b731b03121303210)) = box19941_24_gram36_run0 := by decide +kernel

private def box19941_24_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram36_run0.bind (run row19941Orientation.signs 9 0xb652b671b251b74121306120321074ba71ba))).map Grid.toRows)
private def box19941_24_gram36_run32 : Option (Grid 12) := box19941_24_gram36_run32Rows.map Grid.ofRows
private theorem box19941_24_gram36_run32_eq : (box19941_24_gram36_run0.bind (run row19941Orientation.signs 9 0xb652b671b251b74121306120321074ba71ba)) = box19941_24_gram36_run32 := by decide +kernel

private theorem box19941_24_gram36_run : box19941_24_gram35_left.bind (run row19941Orientation.signs 41 0xb652b671b251b74121306120321074ba71bab1a760b4b7a4b073215353626052653274b1b7a1b6714051b7415031502121306120321074ba71ba60b4b0732153b65253b140b1b671b251b731b03121303210) = box19941_24_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb652b671b251b74121306120321074ba71bab1a760b4b7a4b073215353626052653274b1b7a1b6714051b7415031502121306120321074ba71ba60b4b0732153b65253b140b1b671b251b731b03121303210 box19941_24_gram36_run0_eq (box19941_24_gram36_run32_eq)

def box19941_24_gram36 : Tree 12 := .close 41 0xb652b671b251b74121306120321074ba71bab1a760b4b7a4b073215353626052653274b1b7a1b6714051b7415031502121306120321074ba71ba60b4b0732153b65253b140b1b671b251b731b03121303210
private theorem box19941_24_gram36_checked : box19941_24_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram36_run (by decide +kernel)

private def box19941_24_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram35_right.bind (run row19941Orientation.signs 9 0x5021213032102153b073b652b25121303210))).map Grid.toRows)
private def box19941_24_gram37_run0 : Option (Grid 12) := box19941_24_gram37_run0Rows.map Grid.ofRows
private theorem box19941_24_gram37_run0_eq : (box19941_24_gram35_right.bind (run row19941Orientation.signs 9 0x5021213032102153b073b652b25121303210)) = box19941_24_gram37_run0 := by decide +kernel

private theorem box19941_24_gram37_run : box19941_24_gram35_right.bind (run row19941Orientation.signs 9 0x5021213032102153b073b652b25121303210) = box19941_24_gram37_run0 :=
  box19941_24_gram37_run0_eq

private def box19941_24_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram37_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram37_left : Option (Grid 12) := box19941_24_gram37_leftRows.map Grid.ofRows
private theorem box19941_24_gram37_left_eq : splitChild? row19941Orientation.signs box19941_24_gram37_run0 0 0 4 11 (60678974701466) false = box19941_24_gram37_left := by decide +kernel

private def box19941_24_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram37_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram37_right : Option (Grid 12) := box19941_24_gram37_rightRows.map Grid.ofRows
private theorem box19941_24_gram37_right_eq : splitChild? row19941Orientation.signs box19941_24_gram37_run0 0 0 4 11 (60678974701466) true = box19941_24_gram37_right := by decide +kernel

private def box19941_24_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram37_left.bind (run row19941Orientation.signs 10 0x61526532637060b161b464b1b671703171baa1b4))).map Grid.toRows)
private def box19941_24_gram38_run0 : Option (Grid 12) := box19941_24_gram38_run0Rows.map Grid.ofRows
private theorem box19941_24_gram38_run0_eq : (box19941_24_gram37_left.bind (run row19941Orientation.signs 10 0x61526532637060b161b464b1b671703171baa1b4)) = box19941_24_gram38_run0 := by decide +kernel

private theorem box19941_24_gram38_run : box19941_24_gram37_left.bind (run row19941Orientation.signs 10 0x61526532637060b161b464b1b671703171baa1b4) = box19941_24_gram38_run0 :=
  box19941_24_gram38_run0_eq

private def box19941_24_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram38_run0 0 0 1 11 (43633568092962) false).map Grid.toRows)
private def box19941_24_gram38_left : Option (Grid 12) := box19941_24_gram38_leftRows.map Grid.ofRows
private theorem box19941_24_gram38_left_eq : splitChild? row19941Orientation.signs box19941_24_gram38_run0 0 0 1 11 (43633568092962) false = box19941_24_gram38_left := by decide +kernel

private def box19941_24_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram38_run0 0 0 1 11 (43633568092962) true).map Grid.toRows)
private def box19941_24_gram38_right : Option (Grid 12) := box19941_24_gram38_rightRows.map Grid.ofRows
private theorem box19941_24_gram38_right_eq : splitChild? row19941Orientation.signs box19941_24_gram38_run0 0 0 1 11 (43633568092962) true = box19941_24_gram38_right := by decide +kernel

private def box19941_24_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram38_left.bind (run row19941Orientation.signs 32 0x807686758694607487b3653285b175b174b164b1b7a1b6a1b671a67175616351703184b081b061b074ba71baa1b461b4b7a4605274b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram39_run0 : Option (Grid 12) := box19941_24_gram39_run0Rows.map Grid.ofRows
private theorem box19941_24_gram39_run0_eq : (box19941_24_gram38_left.bind (run row19941Orientation.signs 32 0x807686758694607487b3653285b175b174b164b1b7a1b6a1b671a67175616351703184b081b061b074ba71baa1b461b4b7a4605274b150b140b1b671b731b031)) = box19941_24_gram39_run0 := by decide +kernel

private theorem box19941_24_gram39_run : box19941_24_gram38_left.bind (run row19941Orientation.signs 32 0x807686758694607487b3653285b175b174b164b1b7a1b6a1b671a67175616351703184b081b061b074ba71baa1b461b4b7a4605274b150b140b1b671b731b031) = box19941_24_gram39_run0 :=
  box19941_24_gram39_run0_eq

def box19941_24_gram39 : Tree 12 := .close 32 0x807686758694607487b3653285b175b174b164b1b7a1b6a1b671a67175616351703184b081b061b074ba71baa1b461b4b7a4605274b150b140b1b671b731b031
private theorem box19941_24_gram39_checked : box19941_24_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram38_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram39_run (by decide +kernel)

private def box19941_24_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram38_right.bind (run row19941Orientation.signs 32 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b6714371726172302130321074ba71ba42b5b26561b4b7a4215353626152653274b1b671637021306120321074ba71ba60b42153605254b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_24_gram40_run0 : Option (Grid 12) := box19941_24_gram40_run0Rows.map Grid.ofRows
private theorem box19941_24_gram40_run0_eq : (box19941_24_gram38_right.bind (run row19941Orientation.signs 32 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b6714371726172302130321074ba71ba42b5b26561b4b7a4215353626152653274b1b671637021306120321074ba71ba60b42153605254b153b143b150b140b1b671b251b731b031)) = box19941_24_gram40_run0 := by decide +kernel

private def box19941_24_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram40_run0.bind (run row19941Orientation.signs 28 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b671437172617230))).map Grid.toRows)
private def box19941_24_gram40_run32 : Option (Grid 12) := box19941_24_gram40_run32Rows.map Grid.ofRows
private theorem box19941_24_gram40_run32_eq : (box19941_24_gram40_run0.bind (run row19941Orientation.signs 28 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b671437172617230)) = box19941_24_gram40_run32 := by decide +kernel

private theorem box19941_24_gram40_run : box19941_24_gram38_right.bind (run row19941Orientation.signs 60 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b6714371726172302130321074ba71ba42b5b26561b4b7a4215353626152653274b1b671637021306120321074ba71ba60b42153605254b153b143b150b140b1b671b251b731b031) = box19941_24_gram40_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b6714371726172302130321074ba71ba42b5b26561b4b7a4215353626152653274b1b671637021306120321074ba71ba60b42153605254b153b143b150b140b1b671b251b731b031 box19941_24_gram40_run0_eq (box19941_24_gram40_run32_eq)

def box19941_24_gram40 : Tree 12 := .close 60 0x809480739062605240b160717031502184b02130321071ba61b4b7a49274976487b3b07321539243536274b164b160b1b6714371726172302130321074ba71ba42b5b26561b4b7a4215353626152653274b1b671637021306120321074ba71ba60b42153605254b153b143b150b140b1b671b251b731b031
private theorem box19941_24_gram40_checked : box19941_24_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram38_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram40_run (by decide +kernel)

def box19941_24_gram38 : Tree 12 := .split 10 0x61526532637060b161b464b1b671703171baa1b4 1 11 (43633568092962) box19941_24_gram39 box19941_24_gram40
private theorem box19941_24_gram38_checked : box19941_24_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram37_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram38_run box19941_24_gram38_left_eq box19941_24_gram38_right_eq box19941_24_gram39_checked box19941_24_gram40_checked

private def box19941_24_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram37_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_24_gram41_run0 : Option (Grid 12) := box19941_24_gram41_run0Rows.map Grid.ofRows
private theorem box19941_24_gram41_run0_eq : (box19941_24_gram37_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_24_gram41_run0 := by decide +kernel

private theorem box19941_24_gram41_run : box19941_24_gram37_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_24_gram41_run0 :=
  box19941_24_gram41_run0_eq

def box19941_24_gram41 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_24_gram41_checked : box19941_24_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram41_run (by decide +kernel)

def box19941_24_gram37 : Tree 12 := .split 9 0x5021213032102153b073b652b25121303210 4 11 (60678974701466) box19941_24_gram38 box19941_24_gram41
private theorem box19941_24_gram37_checked : box19941_24_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram37_run box19941_24_gram37_left_eq box19941_24_gram37_right_eq box19941_24_gram38_checked box19941_24_gram41_checked

def box19941_24_gram35 : Tree 12 := .split 11 0x703174ba71baa1b470b4215354b153b1b051b731b031 3 11 (-151587809946826) box19941_24_gram36 box19941_24_gram37
private theorem box19941_24_gram35_checked : box19941_24_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram29_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram35_run box19941_24_gram35_left_eq box19941_24_gram35_right_eq box19941_24_gram36_checked box19941_24_gram37_checked

def box19941_24_gram29 : Tree 12 := .split 1 0x74ba 1 11 (37951765890127) box19941_24_gram30 box19941_24_gram35
private theorem box19941_24_gram29_checked : box19941_24_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram15_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram29_run box19941_24_gram29_left_eq box19941_24_gram29_right_eq box19941_24_gram30_checked box19941_24_gram35_checked

def box19941_24_gram15 : Tree 12 := .split 1 0xb731 4 11 (49315370295797) box19941_24_gram16 box19941_24_gram29
private theorem box19941_24_gram15_checked : box19941_24_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram15_run box19941_24_gram15_left_eq box19941_24_gram15_right_eq box19941_24_gram16_checked box19941_24_gram29_checked

private theorem box19941_24_gram42_run : box19941_24_gram14_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram14_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram14_right

private def box19941_24_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram14_right 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram42_left : Option (Grid 12) := box19941_24_gram42_leftRows.map Grid.ofRows
private theorem box19941_24_gram42_left_eq : splitChild? row19941Orientation.signs box19941_24_gram14_right 0 0 4 11 (49315370295797) false = box19941_24_gram42_left := by decide +kernel

private def box19941_24_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram14_right 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram42_right : Option (Grid 12) := box19941_24_gram42_rightRows.map Grid.ofRows
private theorem box19941_24_gram42_right_eq : splitChild? row19941Orientation.signs box19941_24_gram14_right 0 0 4 11 (49315370295797) true = box19941_24_gram42_right := by decide +kernel

private theorem box19941_24_gram43_run : box19941_24_gram42_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram42_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram42_left

private def box19941_24_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram42_left 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram43_left : Option (Grid 12) := box19941_24_gram43_leftRows.map Grid.ofRows
private theorem box19941_24_gram43_left_eq : splitChild? row19941Orientation.signs box19941_24_gram42_left 0 0 1 11 (60678974701466) false = box19941_24_gram43_left := by decide +kernel

private def box19941_24_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram42_left 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram43_right : Option (Grid 12) := box19941_24_gram43_rightRows.map Grid.ofRows
private theorem box19941_24_gram43_right_eq : splitChild? row19941Orientation.signs box19941_24_gram42_left 0 0 1 11 (60678974701466) true = box19941_24_gram43_right := by decide +kernel

private def box19941_24_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram43_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_24_gram44_run0 : Option (Grid 12) := box19941_24_gram44_run0Rows.map Grid.ofRows
private theorem box19941_24_gram44_run0_eq : (box19941_24_gram43_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353626532213063203210215321303210215353b1)) = box19941_24_gram44_run0 := by decide +kernel

private theorem box19941_24_gram44_run : box19941_24_gram43_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353626532213063203210215321303210215353b1) = box19941_24_gram44_run0 :=
  box19941_24_gram44_run0_eq

def box19941_24_gram44 : Tree 12 := .close 24 0x1053536250212130321021535362213032102153536221303210215353626532213063203210215321303210215353b1
private theorem box19941_24_gram44_checked : box19941_24_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram43_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram44_run (by decide +kernel)

private def box19941_24_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram43_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram45_run0 : Option (Grid 12) := box19941_24_gram45_run0Rows.map Grid.ofRows
private theorem box19941_24_gram45_run0_eq : (box19941_24_gram43_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram45_run0 := by decide +kernel

private theorem box19941_24_gram45_run : box19941_24_gram43_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram45_run0 :=
  box19941_24_gram45_run0_eq

def box19941_24_gram45 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram45_checked : box19941_24_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram45_run (by decide +kernel)

def box19941_24_gram43 : Tree 12 := .split 0 0x0 1 11 (60678974701466) box19941_24_gram44 box19941_24_gram45
private theorem box19941_24_gram43_checked : box19941_24_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram42_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram43_run box19941_24_gram43_left_eq box19941_24_gram43_right_eq box19941_24_gram44_checked box19941_24_gram45_checked

private theorem box19941_24_gram46_run : box19941_24_gram42_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram42_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram42_right

private def box19941_24_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram42_right 0 0 1 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram46_left : Option (Grid 12) := box19941_24_gram46_leftRows.map Grid.ofRows
private theorem box19941_24_gram46_left_eq : splitChild? row19941Orientation.signs box19941_24_gram42_right 0 0 1 11 (60678974701466) false = box19941_24_gram46_left := by decide +kernel

private def box19941_24_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram42_right 0 0 1 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram46_right : Option (Grid 12) := box19941_24_gram46_rightRows.map Grid.ofRows
private theorem box19941_24_gram46_right_eq : splitChild? row19941Orientation.signs box19941_24_gram42_right 0 0 1 11 (60678974701466) true = box19941_24_gram46_right := by decide +kernel

private def box19941_24_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram46_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1))).map Grid.toRows)
private def box19941_24_gram47_run0 : Option (Grid 12) := box19941_24_gram47_run0Rows.map Grid.ofRows
private theorem box19941_24_gram47_run0_eq : (box19941_24_gram46_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1)) = box19941_24_gram47_run0 := by decide +kernel

private theorem box19941_24_gram47_run : box19941_24_gram46_left.bind (run row19941Orientation.signs 24 0x1053536250212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1) = box19941_24_gram47_run0 :=
  box19941_24_gram47_run0_eq

def box19941_24_gram47 : Tree 12 := .close 24 0x1053536250212130321021535362213032102153536221303210215353622130321021536532213063203210215353b1
private theorem box19941_24_gram47_checked : box19941_24_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram47_run (by decide +kernel)

private def box19941_24_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram46_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram48_run0 : Option (Grid 12) := box19941_24_gram48_run0Rows.map Grid.ofRows
private theorem box19941_24_gram48_run0_eq : (box19941_24_gram46_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram48_run0 := by decide +kernel

private theorem box19941_24_gram48_run : box19941_24_gram46_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram48_run0 :=
  box19941_24_gram48_run0_eq

def box19941_24_gram48 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram48_checked : box19941_24_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram48_run (by decide +kernel)

def box19941_24_gram46 : Tree 12 := .split 0 0x0 1 11 (60678974701466) box19941_24_gram47 box19941_24_gram48
private theorem box19941_24_gram46_checked : box19941_24_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram42_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram46_run box19941_24_gram46_left_eq box19941_24_gram46_right_eq box19941_24_gram47_checked box19941_24_gram48_checked

def box19941_24_gram42 : Tree 12 := .split 0 0x0 4 11 (49315370295797) box19941_24_gram43 box19941_24_gram46
private theorem box19941_24_gram42_checked : box19941_24_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram42_run box19941_24_gram42_left_eq box19941_24_gram42_right_eq box19941_24_gram43_checked box19941_24_gram46_checked

def box19941_24_gram14 : Tree 12 := .split 1 0x93b8 1 11 (49315370295797) box19941_24_gram15 box19941_24_gram42
theorem box19941_24_gram14_checked : box19941_24_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram14_run box19941_24_gram14_left_eq box19941_24_gram14_right_eq box19941_24_gram15_checked box19941_24_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
