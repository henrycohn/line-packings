module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251))).map Grid.toRows)
private def box19941_13_gram18_run0 : Option (Grid 12) := box19941_13_gram18_run0Rows.map Grid.ofRows
private theorem box19941_13_gram18_run0_eq : (box19941_13_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251)) = box19941_13_gram18_run0 := by decide +kernel

private theorem box19941_13_gram18_run : box19941_13_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251) = box19941_13_gram18_run0 :=
  box19941_13_gram18_run0_eq

private def box19941_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram18_run0 0 0 3 11 (-136710626180801) false).map Grid.toRows)
private def box19941_13_gram18_left : Option (Grid 12) := box19941_13_gram18_leftRows.map Grid.ofRows
private theorem box19941_13_gram18_left_eq : splitChild? row19941Orientation.signs box19941_13_gram18_run0 0 0 3 11 (-136710626180801) false = box19941_13_gram18_left := by decide +kernel

private def box19941_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram18_run0 0 0 3 11 (-136710626180801) true).map Grid.toRows)
private def box19941_13_gram18_right : Option (Grid 12) := box19941_13_gram18_rightRows.map Grid.ofRows
private theorem box19941_13_gram18_right_eq : splitChild? row19941Orientation.signs box19941_13_gram18_run0 0 0 3 11 (-136710626180801) true = box19941_13_gram18_right := by decide +kernel

private def box19941_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram18_left.bind (run row19941Orientation.signs 8 0xb073708393b887b381b3b671b731b031))).map Grid.toRows)
private def box19941_13_gram19_run0 : Option (Grid 12) := box19941_13_gram19_run0Rows.map Grid.ofRows
private theorem box19941_13_gram19_run0_eq : (box19941_13_gram18_left.bind (run row19941Orientation.signs 8 0xb073708393b887b381b3b671b731b031)) = box19941_13_gram19_run0 := by decide +kernel

private theorem box19941_13_gram19_run : box19941_13_gram18_left.bind (run row19941Orientation.signs 8 0xb073708393b887b381b3b671b731b031) = box19941_13_gram19_run0 :=
  box19941_13_gram19_run0_eq

private def box19941_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram19_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram19_left : Option (Grid 12) := box19941_13_gram19_leftRows.map Grid.ofRows
private theorem box19941_13_gram19_left_eq : splitChild? row19941Orientation.signs box19941_13_gram19_run0 0 0 4 11 (43826215105809) false = box19941_13_gram19_left := by decide +kernel

private def box19941_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram19_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram19_right : Option (Grid 12) := box19941_13_gram19_rightRows.map Grid.ofRows
private theorem box19941_13_gram19_right_eq : splitChild? row19941Orientation.signs box19941_13_gram19_run0 0 0 4 11 (43826215105809) true = box19941_13_gram19_right := by decide +kernel

private theorem box19941_13_gram20_run : box19941_13_gram19_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram19_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram19_left

private def box19941_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram19_left 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram20_left : Option (Grid 12) := box19941_13_gram20_leftRows.map Grid.ofRows
private theorem box19941_13_gram20_left_eq : splitChild? row19941Orientation.signs box19941_13_gram19_left 0 0 1 11 (32215663721435) false = box19941_13_gram20_left := by decide +kernel

private def box19941_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram19_left 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram20_right : Option (Grid 12) := box19941_13_gram20_rightRows.map Grid.ofRows
private theorem box19941_13_gram20_right_eq : splitChild? row19941Orientation.signs box19941_13_gram19_left 0 0 1 11 (32215663721435) true = box19941_13_gram20_right := by decide +kernel

private def box19941_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram20_left.bind (run row19941Orientation.signs 9 0x81b04310b65254b142b140b1b251b731b031))).map Grid.toRows)
private def box19941_13_gram21_run0 : Option (Grid 12) := box19941_13_gram21_run0Rows.map Grid.ofRows
private theorem box19941_13_gram21_run0_eq : (box19941_13_gram20_left.bind (run row19941Orientation.signs 9 0x81b04310b65254b142b140b1b251b731b031)) = box19941_13_gram21_run0 := by decide +kernel

private theorem box19941_13_gram21_run : box19941_13_gram20_left.bind (run row19941Orientation.signs 9 0x81b04310b65254b142b140b1b251b731b031) = box19941_13_gram21_run0 :=
  box19941_13_gram21_run0_eq

private def box19941_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram21_run0 0 0 3 11 (-148321177565175) false).map Grid.toRows)
private def box19941_13_gram21_left : Option (Grid 12) := box19941_13_gram21_leftRows.map Grid.ofRows
private theorem box19941_13_gram21_left_eq : splitChild? row19941Orientation.signs box19941_13_gram21_run0 0 0 3 11 (-148321177565175) false = box19941_13_gram21_left := by decide +kernel

private def box19941_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram21_run0 0 0 3 11 (-148321177565175) true).map Grid.toRows)
private def box19941_13_gram21_right : Option (Grid 12) := box19941_13_gram21_rightRows.map Grid.ofRows
private theorem box19941_13_gram21_right_eq : splitChild? row19941Orientation.signs box19941_13_gram21_run0 0 0 3 11 (-148321177565175) true = box19941_13_gram21_right := by decide +kernel

private def box19941_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram21_left.bind (run row19941Orientation.signs 30 0x80949062605260b19041502184b061b491842153924342b1b671b251803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram22_run0 : Option (Grid 12) := box19941_13_gram22_run0Rows.map Grid.ofRows
private theorem box19941_13_gram22_run0_eq : (box19941_13_gram21_left.bind (run row19941Orientation.signs 30 0x80949062605260b19041502184b061b491842153924342b1b671b251803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031)) = box19941_13_gram22_run0 := by decide +kernel

private theorem box19941_13_gram22_run : box19941_13_gram21_left.bind (run row19941Orientation.signs 30 0x80949062605260b19041502184b061b491842153924342b1b671b251803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031) = box19941_13_gram22_run0 :=
  box19941_13_gram22_run0_eq

def box19941_13_gram22 : Tree 12 := .close 30 0x80949062605260b19041502184b061b491842153924342b1b671b251803184b064b061b02130321093b881b34253215353b143b140b1b671b731b031
private theorem box19941_13_gram22_checked : box19941_13_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram22_run (by decide +kernel)

private def box19941_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram21_right.bind (run row19941Orientation.signs 18 0x81308094906260b184b061b490839243b671803164b061b093b881b34253b94343b1b031))).map Grid.toRows)
private def box19941_13_gram23_run0 : Option (Grid 12) := box19941_13_gram23_run0Rows.map Grid.ofRows
private theorem box19941_13_gram23_run0_eq : (box19941_13_gram21_right.bind (run row19941Orientation.signs 18 0x81308094906260b184b061b490839243b671803164b061b093b881b34253b94343b1b031)) = box19941_13_gram23_run0 := by decide +kernel

private theorem box19941_13_gram23_run : box19941_13_gram21_right.bind (run row19941Orientation.signs 18 0x81308094906260b184b061b490839243b671803164b061b093b881b34253b94343b1b031) = box19941_13_gram23_run0 :=
  box19941_13_gram23_run0_eq

def box19941_13_gram23 : Tree 12 := .close 18 0x81308094906260b184b061b490839243b671803164b061b093b881b34253b94343b1b031
private theorem box19941_13_gram23_checked : box19941_13_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram23_run (by decide +kernel)

def box19941_13_gram21 : Tree 12 := .split 9 0x81b04310b65254b142b140b1b251b731b031 3 11 (-148321177565175) box19941_13_gram22 box19941_13_gram23
private theorem box19941_13_gram21_checked : box19941_13_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram21_run box19941_13_gram21_left_eq box19941_13_gram21_right_eq box19941_13_gram22_checked box19941_13_gram23_checked

private def box19941_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram20_right.bind (run row19941Orientation.signs 5 0xa1b4b07354b170b1b731))).map Grid.toRows)
private def box19941_13_gram24_run0 : Option (Grid 12) := box19941_13_gram24_run0Rows.map Grid.ofRows
private theorem box19941_13_gram24_run0_eq : (box19941_13_gram20_right.bind (run row19941Orientation.signs 5 0xa1b4b07354b170b1b731)) = box19941_13_gram24_run0 := by decide +kernel

private theorem box19941_13_gram24_run : box19941_13_gram20_right.bind (run row19941Orientation.signs 5 0xa1b4b07354b170b1b731) = box19941_13_gram24_run0 :=
  box19941_13_gram24_run0_eq

private def box19941_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram24_run0 0 0 3 11 (-148321177565175) false).map Grid.toRows)
private def box19941_13_gram24_left : Option (Grid 12) := box19941_13_gram24_leftRows.map Grid.ofRows
private theorem box19941_13_gram24_left_eq : splitChild? row19941Orientation.signs box19941_13_gram24_run0 0 0 3 11 (-148321177565175) false = box19941_13_gram24_left := by decide +kernel

private def box19941_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram24_run0 0 0 3 11 (-148321177565175) true).map Grid.toRows)
private def box19941_13_gram24_right : Option (Grid 12) := box19941_13_gram24_rightRows.map Grid.ofRows
private theorem box19941_13_gram24_right_eq : splitChild? row19941Orientation.signs box19941_13_gram24_run0 0 0 3 11 (-148321177565175) true = box19941_13_gram24_right := by decide +kernel

private def box19941_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram24_left.bind (run row19941Orientation.signs 32 0x215360522130321060b491842153b671502184b0213061203210a08771838173215360b140b12130321061b4a0b4a8b387b381b3b073215364b1a3b153b170b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram25_run0 : Option (Grid 12) := box19941_13_gram25_run0Rows.map Grid.ofRows
private theorem box19941_13_gram25_run0_eq : (box19941_13_gram24_left.bind (run row19941Orientation.signs 32 0x215360522130321060b491842153b671502184b0213061203210a08771838173215360b140b12130321061b4a0b4a8b387b381b3b073215364b1a3b153b170b1b671b731b031)) = box19941_13_gram25_run0 := by decide +kernel

private def box19941_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram25_run0.bind (run row19941Orientation.signs 3 0x215360522130))).map Grid.toRows)
private def box19941_13_gram25_run32 : Option (Grid 12) := box19941_13_gram25_run32Rows.map Grid.ofRows
private theorem box19941_13_gram25_run32_eq : (box19941_13_gram25_run0.bind (run row19941Orientation.signs 3 0x215360522130)) = box19941_13_gram25_run32 := by decide +kernel

private theorem box19941_13_gram25_run : box19941_13_gram24_left.bind (run row19941Orientation.signs 35 0x215360522130321060b491842153b671502184b0213061203210a08771838173215360b140b12130321061b4a0b4a8b387b381b3b073215364b1a3b153b170b1b671b731b031) = box19941_13_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x215360522130321060b491842153b671502184b0213061203210a08771838173215360b140b12130321061b4a0b4a8b387b381b3b073215364b1a3b153b170b1b671b731b031 box19941_13_gram25_run0_eq (box19941_13_gram25_run32_eq)

private def box19941_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram25_run32 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram25_left : Option (Grid 12) := box19941_13_gram25_leftRows.map Grid.ofRows
private theorem box19941_13_gram25_left_eq : splitChild? row19941Orientation.signs box19941_13_gram25_run32 0 0 4 11 (32215663721435) false = box19941_13_gram25_left := by decide +kernel

private def box19941_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram25_run32 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram25_right : Option (Grid 12) := box19941_13_gram25_rightRows.map Grid.ofRows
private theorem box19941_13_gram25_right_eq : splitChild? row19941Orientation.signs box19941_13_gram25_run32 0 0 4 11 (32215663721435) true = box19941_13_gram25_right := by decide +kernel

private def box19941_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram25_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b671b961612061b460b49184b652605264b1b671b251502184b06120))).map Grid.toRows)
private def box19941_13_gram26_run0 : Option (Grid 12) := box19941_13_gram26_run0Rows.map Grid.ofRows
private theorem box19941_13_gram26_run0_eq : (box19941_13_gram25_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b671b961612061b460b49184b652605264b1b671b251502184b06120)) = box19941_13_gram26_run0 := by decide +kernel

private theorem box19941_13_gram26_run : box19941_13_gram25_left.bind (run row19941Orientation.signs 19 0x80949062923193b860b4b671b961612061b460b49184b652605264b1b671b251502184b06120) = box19941_13_gram26_run0 :=
  box19941_13_gram26_run0_eq

def box19941_13_gram26 : Tree 12 := .close 19 0x80949062923193b860b4b671b961612061b460b49184b652605264b1b671b251502184b06120
private theorem box19941_13_gram26_checked : box19941_13_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram26_run (by decide +kernel)

private def box19941_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram25_right.bind (run row19941Orientation.signs 32 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b163b1a0b1b671a051923184b06120431075ba74ba71ba93b8a5b4a1b461b460b49184b652605264b154b143b140b1b671b251b9419031502184b0213061203210))).map Grid.toRows)
private def box19941_13_gram27_run0 : Option (Grid 12) := box19941_13_gram27_run0Rows.map Grid.ofRows
private theorem box19941_13_gram27_run0_eq : (box19941_13_gram25_right.bind (run row19941Orientation.signs 32 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b163b1a0b1b671a051923184b06120431075ba74ba71ba93b8a5b4a1b461b460b49184b652605264b154b143b140b1b671b251b9419031502184b0213061203210)) = box19941_13_gram27_run0 := by decide +kernel

private def box19941_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram27_run0.bind (run row19941Orientation.signs 32 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b1))).map Grid.toRows)
private def box19941_13_gram27_run32 : Option (Grid 12) := box19941_13_gram27_run32Rows.map Grid.ofRows
private theorem box19941_13_gram27_run32_eq : (box19941_13_gram27_run0.bind (run row19941Orientation.signs 32 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b1)) = box19941_13_gram27_run32 := by decide +kernel

private def box19941_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram27_run32.bind (run row19941Orientation.signs 5 0x10939173975395439143))).map Grid.toRows)
private def box19941_13_gram27_run64 : Option (Grid 12) := box19941_13_gram27_run64Rows.map Grid.ofRows
private theorem box19941_13_gram27_run64_eq : (box19941_13_gram27_run32.bind (run row19941Orientation.signs 5 0x10939173975395439143)) = box19941_13_gram27_run64 := by decide +kernel

private theorem box19941_13_gram27_run : box19941_13_gram25_right.bind (run row19941Orientation.signs 69 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b163b1a0b1b671a051923184b06120431075ba74ba71ba93b8a5b4a1b461b460b49184b652605264b154b143b140b1b671b251b9419031502184b0213061203210) = box19941_13_gram27_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b163b1a0b1b671a051923184b06120431075ba74ba71ba93b8a5b4a1b461b460b49184b652605264b154b143b140b1b671b251b9419031502184b0213061203210 box19941_13_gram27_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b1 box19941_13_gram27_run32_eq (box19941_13_gram27_run64_eq))

def box19941_13_gram27 : Tree 12 := .close 69 0x109391739753954391439062953292719761726193415341953143909130612093b861b460b4906260b192a1b680b940a940a2b5b26561b4a0b486949184908497649062653274b164b163b1a0b1b671a051923184b06120431075ba74ba71ba93b8a5b4a1b461b460b49184b652605264b154b143b140b1b671b251b9419031502184b0213061203210
private theorem box19941_13_gram27_checked : box19941_13_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram27_run (by decide +kernel)

def box19941_13_gram25 : Tree 12 := .split 35 0x215360522130321060b491842153b671502184b0213061203210a08771838173215360b140b12130321061b4a0b4a8b387b381b3b073215364b1a3b153b170b1b671b731b031 4 11 (32215663721435) box19941_13_gram26 box19941_13_gram27
private theorem box19941_13_gram25_checked : box19941_13_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram25_run box19941_13_gram25_left_eq box19941_13_gram25_right_eq box19941_13_gram26_checked box19941_13_gram27_checked

private def box19941_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram24_right.bind (run row19941Orientation.signs 22 0xb680b6408694b652605265326351b251803164b061b081b36052653250b1b67184b081b0652050b440b1b031))).map Grid.toRows)
private def box19941_13_gram28_run0 : Option (Grid 12) := box19941_13_gram28_run0Rows.map Grid.ofRows
private theorem box19941_13_gram28_run0_eq : (box19941_13_gram24_right.bind (run row19941Orientation.signs 22 0xb680b6408694b652605265326351b251803164b061b081b36052653250b1b67184b081b0652050b440b1b031)) = box19941_13_gram28_run0 := by decide +kernel

private theorem box19941_13_gram28_run : box19941_13_gram24_right.bind (run row19941Orientation.signs 22 0xb680b6408694b652605265326351b251803164b061b081b36052653250b1b67184b081b0652050b440b1b031) = box19941_13_gram28_run0 :=
  box19941_13_gram28_run0_eq

def box19941_13_gram28 : Tree 12 := .close 22 0xb680b6408694b652605265326351b251803164b061b081b36052653250b1b67184b081b0652050b440b1b031
private theorem box19941_13_gram28_checked : box19941_13_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram28_run (by decide +kernel)

def box19941_13_gram24 : Tree 12 := .split 5 0xa1b4b07354b170b1b731 3 11 (-148321177565175) box19941_13_gram25 box19941_13_gram28
private theorem box19941_13_gram24_checked : box19941_13_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram24_run box19941_13_gram24_left_eq box19941_13_gram24_right_eq box19941_13_gram25_checked box19941_13_gram28_checked

def box19941_13_gram20 : Tree 12 := .split 0 0x0 1 11 (32215663721435) box19941_13_gram21 box19941_13_gram24
private theorem box19941_13_gram20_checked : box19941_13_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram20_run box19941_13_gram20_left_eq box19941_13_gram20_right_eq box19941_13_gram21_checked box19941_13_gram24_checked

private def box19941_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram19_right.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653285b1657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_13_gram29_run0 : Option (Grid 12) := box19941_13_gram29_run0Rows.map Grid.ofRows
private theorem box19941_13_gram29_run0_eq : (box19941_13_gram19_right.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653285b1657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1)) = box19941_13_gram29_run0 := by decide +kernel

private def box19941_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram29_run0.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_13_gram29_run32 : Option (Grid 12) := box19941_13_gram29_run32Rows.map Grid.ofRows
private theorem box19941_13_gram29_run32_eq : (box19941_13_gram29_run0.bind (run row19941Orientation.signs 1 0x6375)) = box19941_13_gram29_run32 := by decide +kernel

private theorem box19941_13_gram29_run : box19941_13_gram19_right.bind (run row19941Orientation.signs 33 0x637565326375653263756532637565326375653285b1657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1) = box19941_13_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x637565326375653263756532637565326375653285b1657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1 box19941_13_gram29_run0_eq (box19941_13_gram29_run32_eq)

private def box19941_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram29_run32 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram29_left : Option (Grid 12) := box19941_13_gram29_leftRows.map Grid.ofRows
private theorem box19941_13_gram29_left_eq : splitChild? row19941Orientation.signs box19941_13_gram29_run32 0 0 4 11 (55436766490183) false = box19941_13_gram29_left := by decide +kernel

private def box19941_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram29_run32 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram29_right : Option (Grid 12) := box19941_13_gram29_rightRows.map Grid.ofRows
private theorem box19941_13_gram29_right_eq : splitChild? row19941Orientation.signs box19941_13_gram29_run32 0 0 4 11 (55436766490183) true = box19941_13_gram29_right := by decide +kernel

private def box19941_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram29_left.bind (run row19941Orientation.signs 32 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b486946152653264b1b67184b075ba649885b784968675637571b4869487b3b07361536152653264b1b7a1b67184b075ba71ba6375a1b4b7a461536152653274b140b1))).map Grid.toRows)
private def box19941_13_gram30_run0 : Option (Grid 12) := box19941_13_gram30_run0Rows.map Grid.ofRows
private theorem box19941_13_gram30_run0_eq : (box19941_13_gram29_left.bind (run row19941Orientation.signs 32 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b486946152653264b1b67184b075ba649885b784968675637571b4869487b3b07361536152653264b1b7a1b67184b075ba71ba6375a1b4b7a461536152653274b140b1)) = box19941_13_gram30_run0 := by decide +kernel

private def box19941_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram30_run0.bind (run row19941Orientation.signs 18 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b48694))).map Grid.toRows)
private def box19941_13_gram30_run32 : Option (Grid 12) := box19941_13_gram30_run32Rows.map Grid.ofRows
private theorem box19941_13_gram30_run32_eq : (box19941_13_gram30_run0.bind (run row19941Orientation.signs 18 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b48694)) = box19941_13_gram30_run32 := by decide +kernel

private theorem box19941_13_gram30_run : box19941_13_gram29_left.bind (run row19941Orientation.signs 50 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b486946152653264b1b67184b075ba649885b784968675637571b4869487b3b07361536152653264b1b7a1b67184b075ba71ba6375a1b4b7a461536152653274b140b1) = box19941_13_gram30_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b486946152653264b1b67184b075ba649885b784968675637571b4869487b3b07361536152653264b1b7a1b67184b075ba71ba6375a1b4b7a461536152653274b140b1 box19941_13_gram30_run0_eq (box19941_13_gram30_run32_eq)

def box19941_13_gram30 : Tree 12 := .close 50 0x5186857681768675876561b486946152653264b163b1b641649885b78496867561b486946152653264b1b67184b075ba649885b784968675637571b4869487b3b07361536152653264b1b7a1b67184b075ba71ba6375a1b4b7a461536152653274b140b1
private theorem box19941_13_gram30_checked : box19941_13_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram30_run (by decide +kernel)

private def box19941_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram29_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_13_gram31_run0 : Option (Grid 12) := box19941_13_gram31_run0Rows.map Grid.ofRows
private theorem box19941_13_gram31_run0_eq : (box19941_13_gram29_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4)) = box19941_13_gram31_run0 := by decide +kernel

private theorem box19941_13_gram31_run : box19941_13_gram29_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4) = box19941_13_gram31_run0 :=
  box19941_13_gram31_run0_eq

def box19941_13_gram31 : Tree 12 := .close 6 0xb174b17374b1b7a174baa1b4
private theorem box19941_13_gram31_checked : box19941_13_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram31_run (by decide +kernel)

def box19941_13_gram29 : Tree 12 := .split 33 0x637565326375653263756532637565326375653285b1657161b08173b67161b075ba87b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1 4 11 (55436766490183) box19941_13_gram30 box19941_13_gram31
private theorem box19941_13_gram29_checked : box19941_13_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram29_run box19941_13_gram29_left_eq box19941_13_gram29_right_eq box19941_13_gram30_checked box19941_13_gram31_checked

def box19941_13_gram19 : Tree 12 := .split 8 0xb073708393b887b381b3b671b731b031 4 11 (43826215105809) box19941_13_gram20 box19941_13_gram29
private theorem box19941_13_gram19_checked : box19941_13_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram19_run box19941_13_gram19_left_eq box19941_13_gram19_right_eq box19941_13_gram20_checked box19941_13_gram29_checked

private def box19941_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031))).map Grid.toRows)
private def box19941_13_gram32_run0 : Option (Grid 12) := box19941_13_gram32_run0Rows.map Grid.ofRows
private theorem box19941_13_gram32_run0_eq : (box19941_13_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031)) = box19941_13_gram32_run0 := by decide +kernel

private theorem box19941_13_gram32_run : box19941_13_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031) = box19941_13_gram32_run0 :=
  box19941_13_gram32_run0_eq

private def box19941_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram32_left : Option (Grid 12) := box19941_13_gram32_leftRows.map Grid.ofRows
private theorem box19941_13_gram32_left_eq : splitChild? row19941Orientation.signs box19941_13_gram32_run0 0 0 4 11 (43826215105809) false = box19941_13_gram32_left := by decide +kernel

private def box19941_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram32_right : Option (Grid 12) := box19941_13_gram32_rightRows.map Grid.ofRows
private theorem box19941_13_gram32_right_eq : splitChild? row19941Orientation.signs box19941_13_gram32_run0 0 0 4 11 (43826215105809) true = box19941_13_gram32_right := by decide +kernel

private theorem box19941_13_gram33_run : box19941_13_gram32_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram32_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram32_left

private def box19941_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_left 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram33_left : Option (Grid 12) := box19941_13_gram33_leftRows.map Grid.ofRows
private theorem box19941_13_gram33_left_eq : splitChild? row19941Orientation.signs box19941_13_gram32_left 0 0 3 11 (-125100074796427) false = box19941_13_gram33_left := by decide +kernel

private def box19941_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_left 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram33_right : Option (Grid 12) := box19941_13_gram33_rightRows.map Grid.ofRows
private theorem box19941_13_gram33_right_eq : splitChild? row19941Orientation.signs box19941_13_gram32_left 0 0 3 11 (-125100074796427) true = box19941_13_gram33_right := by decide +kernel

private def box19941_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram33_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
private def box19941_13_gram34_run0 : Option (Grid 12) := box19941_13_gram34_run0Rows.map Grid.ofRows
private theorem box19941_13_gram34_run0_eq : (box19941_13_gram33_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_13_gram34_run0 := by decide +kernel

private theorem box19941_13_gram34_run : box19941_13_gram33_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_13_gram34_run0 :=
  box19941_13_gram34_run0_eq

private def box19941_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram34_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram34_left : Option (Grid 12) := box19941_13_gram34_leftRows.map Grid.ofRows
private theorem box19941_13_gram34_left_eq : splitChild? row19941Orientation.signs box19941_13_gram34_run0 0 0 1 11 (32215663721435) false = box19941_13_gram34_left := by decide +kernel

private def box19941_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram34_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram34_right : Option (Grid 12) := box19941_13_gram34_rightRows.map Grid.ofRows
private theorem box19941_13_gram34_right_eq : splitChild? row19941Orientation.signs box19941_13_gram34_run0 0 0 1 11 (32215663721435) true = box19941_13_gram34_right := by decide +kernel

private def box19941_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram34_left.bind (run row19941Orientation.signs 32 0xb65265325341b69063904390b980b9409340b240324093b860944293b9439043906293b89083b94392436052803164b093b850b481b34253b94354b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram35_run0 : Option (Grid 12) := box19941_13_gram35_run0Rows.map Grid.ofRows
private theorem box19941_13_gram35_run0_eq : (box19941_13_gram34_left.bind (run row19941Orientation.signs 32 0xb65265325341b69063904390b980b9409340b240324093b860944293b9439043906293b89083b94392436052803164b093b850b481b34253b94354b143b142b140b1b671b731b031)) = box19941_13_gram35_run0 := by decide +kernel

private def box19941_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram35_run0.bind (run row19941Orientation.signs 4 0xb65265325341b690))).map Grid.toRows)
private def box19941_13_gram35_run32 : Option (Grid 12) := box19941_13_gram35_run32Rows.map Grid.ofRows
private theorem box19941_13_gram35_run32_eq : (box19941_13_gram35_run0.bind (run row19941Orientation.signs 4 0xb65265325341b690)) = box19941_13_gram35_run32 := by decide +kernel

private theorem box19941_13_gram35_run : box19941_13_gram34_left.bind (run row19941Orientation.signs 36 0xb65265325341b69063904390b980b9409340b240324093b860944293b9439043906293b89083b94392436052803164b093b850b481b34253b94354b143b142b140b1b671b731b031) = box19941_13_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb65265325341b69063904390b980b9409340b240324093b860944293b9439043906293b89083b94392436052803164b093b850b481b34253b94354b143b142b140b1b671b731b031 box19941_13_gram35_run0_eq (box19941_13_gram35_run32_eq)

def box19941_13_gram35 : Tree 12 := .close 36 0xb65265325341b69063904390b980b9409340b240324093b860944293b9439043906293b89083b94392436052803164b093b850b481b34253b94354b143b142b140b1b671b731b031
private theorem box19941_13_gram35_checked : box19941_13_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram35_run (by decide +kernel)

private def box19941_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram34_right.bind (run row19941Orientation.signs 30 0x9043906260526532603263b19031b640321093b82153b94392439143b6526052653250b143515341b21093b850b44253b94354b143b140b1b051b031))).map Grid.toRows)
private def box19941_13_gram36_run0 : Option (Grid 12) := box19941_13_gram36_run0Rows.map Grid.ofRows
private theorem box19941_13_gram36_run0_eq : (box19941_13_gram34_right.bind (run row19941Orientation.signs 30 0x9043906260526532603263b19031b640321093b82153b94392439143b6526052653250b143515341b21093b850b44253b94354b143b140b1b051b031)) = box19941_13_gram36_run0 := by decide +kernel

private theorem box19941_13_gram36_run : box19941_13_gram34_right.bind (run row19941Orientation.signs 30 0x9043906260526532603263b19031b640321093b82153b94392439143b6526052653250b143515341b21093b850b44253b94354b143b140b1b051b031) = box19941_13_gram36_run0 :=
  box19941_13_gram36_run0_eq

def box19941_13_gram36 : Tree 12 := .close 30 0x9043906260526532603263b19031b640321093b82153b94392439143b6526052653250b143515341b21093b850b44253b94354b143b140b1b051b031
private theorem box19941_13_gram36_checked : box19941_13_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram36_run (by decide +kernel)

def box19941_13_gram34 : Tree 12 := .split 1 0x93b8 1 11 (32215663721435) box19941_13_gram35 box19941_13_gram36
private theorem box19941_13_gram34_checked : box19941_13_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram34_run box19941_13_gram34_left_eq box19941_13_gram34_right_eq box19941_13_gram35_checked box19941_13_gram36_checked

private def box19941_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram33_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_13_gram37_run0 : Option (Grid 12) := box19941_13_gram37_run0Rows.map Grid.ofRows
private theorem box19941_13_gram37_run0_eq : (box19941_13_gram33_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_13_gram37_run0 := by decide +kernel

private theorem box19941_13_gram37_run : box19941_13_gram33_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_13_gram37_run0 :=
  box19941_13_gram37_run0_eq

private def box19941_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram37_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram37_left : Option (Grid 12) := box19941_13_gram37_leftRows.map Grid.ofRows
private theorem box19941_13_gram37_left_eq : splitChild? row19941Orientation.signs box19941_13_gram37_run0 0 0 1 11 (32215663721435) false = box19941_13_gram37_left := by decide +kernel

private def box19941_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram37_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram37_right : Option (Grid 12) := box19941_13_gram37_rightRows.map Grid.ofRows
private theorem box19941_13_gram37_right_eq : splitChild? row19941Orientation.signs box19941_13_gram37_run0 0 0 1 11 (32215663721435) true = box19941_13_gram37_right := by decide +kernel

private def box19941_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram37_left.bind (run row19941Orientation.signs 26 0x8094908390626052653260326320321093b8b94392438031502142b021b093b884b381b34253b943b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_13_gram38_run0 : Option (Grid 12) := box19941_13_gram38_run0Rows.map Grid.ofRows
private theorem box19941_13_gram38_run0_eq : (box19941_13_gram37_left.bind (run row19941Orientation.signs 26 0x8094908390626052653260326320321093b8b94392438031502142b021b093b884b381b34253b943b05254b143b140b1b031b210)) = box19941_13_gram38_run0 := by decide +kernel

private theorem box19941_13_gram38_run : box19941_13_gram37_left.bind (run row19941Orientation.signs 26 0x8094908390626052653260326320321093b8b94392438031502142b021b093b884b381b34253b943b05254b143b140b1b031b210) = box19941_13_gram38_run0 :=
  box19941_13_gram38_run0_eq

def box19941_13_gram38 : Tree 12 := .close 26 0x8094908390626052653260326320321093b8b94392438031502142b021b093b884b381b34253b943b05254b143b140b1b031b210
private theorem box19941_13_gram38_checked : box19941_13_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram38_run (by decide +kernel)

private def box19941_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram37_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051))).map Grid.toRows)
private def box19941_13_gram39_run0 : Option (Grid 12) := box19941_13_gram39_run0Rows.map Grid.ofRows
private theorem box19941_13_gram39_run0_eq : (box19941_13_gram37_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051)) = box19941_13_gram39_run0 := by decide +kernel

private theorem box19941_13_gram39_run : box19941_13_gram37_right.bind (run row19941Orientation.signs 5 0xb43043b554b143b1b051) = box19941_13_gram39_run0 :=
  box19941_13_gram39_run0_eq

def box19941_13_gram39 : Tree 12 := .close 5 0xb43043b554b143b1b051
private theorem box19941_13_gram39_checked : box19941_13_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram39_run (by decide +kernel)

def box19941_13_gram37 : Tree 12 := .split 1 0xb031 1 11 (32215663721435) box19941_13_gram38 box19941_13_gram39
private theorem box19941_13_gram37_checked : box19941_13_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram37_run box19941_13_gram37_left_eq box19941_13_gram37_right_eq box19941_13_gram38_checked box19941_13_gram39_checked

def box19941_13_gram33 : Tree 12 := .split 0 0x0 3 11 (-125100074796427) box19941_13_gram34 box19941_13_gram37
private theorem box19941_13_gram33_checked : box19941_13_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram33_run box19941_13_gram33_left_eq box19941_13_gram33_right_eq box19941_13_gram34_checked box19941_13_gram37_checked

private theorem box19941_13_gram40_run : box19941_13_gram32_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram32_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram32_right

private def box19941_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_right 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram40_left : Option (Grid 12) := box19941_13_gram40_leftRows.map Grid.ofRows
private theorem box19941_13_gram40_left_eq : splitChild? row19941Orientation.signs box19941_13_gram32_right 0 0 3 11 (-125100074796427) false = box19941_13_gram40_left := by decide +kernel

private def box19941_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram32_right 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram40_right : Option (Grid 12) := box19941_13_gram40_rightRows.map Grid.ofRows
private theorem box19941_13_gram40_right_eq : splitChild? row19941Orientation.signs box19941_13_gram32_right 0 0 3 11 (-125100074796427) true = box19941_13_gram40_right := by decide +kernel

private def box19941_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram40_left.bind (run row19941Orientation.signs 7 0x43b074ba93b881b340b1b731b031))).map Grid.toRows)
private def box19941_13_gram41_run0 : Option (Grid 12) := box19941_13_gram41_run0Rows.map Grid.ofRows
private theorem box19941_13_gram41_run0_eq : (box19941_13_gram40_left.bind (run row19941Orientation.signs 7 0x43b074ba93b881b340b1b731b031)) = box19941_13_gram41_run0 := by decide +kernel

private theorem box19941_13_gram41_run : box19941_13_gram40_left.bind (run row19941Orientation.signs 7 0x43b074ba93b881b340b1b731b031) = box19941_13_gram41_run0 :=
  box19941_13_gram41_run0_eq

private def box19941_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram41_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram41_left : Option (Grid 12) := box19941_13_gram41_leftRows.map Grid.ofRows
private theorem box19941_13_gram41_left_eq : splitChild? row19941Orientation.signs box19941_13_gram41_run0 0 0 4 11 (55436766490183) false = box19941_13_gram41_left := by decide +kernel

private def box19941_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram41_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram41_right : Option (Grid 12) := box19941_13_gram41_rightRows.map Grid.ofRows
private theorem box19941_13_gram41_right_eq : splitChild? row19941Orientation.signs box19941_13_gram41_run0 0 0 4 11 (55436766490183) true = box19941_13_gram41_right := by decide +kernel

private def box19941_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram41_left.bind (run row19941Orientation.signs 32 0x637561526532637565326375653263756532637565326375653263756532637565326320605275ba50b4b07370b1b7a1b7a474b1a5b4a1b4b7a474b154b140b1))).map Grid.toRows)
private def box19941_13_gram42_run0 : Option (Grid 12) := box19941_13_gram42_run0Rows.map Grid.ofRows
private theorem box19941_13_gram42_run0_eq : (box19941_13_gram41_left.bind (run row19941Orientation.signs 32 0x637561526532637565326375653263756532637565326375653263756532637565326320605275ba50b4b07370b1b7a1b7a474b1a5b4a1b4b7a474b154b140b1)) = box19941_13_gram42_run0 := by decide +kernel

private theorem box19941_13_gram42_run : box19941_13_gram41_left.bind (run row19941Orientation.signs 32 0x637561526532637565326375653263756532637565326375653263756532637565326320605275ba50b4b07370b1b7a1b7a474b1a5b4a1b4b7a474b154b140b1) = box19941_13_gram42_run0 :=
  box19941_13_gram42_run0_eq

private def box19941_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram42_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram42_left : Option (Grid 12) := box19941_13_gram42_leftRows.map Grid.ofRows
private theorem box19941_13_gram42_left_eq : splitChild? row19941Orientation.signs box19941_13_gram42_run0 0 0 1 11 (32215663721435) false = box19941_13_gram42_left := by decide +kernel

private def box19941_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram42_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram42_right : Option (Grid 12) := box19941_13_gram42_rightRows.map Grid.ofRows
private theorem box19941_13_gram42_right_eq : splitChild? row19941Orientation.signs box19941_13_gram42_run0 0 0 1 11 (32215663721435) true = box19941_13_gram42_right := by decide +kernel

private def box19941_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram42_left.bind (run row19941Orientation.signs 32 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b9439543924360526532603285b172b142b1b7a1b671534164b03240b21075ba93b86375a1b450b495a484b381b371b34253b9436152653254b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_13_gram43_run0 : Option (Grid 12) := box19941_13_gram43_run0Rows.map Grid.ofRows
private theorem box19941_13_gram43_run0_eq : (box19941_13_gram42_left.bind (run row19941Orientation.signs 32 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b9439543924360526532603285b172b142b1b7a1b671534164b03240b21075ba93b86375a1b450b495a484b381b371b34253b9436152653254b143b142b140b1b671b731b031)) = box19941_13_gram43_run0 := by decide +kernel

private def box19941_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram43_run0.bind (run row19941Orientation.signs 21 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b94395439243))).map Grid.toRows)
private def box19941_13_gram43_run32 : Option (Grid 12) := box19941_13_gram43_run32Rows.map Grid.ofRows
private theorem box19941_13_gram43_run32_eq : (box19941_13_gram43_run0.bind (run row19941Orientation.signs 21 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b94395439243)) = box19941_13_gram43_run32 := by decide +kernel

private theorem box19941_13_gram43_run : box19941_13_gram42_left.bind (run row19941Orientation.signs 53 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b9439543924360526532603285b172b142b1b7a1b671534164b03240b21075ba93b86375a1b450b495a484b381b371b34253b9436152653254b143b142b140b1b671b731b031) = box19941_13_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b9439543924360526532603285b172b142b1b7a1b671534164b03240b21075ba93b86375a1b450b495a484b381b371b34253b9436152653254b143b142b140b1b671b731b031 box19941_13_gram43_run0_eq (box19941_13_gram43_run32_eq)

def box19941_13_gram43 : Tree 12 := .close 53 0x9563954353629532653263b161b0b640324093b8b69864984296927686959785867587b3b9439543924360526532603285b172b142b1b7a1b671534164b03240b21075ba93b86375a1b450b495a484b381b371b34253b9436152653254b143b142b140b1b671b731b031
private theorem box19941_13_gram43_checked : box19941_13_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram43_run (by decide +kernel)

private def box19941_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram42_right.bind (run row19941Orientation.signs 32 0x849784969785867564759765869487b384b397539543653285b1b7a14351534164b075ba74ba93b8637575b4a1b495a474b3b9436532a5b174b154b143b1b7a1b671b051b731))).map Grid.toRows)
private def box19941_13_gram44_run0 : Option (Grid 12) := box19941_13_gram44_run0Rows.map Grid.ofRows
private theorem box19941_13_gram44_run0_eq : (box19941_13_gram42_right.bind (run row19941Orientation.signs 32 0x849784969785867564759765869487b384b397539543653285b1b7a14351534164b075ba74ba93b8637575b4a1b495a474b3b9436532a5b174b154b143b1b7a1b671b051b731)) = box19941_13_gram44_run0 := by decide +kernel

private def box19941_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram44_run0.bind (run row19941Orientation.signs 3 0x849784969785))).map Grid.toRows)
private def box19941_13_gram44_run32 : Option (Grid 12) := box19941_13_gram44_run32Rows.map Grid.ofRows
private theorem box19941_13_gram44_run32_eq : (box19941_13_gram44_run0.bind (run row19941Orientation.signs 3 0x849784969785)) = box19941_13_gram44_run32 := by decide +kernel

private theorem box19941_13_gram44_run : box19941_13_gram42_right.bind (run row19941Orientation.signs 35 0x849784969785867564759765869487b384b397539543653285b1b7a14351534164b075ba74ba93b8637575b4a1b495a474b3b9436532a5b174b154b143b1b7a1b671b051b731) = box19941_13_gram44_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x849784969785867564759765869487b384b397539543653285b1b7a14351534164b075ba74ba93b8637575b4a1b495a474b3b9436532a5b174b154b143b1b7a1b671b051b731 box19941_13_gram44_run0_eq (box19941_13_gram44_run32_eq)

def box19941_13_gram44 : Tree 12 := .close 35 0x849784969785867564759765869487b384b397539543653285b1b7a14351534164b075ba74ba93b8637575b4a1b495a474b3b9436532a5b174b154b143b1b7a1b671b051b731
private theorem box19941_13_gram44_checked : box19941_13_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram44_run (by decide +kernel)

def box19941_13_gram42 : Tree 12 := .split 32 0x637561526532637565326375653263756532637565326375653263756532637565326320605275ba50b4b07370b1b7a1b7a474b1a5b4a1b4b7a474b154b140b1 1 11 (32215663721435) box19941_13_gram43 box19941_13_gram44
private theorem box19941_13_gram42_checked : box19941_13_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram42_run box19941_13_gram42_left_eq box19941_13_gram42_right_eq box19941_13_gram43_checked box19941_13_gram44_checked

private def box19941_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram41_right.bind (run row19941Orientation.signs 32 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b763756532b7a18031637550b487b371b38173b073653263756532b7a175ba637587b371b36532b7a16571703175ba71b370b1b7a174baa5b4a1b484b354b143b1))).map Grid.toRows)
private def box19941_13_gram45_run0 : Option (Grid 12) := box19941_13_gram45_run0Rows.map Grid.ofRows
private theorem box19941_13_gram45_run0_eq : (box19941_13_gram41_right.bind (run row19941Orientation.signs 32 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b763756532b7a18031637550b487b371b38173b073653263756532b7a175ba637587b371b36532b7a16571703175ba71b370b1b7a174baa5b4a1b484b354b143b1)) = box19941_13_gram45_run0 := by decide +kernel

private def box19941_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram45_run0.bind (run row19941Orientation.signs 32 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b7))).map Grid.toRows)
private def box19941_13_gram45_run32 : Option (Grid 12) := box19941_13_gram45_run32Rows.map Grid.ofRows
private theorem box19941_13_gram45_run32_eq : (box19941_13_gram45_run0.bind (run row19941Orientation.signs 32 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b7)) = box19941_13_gram45_run32 := by decide +kernel

private def box19941_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram45_run32.bind (run row19941Orientation.signs 9 0x643242b1436164516340b240324064988496))).map Grid.toRows)
private def box19941_13_gram45_run64 : Option (Grid 12) := box19941_13_gram45_run64Rows.map Grid.ofRows
private theorem box19941_13_gram45_run64_eq : (box19941_13_gram45_run32.bind (run row19941Orientation.signs 9 0x643242b1436164516340b240324064988496)) = box19941_13_gram45_run64 := by decide +kernel

private theorem box19941_13_gram45_run : box19941_13_gram41_right.bind (run row19941Orientation.signs 73 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b763756532b7a18031637550b487b371b38173b073653263756532b7a175ba637587b371b36532b7a16571703175ba71b370b1b7a174baa5b4a1b484b354b143b1) = box19941_13_gram45_run64 :=
  run_from_eq row19941Orientation.signs 32 41 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b763756532b7a18031637550b487b371b38173b073653263756532b7a175ba637587b371b36532b7a16571703175ba71b370b1b7a174baa5b4a1b484b354b143b1 box19941_13_gram45_run0_eq (run_from_eq row19941Orientation.signs 32 9 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b7 box19941_13_gram45_run32_eq (box19941_13_gram45_run64_eq))

def box19941_13_gram45 : Tree 12 := .close 73 0x643242b1436164516340b2403240649884965476867561b486944263645360436152653242b1b67164988496867563758694645361526532649885b786756375869487b364536052653274b184b075ba85b763756532b7a18031637550b487b371b38173b073653263756532b7a175ba637587b371b36532b7a16571703175ba71b370b1b7a174baa5b4a1b484b354b143b1
private theorem box19941_13_gram45_checked : box19941_13_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram45_run (by decide +kernel)

def box19941_13_gram41 : Tree 12 := .split 7 0x43b074ba93b881b340b1b731b031 4 11 (55436766490183) box19941_13_gram42 box19941_13_gram45
private theorem box19941_13_gram41_checked : box19941_13_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram41_run box19941_13_gram41_left_eq box19941_13_gram41_right_eq box19941_13_gram42_checked box19941_13_gram45_checked

private def box19941_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram40_right.bind (run row19941Orientation.signs 3 0xb052b210b031))).map Grid.toRows)
private def box19941_13_gram46_run0 : Option (Grid 12) := box19941_13_gram46_run0Rows.map Grid.ofRows
private theorem box19941_13_gram46_run0_eq : (box19941_13_gram40_right.bind (run row19941Orientation.signs 3 0xb052b210b031)) = box19941_13_gram46_run0 := by decide +kernel

private theorem box19941_13_gram46_run : box19941_13_gram40_right.bind (run row19941Orientation.signs 3 0xb052b210b031) = box19941_13_gram46_run0 :=
  box19941_13_gram46_run0_eq

private def box19941_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram46_run0 0 0 4 11 (55436766490183) false).map Grid.toRows)
private def box19941_13_gram46_left : Option (Grid 12) := box19941_13_gram46_leftRows.map Grid.ofRows
private theorem box19941_13_gram46_left_eq : splitChild? row19941Orientation.signs box19941_13_gram46_run0 0 0 4 11 (55436766490183) false = box19941_13_gram46_left := by decide +kernel

private def box19941_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram46_run0 0 0 4 11 (55436766490183) true).map Grid.toRows)
private def box19941_13_gram46_right : Option (Grid 12) := box19941_13_gram46_rightRows.map Grid.ofRows
private theorem box19941_13_gram46_right_eq : splitChild? row19941Orientation.signs box19941_13_gram46_run0 0 0 4 11 (55436766490183) true = box19941_13_gram46_right := by decide +kernel

private def box19941_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram46_left.bind (run row19941Orientation.signs 5 0xb7a1b7a3a3b4a1b443b1))).map Grid.toRows)
private def box19941_13_gram47_run0 : Option (Grid 12) := box19941_13_gram47_run0Rows.map Grid.ofRows
private theorem box19941_13_gram47_run0_eq : (box19941_13_gram46_left.bind (run row19941Orientation.signs 5 0xb7a1b7a3a3b4a1b443b1)) = box19941_13_gram47_run0 := by decide +kernel

private theorem box19941_13_gram47_run : box19941_13_gram46_left.bind (run row19941Orientation.signs 5 0xb7a1b7a3a3b4a1b443b1) = box19941_13_gram47_run0 :=
  box19941_13_gram47_run0_eq

private def box19941_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram47_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram47_left : Option (Grid 12) := box19941_13_gram47_leftRows.map Grid.ofRows
private theorem box19941_13_gram47_left_eq : splitChild? row19941Orientation.signs box19941_13_gram47_run0 0 0 1 11 (32215663721435) false = box19941_13_gram47_left := by decide +kernel

private def box19941_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram47_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram47_right : Option (Grid 12) := box19941_13_gram47_rightRows.map Grid.ofRows
private theorem box19941_13_gram47_right_eq : splitChild? row19941Orientation.signs box19941_13_gram47_run0 0 0 1 11 (32215663721435) true = box19941_13_gram47_right := by decide +kernel

private def box19941_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram47_left.bind (run row19941Orientation.signs 32 0x9043906260526532603240b1321093b89276978587b32153b9439543924372b142b1b7a195418541534154319031502121b075baa1b49384918484b381b3b2534253b052a5b154b143b1b731b031b210))).map Grid.toRows)
private def box19941_13_gram48_run0 : Option (Grid 12) := box19941_13_gram48_run0Rows.map Grid.ofRows
private theorem box19941_13_gram48_run0_eq : (box19941_13_gram47_left.bind (run row19941Orientation.signs 32 0x9043906260526532603240b1321093b89276978587b32153b9439543924372b142b1b7a195418541534154319031502121b075baa1b49384918484b381b3b2534253b052a5b154b143b1b731b031b210)) = box19941_13_gram48_run0 := by decide +kernel

private def box19941_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram48_run0.bind (run row19941Orientation.signs 8 0x9043906260526532603240b1321093b8))).map Grid.toRows)
private def box19941_13_gram48_run32 : Option (Grid 12) := box19941_13_gram48_run32Rows.map Grid.ofRows
private theorem box19941_13_gram48_run32_eq : (box19941_13_gram48_run0.bind (run row19941Orientation.signs 8 0x9043906260526532603240b1321093b8)) = box19941_13_gram48_run32 := by decide +kernel

private theorem box19941_13_gram48_run : box19941_13_gram47_left.bind (run row19941Orientation.signs 40 0x9043906260526532603240b1321093b89276978587b32153b9439543924372b142b1b7a195418541534154319031502121b075baa1b49384918484b381b3b2534253b052a5b154b143b1b731b031b210) = box19941_13_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x9043906260526532603240b1321093b89276978587b32153b9439543924372b142b1b7a195418541534154319031502121b075baa1b49384918484b381b3b2534253b052a5b154b143b1b731b031b210 box19941_13_gram48_run0_eq (box19941_13_gram48_run32_eq)

def box19941_13_gram48 : Tree 12 := .close 40 0x9043906260526532603240b1321093b89276978587b32153b9439543924372b142b1b7a195418541534154319031502121b075baa1b49384918484b381b3b2534253b052a5b154b143b1b731b031b210
private theorem box19941_13_gram48_checked : box19941_13_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram48_run (by decide +kernel)

private def box19941_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram47_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_13_gram49_run0 : Option (Grid 12) := box19941_13_gram49_run0Rows.map Grid.ofRows
private theorem box19941_13_gram49_run0_eq : (box19941_13_gram47_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_13_gram49_run0 := by decide +kernel

private theorem box19941_13_gram49_run : box19941_13_gram47_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_13_gram49_run0 :=
  box19941_13_gram49_run0_eq

def box19941_13_gram49 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_13_gram49_checked : box19941_13_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram49_run (by decide +kernel)

def box19941_13_gram47 : Tree 12 := .split 5 0xb7a1b7a3a3b4a1b443b1 1 11 (32215663721435) box19941_13_gram48 box19941_13_gram49
private theorem box19941_13_gram47_checked : box19941_13_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram47_run box19941_13_gram47_left_eq box19941_13_gram47_right_eq box19941_13_gram48_checked box19941_13_gram49_checked

private def box19941_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram46_right.bind (run row19941Orientation.signs 4 0x657171b3b7a1a1b4))).map Grid.toRows)
private def box19941_13_gram50_run0 : Option (Grid 12) := box19941_13_gram50_run0Rows.map Grid.ofRows
private theorem box19941_13_gram50_run0_eq : (box19941_13_gram46_right.bind (run row19941Orientation.signs 4 0x657171b3b7a1a1b4)) = box19941_13_gram50_run0 := by decide +kernel

private theorem box19941_13_gram50_run : box19941_13_gram46_right.bind (run row19941Orientation.signs 4 0x657171b3b7a1a1b4) = box19941_13_gram50_run0 :=
  box19941_13_gram50_run0_eq

private def box19941_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram50_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram50_left : Option (Grid 12) := box19941_13_gram50_leftRows.map Grid.ofRows
private theorem box19941_13_gram50_left_eq : splitChild? row19941Orientation.signs box19941_13_gram50_run0 0 0 1 11 (32215663721435) false = box19941_13_gram50_left := by decide +kernel

private def box19941_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram50_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram50_right : Option (Grid 12) := box19941_13_gram50_rightRows.map Grid.ofRows
private theorem box19941_13_gram50_right_eq : splitChild? row19941Orientation.signs box19941_13_gram50_run0 0 0 1 11 (32215663721435) true = box19941_13_gram50_right := by decide +kernel

private def box19941_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram50_left.bind (run row19941Orientation.signs 32 0x934242b121b0324093b842969276978587b3b94395439243b05272b142b140b1b7a1954185415341543164b021b075baa1b4938484b381b371b3b25342539143b0526052a5b154b143b150b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_13_gram51_run0 : Option (Grid 12) := box19941_13_gram51_run0Rows.map Grid.ofRows
private theorem box19941_13_gram51_run0_eq : (box19941_13_gram50_left.bind (run row19941Orientation.signs 32 0x934242b121b0324093b842969276978587b3b94395439243b05272b142b140b1b7a1954185415341543164b021b075baa1b4938484b381b371b3b25342539143b0526052a5b154b143b150b140b1b671b731b031b210)) = box19941_13_gram51_run0 := by decide +kernel

private def box19941_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram51_run0.bind (run row19941Orientation.signs 11 0x934242b121b0324093b842969276978587b3b9439543))).map Grid.toRows)
private def box19941_13_gram51_run32 : Option (Grid 12) := box19941_13_gram51_run32Rows.map Grid.ofRows
private theorem box19941_13_gram51_run32_eq : (box19941_13_gram51_run0.bind (run row19941Orientation.signs 11 0x934242b121b0324093b842969276978587b3b9439543)) = box19941_13_gram51_run32 := by decide +kernel

private theorem box19941_13_gram51_run : box19941_13_gram50_left.bind (run row19941Orientation.signs 43 0x934242b121b0324093b842969276978587b3b94395439243b05272b142b140b1b7a1954185415341543164b021b075baa1b4938484b381b371b3b25342539143b0526052a5b154b143b150b140b1b671b731b031b210) = box19941_13_gram51_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x934242b121b0324093b842969276978587b3b94395439243b05272b142b140b1b7a1954185415341543164b021b075baa1b4938484b381b371b3b25342539143b0526052a5b154b143b150b140b1b671b731b031b210 box19941_13_gram51_run0_eq (box19941_13_gram51_run32_eq)

def box19941_13_gram51 : Tree 12 := .close 43 0x934242b121b0324093b842969276978587b3b94395439243b05272b142b140b1b7a1954185415341543164b021b075baa1b4938484b381b371b3b25342539143b0526052a5b154b143b150b140b1b671b731b031b210
private theorem box19941_13_gram51_checked : box19941_13_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram51_run (by decide +kernel)

private def box19941_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram50_right.bind (run row19941Orientation.signs 3 0x43b554b143b1))).map Grid.toRows)
private def box19941_13_gram52_run0 : Option (Grid 12) := box19941_13_gram52_run0Rows.map Grid.ofRows
private theorem box19941_13_gram52_run0_eq : (box19941_13_gram50_right.bind (run row19941Orientation.signs 3 0x43b554b143b1)) = box19941_13_gram52_run0 := by decide +kernel

private theorem box19941_13_gram52_run : box19941_13_gram50_right.bind (run row19941Orientation.signs 3 0x43b554b143b1) = box19941_13_gram52_run0 :=
  box19941_13_gram52_run0_eq

def box19941_13_gram52 : Tree 12 := .close 3 0x43b554b143b1
private theorem box19941_13_gram52_checked : box19941_13_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram52_run (by decide +kernel)

def box19941_13_gram50 : Tree 12 := .split 4 0x657171b3b7a1a1b4 1 11 (32215663721435) box19941_13_gram51 box19941_13_gram52
private theorem box19941_13_gram50_checked : box19941_13_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram50_run box19941_13_gram50_left_eq box19941_13_gram50_right_eq box19941_13_gram51_checked box19941_13_gram52_checked

def box19941_13_gram46 : Tree 12 := .split 3 0xb052b210b031 4 11 (55436766490183) box19941_13_gram47 box19941_13_gram50
private theorem box19941_13_gram46_checked : box19941_13_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram46_run box19941_13_gram46_left_eq box19941_13_gram46_right_eq box19941_13_gram47_checked box19941_13_gram50_checked

def box19941_13_gram40 : Tree 12 := .split 0 0x0 3 11 (-125100074796427) box19941_13_gram41 box19941_13_gram46
private theorem box19941_13_gram40_checked : box19941_13_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram40_run box19941_13_gram40_left_eq box19941_13_gram40_right_eq box19941_13_gram41_checked box19941_13_gram46_checked

def box19941_13_gram32 : Tree 12 := .split 4 0x81b0817387b3b031 4 11 (43826215105809) box19941_13_gram33 box19941_13_gram40
private theorem box19941_13_gram32_checked : box19941_13_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram32_run box19941_13_gram32_left_eq box19941_13_gram32_right_eq box19941_13_gram33_checked box19941_13_gram40_checked

def box19941_13_gram18 : Tree 12 := .split 5 0x4371b652b05274b1b251 3 11 (-136710626180801) box19941_13_gram19 box19941_13_gram32
theorem box19941_13_gram18_checked : box19941_13_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram18_run box19941_13_gram18_left_eq box19941_13_gram18_right_eq box19941_13_gram19_checked box19941_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
