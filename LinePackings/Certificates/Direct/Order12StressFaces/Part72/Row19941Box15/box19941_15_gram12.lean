module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box15.Bounds

/-! # Gram checks for row 19941 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251))).map Grid.toRows)
private def box19941_15_gram12_run0 : Option (Grid 12) := box19941_15_gram12_run0Rows.map Grid.ofRows
private theorem box19941_15_gram12_run0_eq : (box19941_15_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251)) = box19941_15_gram12_run0 := by decide +kernel

private theorem box19941_15_gram12_run : box19941_15_gram11_left.bind (run row19941Orientation.signs 2 0xb052b251) = box19941_15_gram12_run0 :=
  box19941_15_gram12_run0_eq

private def box19941_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram12_run0 0 0 3 11 (-137347822306155) false).map Grid.toRows)
private def box19941_15_gram12_left : Option (Grid 12) := box19941_15_gram12_leftRows.map Grid.ofRows
private theorem box19941_15_gram12_left_eq : splitChild? row19941Orientation.signs box19941_15_gram12_run0 0 0 3 11 (-137347822306155) false = box19941_15_gram12_left := by decide +kernel

private def box19941_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram12_run0 0 0 3 11 (-137347822306155) true).map Grid.toRows)
private def box19941_15_gram12_right : Option (Grid 12) := box19941_15_gram12_rightRows.map Grid.ofRows
private theorem box19941_15_gram12_right_eq : splitChild? row19941Orientation.signs box19941_15_gram12_run0 0 0 3 11 (-137347822306155) true = box19941_15_gram12_right := by decide +kernel

private def box19941_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram12_left.bind (run row19941Orientation.signs 5 0x708393b887b381b3b731))).map Grid.toRows)
private def box19941_15_gram13_run0 : Option (Grid 12) := box19941_15_gram13_run0Rows.map Grid.ofRows
private theorem box19941_15_gram13_run0_eq : (box19941_15_gram12_left.bind (run row19941Orientation.signs 5 0x708393b887b381b3b731)) = box19941_15_gram13_run0 := by decide +kernel

private theorem box19941_15_gram13_run : box19941_15_gram12_left.bind (run row19941Orientation.signs 5 0x708393b887b381b3b731) = box19941_15_gram13_run0 :=
  box19941_15_gram13_run0_eq

private def box19941_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram13_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram13_left : Option (Grid 12) := box19941_15_gram13_leftRows.map Grid.ofRows
private theorem box19941_15_gram13_left_eq : splitChild? row19941Orientation.signs box19941_15_gram13_run0 0 0 4 11 (44820424855727) false = box19941_15_gram13_left := by decide +kernel

private def box19941_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram13_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram13_right : Option (Grid 12) := box19941_15_gram13_rightRows.map Grid.ofRows
private theorem box19941_15_gram13_right_eq : splitChild? row19941Orientation.signs box19941_15_gram13_run0 0 0 4 11 (44820424855727) true = box19941_15_gram13_right := by decide +kernel

private theorem box19941_15_gram14_run : box19941_15_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_15_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_15_gram13_left

private def box19941_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram13_left 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram14_left : Option (Grid 12) := box19941_15_gram14_leftRows.map Grid.ofRows
private theorem box19941_15_gram14_left_eq : splitChild? row19941Orientation.signs box19941_15_gram13_left 0 0 1 11 (33254500174423) false = box19941_15_gram14_left := by decide +kernel

private def box19941_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram13_left 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram14_right : Option (Grid 12) := box19941_15_gram14_rightRows.map Grid.ofRows
private theorem box19941_15_gram14_right_eq : splitChild? row19941Orientation.signs box19941_15_gram13_left 0 0 1 11 (33254500174423) true = box19941_15_gram14_right := by decide +kernel

private def box19941_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b671b251b731))).map Grid.toRows)
private def box19941_15_gram15_run0 : Option (Grid 12) := box19941_15_gram15_run0Rows.map Grid.ofRows
private theorem box19941_15_gram15_run0_eq : (box19941_15_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b671b251b731)) = box19941_15_gram15_run0 := by decide +kernel

private theorem box19941_15_gram15_run : box19941_15_gram14_left.bind (run row19941Orientation.signs 11 0x81b0431040b1b031b652b05254b142b1b671b251b731) = box19941_15_gram15_run0 :=
  box19941_15_gram15_run0_eq

private def box19941_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram15_run0 0 0 3 11 (-148913746987459) false).map Grid.toRows)
private def box19941_15_gram15_left : Option (Grid 12) := box19941_15_gram15_leftRows.map Grid.ofRows
private theorem box19941_15_gram15_left_eq : splitChild? row19941Orientation.signs box19941_15_gram15_run0 0 0 3 11 (-148913746987459) false = box19941_15_gram15_left := by decide +kernel

private def box19941_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram15_run0 0 0 3 11 (-148913746987459) true).map Grid.toRows)
private def box19941_15_gram15_right : Option (Grid 12) := box19941_15_gram15_rightRows.map Grid.ofRows
private theorem box19941_15_gram15_right_eq : splitChild? row19941Orientation.signs box19941_15_gram15_run0 0 0 3 11 (-148913746987459) true = box19941_15_gram15_right := by decide +kernel

private def box19941_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram15_left.bind (run row19941Orientation.signs 32 0x4310409880949062605260b19041803150212130321061b4918481b32153924342b1b67184b064b081b021306120321093b860b44253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram16_run0 : Option (Grid 12) := box19941_15_gram16_run0Rows.map Grid.ofRows
private theorem box19941_15_gram16_run0_eq : (box19941_15_gram15_left.bind (run row19941Orientation.signs 32 0x4310409880949062605260b19041803150212130321061b4918481b32153924342b1b67184b064b081b021306120321093b860b44253215353b143b140b1b671b731b031)) = box19941_15_gram16_run0 := by decide +kernel

private def box19941_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram16_run0.bind (run row19941Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box19941_15_gram16_run32 : Option (Grid 12) := box19941_15_gram16_run32Rows.map Grid.ofRows
private theorem box19941_15_gram16_run32_eq : (box19941_15_gram16_run0.bind (run row19941Orientation.signs 2 0x43104098)) = box19941_15_gram16_run32 := by decide +kernel

private theorem box19941_15_gram16_run : box19941_15_gram15_left.bind (run row19941Orientation.signs 34 0x4310409880949062605260b19041803150212130321061b4918481b32153924342b1b67184b064b081b021306120321093b860b44253215353b143b140b1b671b731b031) = box19941_15_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x4310409880949062605260b19041803150212130321061b4918481b32153924342b1b67184b064b081b021306120321093b860b44253215353b143b140b1b671b731b031 box19941_15_gram16_run0_eq (box19941_15_gram16_run32_eq)

def box19941_15_gram16 : Tree 12 := .close 34 0x4310409880949062605260b19041803150212130321061b4918481b32153924342b1b67184b064b081b021306120321093b860b44253215353b143b140b1b671b731b031
private theorem box19941_15_gram16_checked : box19941_15_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram16_run (by decide +kernel)

private def box19941_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram15_right.bind (run row19941Orientation.signs 18 0x813080949083906260b184b061b49243b671803164b061b093b881b34253b94343b1b031))).map Grid.toRows)
private def box19941_15_gram17_run0 : Option (Grid 12) := box19941_15_gram17_run0Rows.map Grid.ofRows
private theorem box19941_15_gram17_run0_eq : (box19941_15_gram15_right.bind (run row19941Orientation.signs 18 0x813080949083906260b184b061b49243b671803164b061b093b881b34253b94343b1b031)) = box19941_15_gram17_run0 := by decide +kernel

private theorem box19941_15_gram17_run : box19941_15_gram15_right.bind (run row19941Orientation.signs 18 0x813080949083906260b184b061b49243b671803164b061b093b881b34253b94343b1b031) = box19941_15_gram17_run0 :=
  box19941_15_gram17_run0_eq

def box19941_15_gram17 : Tree 12 := .close 18 0x813080949083906260b184b061b49243b671803164b061b093b881b34253b94343b1b031
private theorem box19941_15_gram17_checked : box19941_15_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram17_run (by decide +kernel)

def box19941_15_gram15 : Tree 12 := .split 11 0x81b0431040b1b031b652b05254b142b1b671b251b731 3 11 (-148913746987459) box19941_15_gram16 box19941_15_gram17
private theorem box19941_15_gram15_checked : box19941_15_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram15_run box19941_15_gram15_left_eq box19941_15_gram15_right_eq box19941_15_gram16_checked box19941_15_gram17_checked

private def box19941_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram14_right.bind (run row19941Orientation.signs 8 0xb07370b1b073b65254b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram18_run0 : Option (Grid 12) := box19941_15_gram18_run0Rows.map Grid.ofRows
private theorem box19941_15_gram18_run0_eq : (box19941_15_gram14_right.bind (run row19941Orientation.signs 8 0xb07370b1b073b65254b1b671b731b031)) = box19941_15_gram18_run0 := by decide +kernel

private theorem box19941_15_gram18_run : box19941_15_gram14_right.bind (run row19941Orientation.signs 8 0xb07370b1b073b65254b1b671b731b031) = box19941_15_gram18_run0 :=
  box19941_15_gram18_run0_eq

private def box19941_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram18_run0 0 0 3 11 (-148913746987459) false).map Grid.toRows)
private def box19941_15_gram18_left : Option (Grid 12) := box19941_15_gram18_leftRows.map Grid.ofRows
private theorem box19941_15_gram18_left_eq : splitChild? row19941Orientation.signs box19941_15_gram18_run0 0 0 3 11 (-148913746987459) false = box19941_15_gram18_left := by decide +kernel

private def box19941_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram18_run0 0 0 3 11 (-148913746987459) true).map Grid.toRows)
private def box19941_15_gram18_right : Option (Grid 12) := box19941_15_gram18_rightRows.map Grid.ofRows
private theorem box19941_15_gram18_right_eq : splitChild? row19941Orientation.signs box19941_15_gram18_run0 0 0 3 11 (-148913746987459) true = box19941_15_gram18_right := by decide +kernel

private def box19941_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram18_left.bind (run row19941Orientation.signs 32 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b6526152653263b1b671b25184b021306120321061b460b4718381732153b652605264b140b1b671b251502121306120321060b487b381b3b073215353b170b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram19_run0 : Option (Grid 12) := box19941_15_gram19_run0Rows.map Grid.ofRows
private theorem box19941_15_gram19_run0_eq : (box19941_15_gram18_left.bind (run row19941Orientation.signs 32 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b6526152653263b1b671b25184b021306120321061b460b4718381732153b652605264b140b1b671b251502121306120321060b487b381b3b073215353b170b1b671b731b031)) = box19941_15_gram19_run0 := by decide +kernel

private def box19941_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram19_run0.bind (run row19941Orientation.signs 24 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b65261526532))).map Grid.toRows)
private def box19941_15_gram19_run32 : Option (Grid 12) := box19941_15_gram19_run32Rows.map Grid.ofRows
private theorem box19941_15_gram19_run32_eq : (box19941_15_gram19_run0.bind (run row19941Orientation.signs 24 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b65261526532)) = box19941_15_gram19_run32 := by decide +kernel

private theorem box19941_15_gram19_run : box19941_15_gram18_left.bind (run row19941Orientation.signs 56 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b6526152653263b1b671b25184b021306120321061b460b4718381732153b652605264b140b1b671b251502121306120321060b487b381b3b073215353b170b1b671b731b031) = box19941_15_gram19_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b6526152653263b1b671b25184b021306120321061b460b4718381732153b652605264b140b1b671b251502121306120321060b487b381b3b073215353b170b1b671b731b031 box19941_15_gram19_run0_eq (box19941_15_gram19_run32_eq)

def box19941_15_gram19 : Tree 12 := .close 56 0x81308094906260529231903150212130321093b860b4b961b68061b4869421536152653264b163b19184b6526152653263b1b671b25184b021306120321061b460b4718381732153b652605264b140b1b671b251502121306120321060b487b381b3b073215353b170b1b671b731b031
private theorem box19941_15_gram19_checked : box19941_15_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram19_run (by decide +kernel)

private def box19941_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram18_right.bind (run row19941Orientation.signs 32 0x6530631061b460b450626052653264b160b1635161b0b68061b48694b6715341803164b061b081b36052653243b150b184b081b06520431060b450b440b1b031))).map Grid.toRows)
private def box19941_15_gram20_run0 : Option (Grid 12) := box19941_15_gram20_run0Rows.map Grid.ofRows
private theorem box19941_15_gram20_run0_eq : (box19941_15_gram18_right.bind (run row19941Orientation.signs 32 0x6530631061b460b450626052653264b160b1635161b0b68061b48694b6715341803164b061b081b36052653243b150b184b081b06520431060b450b440b1b031)) = box19941_15_gram20_run0 := by decide +kernel

private theorem box19941_15_gram20_run : box19941_15_gram18_right.bind (run row19941Orientation.signs 32 0x6530631061b460b450626052653264b160b1635161b0b68061b48694b6715341803164b061b081b36052653243b150b184b081b06520431060b450b440b1b031) = box19941_15_gram20_run0 :=
  box19941_15_gram20_run0_eq

def box19941_15_gram20 : Tree 12 := .close 32 0x6530631061b460b450626052653264b160b1635161b0b68061b48694b6715341803164b061b081b36052653243b150b184b081b06520431060b450b440b1b031
private theorem box19941_15_gram20_checked : box19941_15_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram20_run (by decide +kernel)

def box19941_15_gram18 : Tree 12 := .split 8 0xb07370b1b073b65254b1b671b731b031 3 11 (-148913746987459) box19941_15_gram19 box19941_15_gram20
private theorem box19941_15_gram18_checked : box19941_15_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram18_run box19941_15_gram18_left_eq box19941_15_gram18_right_eq box19941_15_gram19_checked box19941_15_gram20_checked

def box19941_15_gram14 : Tree 12 := .split 0 0x0 1 11 (33254500174423) box19941_15_gram15 box19941_15_gram18
private theorem box19941_15_gram14_checked : box19941_15_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram14_run box19941_15_gram14_left_eq box19941_15_gram14_right_eq box19941_15_gram15_checked box19941_15_gram18_checked

private def box19941_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_15_gram21_run0 : Option (Grid 12) := box19941_15_gram21_run0Rows.map Grid.ofRows
private theorem box19941_15_gram21_run0_eq : (box19941_15_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_15_gram21_run0 := by decide +kernel

private theorem box19941_15_gram21_run : box19941_15_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_15_gram21_run0 :=
  box19941_15_gram21_run0_eq

private def box19941_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram21_run0 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram21_left : Option (Grid 12) := box19941_15_gram21_leftRows.map Grid.ofRows
private theorem box19941_15_gram21_left_eq : splitChild? row19941Orientation.signs box19941_15_gram21_run0 0 0 1 11 (33254500174423) false = box19941_15_gram21_left := by decide +kernel

private def box19941_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram21_run0 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram21_right : Option (Grid 12) := box19941_15_gram21_rightRows.map Grid.ofRows
private theorem box19941_15_gram21_right_eq : splitChild? row19941Orientation.signs box19941_15_gram21_run0 0 0 1 11 (33254500174423) true = box19941_15_gram21_right := by decide +kernel

private def box19941_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram21_left.bind (run row19941Orientation.signs 32 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375617586946152653285b184b064b063758173653263b140b1b67161b075ba87b3b073a5b170b1b7a1b67171baa1b4b7a4b65274b1b251b731b031))).map Grid.toRows)
private def box19941_15_gram22_run0 : Option (Grid 12) := box19941_15_gram22_run0Rows.map Grid.ofRows
private theorem box19941_15_gram22_run0_eq : (box19941_15_gram21_left.bind (run row19941Orientation.signs 32 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375617586946152653285b184b064b063758173653263b140b1b67161b075ba87b3b073a5b170b1b7a1b67171baa1b4b7a4b65274b1b251b731b031)) = box19941_15_gram22_run0 := by decide +kernel

private def box19941_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram22_run0.bind (run row19941Orientation.signs 20 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671))).map Grid.toRows)
private def box19941_15_gram22_run32 : Option (Grid 12) := box19941_15_gram22_run32Rows.map Grid.ofRows
private theorem box19941_15_gram22_run32_eq : (box19941_15_gram22_run0.bind (run row19941Orientation.signs 20 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671)) = box19941_15_gram22_run32 := by decide +kernel

private theorem box19941_15_gram22_run : box19941_15_gram21_left.bind (run row19941Orientation.signs 52 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375617586946152653285b184b064b063758173653263b140b1b67161b075ba87b3b073a5b170b1b7a1b67171baa1b4b7a4b65274b1b251b731b031) = box19941_15_gram22_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375617586946152653285b184b064b063758173653263b140b1b67161b075ba87b3b073a5b170b1b7a1b67171baa1b4b7a4b65274b1b251b731b031 box19941_15_gram22_run0_eq (box19941_15_gram22_run32_eq)

def box19941_15_gram22 : Tree 12 := .close 52 0xb64164988496867561b486946152653264b1b6716498849686756375869461536152653264b1b671649886756375617586946152653285b184b064b063758173653263b140b1b67161b075ba87b3b073a5b170b1b7a1b67171baa1b4b7a4b65274b1b251b731b031
private theorem box19941_15_gram22_checked : box19941_15_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram22_run (by decide +kernel)

private def box19941_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram21_right.bind (run row19941Orientation.signs 32 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b075ba85b76375617575b4a17487b3b073653274b140b1b7a1b671637074ba71bab7a4b073a5b185b174b1703174ba71baa1b4b7a481b3b65274b154b1b731b031))).map Grid.toRows)
private def box19941_15_gram23_run0 : Option (Grid 12) := box19941_15_gram23_run0Rows.map Grid.ofRows
private theorem box19941_15_gram23_run0_eq : (box19941_15_gram21_right.bind (run row19941Orientation.signs 32 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b075ba85b76375617575b4a17487b3b073653274b140b1b7a1b671637074ba71bab7a4b073a5b185b174b1703174ba71baa1b4b7a481b3b65274b154b1b731b031)) = box19941_15_gram23_run0 := by decide +kernel

private def box19941_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram23_run0.bind (run row19941Orientation.signs 24 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b0))).map Grid.toRows)
private def box19941_15_gram23_run32 : Option (Grid 12) := box19941_15_gram23_run32Rows.map Grid.ofRows
private theorem box19941_15_gram23_run32_eq : (box19941_15_gram23_run0.bind (run row19941Orientation.signs 24 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b0)) = box19941_15_gram23_run32 := by decide +kernel

private theorem box19941_15_gram23_run : box19941_15_gram21_right.bind (run row19941Orientation.signs 56 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b075ba85b76375617575b4a17487b3b073653274b140b1b7a1b671637074ba71bab7a4b073a5b185b174b1703174ba71baa1b4b7a481b3b65274b154b1b731b031) = box19941_15_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b075ba85b76375617575b4a17487b3b073653274b140b1b7a1b671637074ba71bab7a4b073a5b185b174b1703174ba71baa1b4b7a481b3b65274b154b1b731b031 box19941_15_gram23_run0_eq (box19941_15_gram23_run32_eq)

def box19941_15_gram23 : Tree 12 := .close 56 0x6340649843b7849686756475637560b48694b674b07487b36052653274b164b150b140b1b7a1b671b471507184b061b075ba85b76375617575b4a17487b3b073653274b140b1b7a1b671637074ba71bab7a4b073a5b185b174b1703174ba71baa1b4b7a481b3b65274b154b1b731b031
private theorem box19941_15_gram23_checked : box19941_15_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram23_run (by decide +kernel)

def box19941_15_gram21 : Tree 12 := .split 1 0x74ba 1 11 (33254500174423) box19941_15_gram22 box19941_15_gram23
private theorem box19941_15_gram21_checked : box19941_15_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram21_run box19941_15_gram21_left_eq box19941_15_gram21_right_eq box19941_15_gram22_checked box19941_15_gram23_checked

def box19941_15_gram13 : Tree 12 := .split 5 0x708393b887b381b3b731 4 11 (44820424855727) box19941_15_gram14 box19941_15_gram21
private theorem box19941_15_gram13_checked : box19941_15_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram13_run box19941_15_gram13_left_eq box19941_15_gram13_right_eq box19941_15_gram14_checked box19941_15_gram21_checked

private def box19941_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031))).map Grid.toRows)
private def box19941_15_gram24_run0 : Option (Grid 12) := box19941_15_gram24_run0Rows.map Grid.ofRows
private theorem box19941_15_gram24_run0_eq : (box19941_15_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031)) = box19941_15_gram24_run0 := by decide +kernel

private theorem box19941_15_gram24_run : box19941_15_gram12_right.bind (run row19941Orientation.signs 3 0x817387b3b031) = box19941_15_gram24_run0 :=
  box19941_15_gram24_run0_eq

private def box19941_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram24_run0 0 0 4 11 (44820424855727) false).map Grid.toRows)
private def box19941_15_gram24_left : Option (Grid 12) := box19941_15_gram24_leftRows.map Grid.ofRows
private theorem box19941_15_gram24_left_eq : splitChild? row19941Orientation.signs box19941_15_gram24_run0 0 0 4 11 (44820424855727) false = box19941_15_gram24_left := by decide +kernel

private def box19941_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram24_run0 0 0 4 11 (44820424855727) true).map Grid.toRows)
private def box19941_15_gram24_right : Option (Grid 12) := box19941_15_gram24_rightRows.map Grid.ofRows
private theorem box19941_15_gram24_right_eq : splitChild? row19941Orientation.signs box19941_15_gram24_run0 0 0 4 11 (44820424855727) true = box19941_15_gram24_right := by decide +kernel

private def box19941_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_15_gram25_run0 : Option (Grid 12) := box19941_15_gram25_run0Rows.map Grid.ofRows
private theorem box19941_15_gram25_run0_eq : (box19941_15_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_15_gram25_run0 := by decide +kernel

private theorem box19941_15_gram25_run : box19941_15_gram24_left.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_15_gram25_run0 :=
  box19941_15_gram25_run0_eq

private def box19941_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram25_run0 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram25_left : Option (Grid 12) := box19941_15_gram25_leftRows.map Grid.ofRows
private theorem box19941_15_gram25_left_eq : splitChild? row19941Orientation.signs box19941_15_gram25_run0 0 0 1 11 (33254500174423) false = box19941_15_gram25_left := by decide +kernel

private def box19941_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram25_run0 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram25_right : Option (Grid 12) := box19941_15_gram25_rightRows.map Grid.ofRows
private theorem box19941_15_gram25_right_eq : splitChild? row19941Orientation.signs box19941_15_gram25_run0 0 0 1 11 (33254500174423) true = box19941_15_gram25_right := by decide +kernel

private def box19941_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram25_left.bind (run row19941Orientation.signs 8 0xb652b052b21095b154b1b731b03181b0))).map Grid.toRows)
private def box19941_15_gram26_run0 : Option (Grid 12) := box19941_15_gram26_run0Rows.map Grid.ofRows
private theorem box19941_15_gram26_run0_eq : (box19941_15_gram25_left.bind (run row19941Orientation.signs 8 0xb652b052b21095b154b1b731b03181b0)) = box19941_15_gram26_run0 := by decide +kernel

private theorem box19941_15_gram26_run : box19941_15_gram25_left.bind (run row19941Orientation.signs 8 0xb652b052b21095b154b1b731b03181b0) = box19941_15_gram26_run0 :=
  box19941_15_gram26_run0_eq

private def box19941_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram26_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram26_left : Option (Grid 12) := box19941_15_gram26_leftRows.map Grid.ofRows
private theorem box19941_15_gram26_left_eq : splitChild? row19941Orientation.signs box19941_15_gram26_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram26_left := by decide +kernel

private def box19941_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram26_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram26_right : Option (Grid 12) := box19941_15_gram26_rightRows.map Grid.ofRows
private theorem box19941_15_gram26_right_eq : splitChild? row19941Orientation.signs box19941_15_gram26_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram26_right := by decide +kernel

private def box19941_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram26_left.bind (run row19941Orientation.signs 32 0x5362653263b1534161b04390324093b890b8639442939083b9439062b6526032b240324093b84296b943924342b164b093b84253b9436052b67161b093b850b443b140b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram27_run0 : Option (Grid 12) := box19941_15_gram27_run0Rows.map Grid.ofRows
private theorem box19941_15_gram27_run0_eq : (box19941_15_gram26_left.bind (run row19941Orientation.signs 32 0x5362653263b1534161b04390324093b890b8639442939083b9439062b6526032b240324093b84296b943924342b164b093b84253b9436052b67161b093b850b443b140b1b671b731b031)) = box19941_15_gram27_run0 := by decide +kernel

private def box19941_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram27_run0.bind (run row19941Orientation.signs 5 0x5362653263b1534161b0))).map Grid.toRows)
private def box19941_15_gram27_run32 : Option (Grid 12) := box19941_15_gram27_run32Rows.map Grid.ofRows
private theorem box19941_15_gram27_run32_eq : (box19941_15_gram27_run0.bind (run row19941Orientation.signs 5 0x5362653263b1534161b0)) = box19941_15_gram27_run32 := by decide +kernel

private theorem box19941_15_gram27_run : box19941_15_gram26_left.bind (run row19941Orientation.signs 37 0x5362653263b1534161b04390324093b890b8639442939083b9439062b6526032b240324093b84296b943924342b164b093b84253b9436052b67161b093b850b443b140b1b671b731b031) = box19941_15_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x5362653263b1534161b04390324093b890b8639442939083b9439062b6526032b240324093b84296b943924342b164b093b84253b9436052b67161b093b850b443b140b1b671b731b031 box19941_15_gram27_run0_eq (box19941_15_gram27_run32_eq)

def box19941_15_gram27 : Tree 12 := .close 37 0x5362653263b1534161b04390324093b890b8639442939083b9439062b6526032b240324093b84296b943924342b164b093b84253b9436052b67161b093b850b443b140b1b671b731b031
private theorem box19941_15_gram27_checked : box19941_15_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram27_run (by decide +kernel)

private def box19941_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram26_right.bind (run row19941Orientation.signs 32 0x86408430643063206498409886956394809460949084908395439062865260526532603240b18231502164b021b06320321093b8b2532153b9439243b0526052653285b142b1b671534154318031502121b06520b21093b884b381b34253b943605243b150b140b1b031))).map Grid.toRows)
private def box19941_15_gram28_run0 : Option (Grid 12) := box19941_15_gram28_run0Rows.map Grid.ofRows
private theorem box19941_15_gram28_run0_eq : (box19941_15_gram26_right.bind (run row19941Orientation.signs 32 0x86408430643063206498409886956394809460949084908395439062865260526532603240b18231502164b021b06320321093b8b2532153b9439243b0526052653285b142b1b671534154318031502121b06520b21093b884b381b34253b943605243b150b140b1b031)) = box19941_15_gram28_run0 := by decide +kernel

private def box19941_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram28_run0.bind (run row19941Orientation.signs 21 0x86408430643063206498409886956394809460949084908395439062865260526532603240b182315021))).map Grid.toRows)
private def box19941_15_gram28_run32 : Option (Grid 12) := box19941_15_gram28_run32Rows.map Grid.ofRows
private theorem box19941_15_gram28_run32_eq : (box19941_15_gram28_run0.bind (run row19941Orientation.signs 21 0x86408430643063206498409886956394809460949084908395439062865260526532603240b182315021)) = box19941_15_gram28_run32 := by decide +kernel

private theorem box19941_15_gram28_run : box19941_15_gram26_right.bind (run row19941Orientation.signs 53 0x86408430643063206498409886956394809460949084908395439062865260526532603240b18231502164b021b06320321093b8b2532153b9439243b0526052653285b142b1b671534154318031502121b06520b21093b884b381b34253b943605243b150b140b1b031) = box19941_15_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x86408430643063206498409886956394809460949084908395439062865260526532603240b18231502164b021b06320321093b8b2532153b9439243b0526052653285b142b1b671534154318031502121b06520b21093b884b381b34253b943605243b150b140b1b031 box19941_15_gram28_run0_eq (box19941_15_gram28_run32_eq)

def box19941_15_gram28 : Tree 12 := .close 53 0x86408430643063206498409886956394809460949084908395439062865260526532603240b18231502164b021b06320321093b8b2532153b9439243b0526052653285b142b1b671534154318031502121b06520b21093b884b381b34253b943605243b150b140b1b031
private theorem box19941_15_gram28_checked : box19941_15_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram28_run (by decide +kernel)

def box19941_15_gram26 : Tree 12 := .split 8 0xb652b052b21095b154b1b731b03181b0 3 11 (-125781897624852) box19941_15_gram27 box19941_15_gram28
private theorem box19941_15_gram26_checked : box19941_15_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram26_run box19941_15_gram26_left_eq box19941_15_gram26_right_eq box19941_15_gram27_checked box19941_15_gram28_checked

private def box19941_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram25_right.bind (run row19941Orientation.signs 32 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8869421536052653263b1b67164b061b0b640213032102153b6526052653250b1b6714351534184b064b061b0b21050b4b65254b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_15_gram29_run0 : Option (Grid 12) := box19941_15_gram29_run0Rows.map Grid.ofRows
private theorem box19941_15_gram29_run0_eq : (box19941_15_gram25_right.bind (run row19941Orientation.signs 32 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8869421536052653263b1b67164b061b0b640213032102153b6526052653250b1b6714351534184b064b061b0b21050b4b65254b143b140b1b671b051b731b031)) = box19941_15_gram29_run0 := by decide +kernel

private def box19941_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram29_run0.bind (run row19941Orientation.signs 15 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8))).map Grid.toRows)
private def box19941_15_gram29_run32 : Option (Grid 12) := box19941_15_gram29_run32Rows.map Grid.ofRows
private theorem box19941_15_gram29_run32_eq : (box19941_15_gram29_run0.bind (run row19941Orientation.signs 15 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8)) = box19941_15_gram29_run32 := by decide +kernel

private theorem box19941_15_gram29_run : box19941_15_gram25_right.bind (run row19941Orientation.signs 47 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8869421536052653263b1b67164b061b0b640213032102153b6526052653250b1b6714351534184b064b061b0b21050b4b65254b143b140b1b671b051b731b031) = box19941_15_gram29_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8869421536052653263b1b67164b061b0b640213032102153b6526052653250b1b6714351534184b064b061b0b21050b4b65254b143b140b1b671b051b731b031 box19941_15_gram29_run0_eq (box19941_15_gram29_run32_eq)

def box19941_15_gram29 : Tree 12 := .close 47 0x61b5b65454b3b453645361535362653263b1b63161b0b6406340321060b8869421536052653263b1b67164b061b0b640213032102153b6526052653250b1b6714351534184b064b061b0b21050b4b65254b143b140b1b671b051b731b031
private theorem box19941_15_gram29_checked : box19941_15_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram29_run (by decide +kernel)

def box19941_15_gram25 : Tree 12 := .split 2 0x437174b1 1 11 (33254500174423) box19941_15_gram26 box19941_15_gram29
private theorem box19941_15_gram25_checked : box19941_15_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram25_run box19941_15_gram25_left_eq box19941_15_gram25_right_eq box19941_15_gram26_checked box19941_15_gram29_checked

private def box19941_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_15_gram30_run0 : Option (Grid 12) := box19941_15_gram30_run0Rows.map Grid.ofRows
private theorem box19941_15_gram30_run0_eq : (box19941_15_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_15_gram30_run0 := by decide +kernel

private theorem box19941_15_gram30_run : box19941_15_gram24_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_15_gram30_run0 :=
  box19941_15_gram30_run0_eq

private def box19941_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram30_run0 0 0 1 11 (33254500174423) false).map Grid.toRows)
private def box19941_15_gram30_left : Option (Grid 12) := box19941_15_gram30_leftRows.map Grid.ofRows
private theorem box19941_15_gram30_left_eq : splitChild? row19941Orientation.signs box19941_15_gram30_run0 0 0 1 11 (33254500174423) false = box19941_15_gram30_left := by decide +kernel

private def box19941_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram30_run0 0 0 1 11 (33254500174423) true).map Grid.toRows)
private def box19941_15_gram30_right : Option (Grid 12) := box19941_15_gram30_rightRows.map Grid.ofRows
private theorem box19941_15_gram30_right_eq : splitChild? row19941Orientation.signs box19941_15_gram30_run0 0 0 1 11 (33254500174423) true = box19941_15_gram30_right := by decide +kernel

private def box19941_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram30_left.bind (run row19941Orientation.signs 4 0xb652a5b1a1b481b0))).map Grid.toRows)
private def box19941_15_gram31_run0 : Option (Grid 12) := box19941_15_gram31_run0Rows.map Grid.ofRows
private theorem box19941_15_gram31_run0_eq : (box19941_15_gram30_left.bind (run row19941Orientation.signs 4 0xb652a5b1a1b481b0)) = box19941_15_gram31_run0 := by decide +kernel

private theorem box19941_15_gram31_run : box19941_15_gram30_left.bind (run row19941Orientation.signs 4 0xb652a5b1a1b481b0) = box19941_15_gram31_run0 :=
  box19941_15_gram31_run0_eq

private def box19941_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram31_run0 0 0 3 11 (-125781897624852) false).map Grid.toRows)
private def box19941_15_gram31_left : Option (Grid 12) := box19941_15_gram31_leftRows.map Grid.ofRows
private theorem box19941_15_gram31_left_eq : splitChild? row19941Orientation.signs box19941_15_gram31_run0 0 0 3 11 (-125781897624852) false = box19941_15_gram31_left := by decide +kernel

private def box19941_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram31_run0 0 0 3 11 (-125781897624852) true).map Grid.toRows)
private def box19941_15_gram31_right : Option (Grid 12) := box19941_15_gram31_rightRows.map Grid.ofRows
private theorem box19941_15_gram31_right_eq : splitChild? row19941Orientation.signs box19941_15_gram31_run0 0 0 3 11 (-125781897624852) true = box19941_15_gram31_right := by decide +kernel

private def box19941_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram31_left.bind (run row19941Orientation.signs 32 0x6375615361526532637565326375653275ba637587b36532b7a1637571b365326375653275ba6375653263b1b7a161b075ba71b3b7a1b67161b0b7a474b1b7a474b1b7a4b65285b142b1b671657161b0b21074ba81b374b1b671b731b031))).map Grid.toRows)
private def box19941_15_gram32_run0 : Option (Grid 12) := box19941_15_gram32_run0Rows.map Grid.ofRows
private theorem box19941_15_gram32_run0_eq : (box19941_15_gram31_left.bind (run row19941Orientation.signs 32 0x6375615361526532637565326375653275ba637587b36532b7a1637571b365326375653275ba6375653263b1b7a161b075ba71b3b7a1b67161b0b7a474b1b7a474b1b7a4b65285b142b1b671657161b0b21074ba81b374b1b671b731b031)) = box19941_15_gram32_run0 := by decide +kernel

private def box19941_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram32_run0.bind (run row19941Orientation.signs 15 0x6375615361526532637565326375653275ba637587b36532b7a1637571b3))).map Grid.toRows)
private def box19941_15_gram32_run32 : Option (Grid 12) := box19941_15_gram32_run32Rows.map Grid.ofRows
private theorem box19941_15_gram32_run32_eq : (box19941_15_gram32_run0.bind (run row19941Orientation.signs 15 0x6375615361526532637565326375653275ba637587b36532b7a1637571b3)) = box19941_15_gram32_run32 := by decide +kernel

private theorem box19941_15_gram32_run : box19941_15_gram31_left.bind (run row19941Orientation.signs 47 0x6375615361526532637565326375653275ba637587b36532b7a1637571b365326375653275ba6375653263b1b7a161b075ba71b3b7a1b67161b0b7a474b1b7a474b1b7a4b65285b142b1b671657161b0b21074ba81b374b1b671b731b031) = box19941_15_gram32_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x6375615361526532637565326375653275ba637587b36532b7a1637571b365326375653275ba6375653263b1b7a161b075ba71b3b7a1b67161b0b7a474b1b7a474b1b7a4b65285b142b1b671657161b0b21074ba81b374b1b671b731b031 box19941_15_gram32_run0_eq (box19941_15_gram32_run32_eq)

private def box19941_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram32_run32 0 0 4 11 (56386349537030) false).map Grid.toRows)
private def box19941_15_gram32_left : Option (Grid 12) := box19941_15_gram32_leftRows.map Grid.ofRows
private theorem box19941_15_gram32_left_eq : splitChild? row19941Orientation.signs box19941_15_gram32_run32 0 0 4 11 (56386349537030) false = box19941_15_gram32_left := by decide +kernel

private def box19941_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_15_gram32_run32 0 0 4 11 (56386349537030) true).map Grid.toRows)
private def box19941_15_gram32_right : Option (Grid 12) := box19941_15_gram32_rightRows.map Grid.ofRows
private theorem box19941_15_gram32_right_eq : splitChild? row19941Orientation.signs box19941_15_gram32_run32 0 0 4 11 (56386349537030) true = box19941_15_gram32_right := by decide +kernel

private def box19941_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram32_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b360436052653264b1b7a1b6713240649886756375a1b450b4869484b3425361536152653264b154b143b142b140b1b671))).map Grid.toRows)
private def box19941_15_gram33_run0 : Option (Grid 12) := box19941_15_gram33_run0Rows.map Grid.ofRows
private theorem box19941_15_gram33_run0_eq : (box19941_15_gram32_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b360436052653264b1b7a1b6713240649886756375a1b450b4869484b3425361536152653264b154b143b142b140b1b671)) = box19941_15_gram33_run0 := by decide +kernel

private theorem box19941_15_gram33_run : box19941_15_gram32_left.bind (run row19941Orientation.signs 32 0x436063406498849686756375869487b360436052653264b1b7a1b6713240649886756375a1b450b4869484b3425361536152653264b154b143b142b140b1b671) = box19941_15_gram33_run0 :=
  box19941_15_gram33_run0_eq

def box19941_15_gram33 : Tree 12 := .close 32 0x436063406498849686756375869487b360436052653264b1b7a1b6713240649886756375a1b450b4869484b3425361536152653264b154b143b142b140b1b671
private theorem box19941_15_gram33_checked : box19941_15_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box19941_15_gram33_run (by decide +kernel)

private def box19941_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram32_right.bind (run row19941Orientation.signs 32 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b07372536152605265326032a5b174b164b172b170b1b7a1b6718541324075ba74ba71ba649886756375a1b450b4b7a4869484b3425361536152653274b164b154b143b140b1b671))).map Grid.toRows)
private def box19941_15_gram34_run0 : Option (Grid 12) := box19941_15_gram34_run0Rows.map Grid.ofRows
private theorem box19941_15_gram34_run0_eq : (box19941_15_gram32_right.bind (run row19941Orientation.signs 32 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b07372536152605265326032a5b174b164b172b170b1b7a1b6718541324075ba74ba71ba649886756375a1b450b4b7a4869484b3425361536152653274b164b154b143b140b1b671)) = box19941_15_gram34_run0 := by decide +kernel

private def box19941_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram34_run0.bind (run row19941Orientation.signs 22 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b073725361526052))).map Grid.toRows)
private def box19941_15_gram34_run32 : Option (Grid 12) := box19941_15_gram34_run32Rows.map Grid.ofRows
private theorem box19941_15_gram34_run32_eq : (box19941_15_gram34_run0.bind (run row19941Orientation.signs 22 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b073725361526052)) = box19941_15_gram34_run32 := by decide +kernel

private theorem box19941_15_gram34_run : box19941_15_gram32_right.bind (run row19941Orientation.signs 54 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b07372536152605265326032a5b174b164b172b170b1b7a1b6718541324075ba74ba71ba649886756375a1b450b4b7a4869484b3425361536152653274b164b154b143b140b1b671) = box19941_15_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b07372536152605265326032a5b174b164b172b170b1b7a1b6718541324075ba74ba71ba649886756375a1b450b4b7a4869484b3425361536152653274b164b154b143b140b1b671 box19941_15_gram34_run0_eq (box19941_15_gram34_run32_eq)

def box19941_15_gram34 : Tree 12 := .close 54 0x84968675869487b364535362653263b1b7a1b640324075ba649842768675869487b371b3b07372536152605265326032a5b174b164b172b170b1b7a1b6718541324075ba74ba71ba649886756375a1b450b4b7a4869484b3425361536152653274b164b154b143b140b1b671
private theorem box19941_15_gram34_checked : box19941_15_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram34_run (by decide +kernel)

def box19941_15_gram32 : Tree 12 := .split 47 0x6375615361526532637565326375653275ba637587b36532b7a1637571b365326375653275ba6375653263b1b7a161b075ba71b3b7a1b67161b0b7a474b1b7a474b1b7a4b65285b142b1b671657161b0b21074ba81b374b1b671b731b031 4 11 (56386349537030) box19941_15_gram33 box19941_15_gram34
private theorem box19941_15_gram32_checked : box19941_15_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram32_run box19941_15_gram32_left_eq box19941_15_gram32_right_eq box19941_15_gram33_checked box19941_15_gram34_checked

private def box19941_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram31_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031))).map Grid.toRows)
private def box19941_15_gram35_run0 : Option (Grid 12) := box19941_15_gram35_run0Rows.map Grid.ofRows
private theorem box19941_15_gram35_run0_eq : (box19941_15_gram31_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031)) = box19941_15_gram35_run0 := by decide +kernel

private theorem box19941_15_gram35_run : box19941_15_gram31_right.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031) = box19941_15_gram35_run0 :=
  box19941_15_gram35_run0_eq

def box19941_15_gram35 : Tree 12 := .close 19 0x52b3b253536232102153536232102153536232102153653221b063203210b05221b0b210b031
private theorem box19941_15_gram35_checked : box19941_15_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram35_run (by decide +kernel)

def box19941_15_gram31 : Tree 12 := .split 4 0xb652a5b1a1b481b0 3 11 (-125781897624852) box19941_15_gram32 box19941_15_gram35
private theorem box19941_15_gram31_checked : box19941_15_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram31_run box19941_15_gram31_left_eq box19941_15_gram31_right_eq box19941_15_gram32_checked box19941_15_gram35_checked

private def box19941_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram30_right.bind (run row19941Orientation.signs 32 0x8460864064306498849686946052653263b186b064b061b0b6406430632060526532b67161b063206052653243b150b1b67184b043b061b0652050b4b65254b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_15_gram36_run0 : Option (Grid 12) := box19941_15_gram36_run0Rows.map Grid.ofRows
private theorem box19941_15_gram36_run0_eq : (box19941_15_gram30_right.bind (run row19941Orientation.signs 32 0x8460864064306498849686946052653263b186b064b061b0b6406430632060526532b67161b063206052653243b150b1b67184b043b061b0652050b4b65254b140b1b671b051b731b031)) = box19941_15_gram36_run0 := by decide +kernel

private def box19941_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_15_gram36_run0.bind (run row19941Orientation.signs 5 0x84608640643064988496))).map Grid.toRows)
private def box19941_15_gram36_run32 : Option (Grid 12) := box19941_15_gram36_run32Rows.map Grid.ofRows
private theorem box19941_15_gram36_run32_eq : (box19941_15_gram36_run0.bind (run row19941Orientation.signs 5 0x84608640643064988496)) = box19941_15_gram36_run32 := by decide +kernel

private theorem box19941_15_gram36_run : box19941_15_gram30_right.bind (run row19941Orientation.signs 37 0x8460864064306498849686946052653263b186b064b061b0b6406430632060526532b67161b063206052653243b150b1b67184b043b061b0652050b4b65254b140b1b671b051b731b031) = box19941_15_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x8460864064306498849686946052653263b186b064b061b0b6406430632060526532b67161b063206052653243b150b1b67184b043b061b0652050b4b65254b140b1b671b051b731b031 box19941_15_gram36_run0_eq (box19941_15_gram36_run32_eq)

def box19941_15_gram36 : Tree 12 := .close 37 0x8460864064306498849686946052653263b186b064b061b0b6406430632060526532b67161b063206052653243b150b1b67184b043b061b0652050b4b65254b140b1b671b051b731b031
private theorem box19941_15_gram36_checked : box19941_15_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_15_gram36_run (by decide +kernel)

def box19941_15_gram30 : Tree 12 := .split 2 0x437174b1 1 11 (33254500174423) box19941_15_gram31 box19941_15_gram36
private theorem box19941_15_gram30_checked : box19941_15_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram30_run box19941_15_gram30_left_eq box19941_15_gram30_right_eq box19941_15_gram31_checked box19941_15_gram36_checked

def box19941_15_gram24 : Tree 12 := .split 3 0x817387b3b031 4 11 (44820424855727) box19941_15_gram25 box19941_15_gram30
private theorem box19941_15_gram24_checked : box19941_15_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_15_gram24_run box19941_15_gram24_left_eq box19941_15_gram24_right_eq box19941_15_gram25_checked box19941_15_gram30_checked

def box19941_15_gram12 : Tree 12 := .split 2 0xb052b251 3 11 (-137347822306155) box19941_15_gram13 box19941_15_gram24
theorem box19941_15_gram12_checked : box19941_15_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_15_gram12_run box19941_15_gram12_left_eq box19941_15_gram12_right_eq box19941_15_gram13_checked box19941_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
