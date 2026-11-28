module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_8_gram17_run : box19941_8_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram16_left

private def box19941_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram16_left 0 0 1 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram17_left : Option (Grid 12) := box19941_8_gram17_leftRows.map Grid.ofRows
private theorem box19941_8_gram17_left_eq : splitChild? row19941Orientation.signs box19941_8_gram16_left 0 0 1 11 (41348115526885) false = box19941_8_gram17_left := by decide +kernel

private def box19941_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram16_left 0 0 1 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram17_right : Option (Grid 12) := box19941_8_gram17_rightRows.map Grid.ofRows
private theorem box19941_8_gram17_right_eq : splitChild? row19941Orientation.signs box19941_8_gram16_left 0 0 1 11 (41348115526885) true = box19941_8_gram17_right := by decide +kernel

private def box19941_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251))).map Grid.toRows)
private def box19941_8_gram18_run0 : Option (Grid 12) := box19941_8_gram18_run0Rows.map Grid.ofRows
private theorem box19941_8_gram18_run0_eq : (box19941_8_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251)) = box19941_8_gram18_run0 := by decide +kernel

private theorem box19941_8_gram18_run : box19941_8_gram17_left.bind (run row19941Orientation.signs 5 0x4371b652b05274b1b251) = box19941_8_gram18_run0 :=
  box19941_8_gram18_run0_eq

private def box19941_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram18_run0 0 0 3 11 (-135120817922786) false).map Grid.toRows)
private def box19941_8_gram18_left : Option (Grid 12) := box19941_8_gram18_leftRows.map Grid.ofRows
private theorem box19941_8_gram18_left_eq : splitChild? row19941Orientation.signs box19941_8_gram18_run0 0 0 3 11 (-135120817922786) false = box19941_8_gram18_left := by decide +kernel

private def box19941_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram18_run0 0 0 3 11 (-135120817922786) true).map Grid.toRows)
private def box19941_8_gram18_right : Option (Grid 12) := box19941_8_gram18_rightRows.map Grid.ofRows
private theorem box19941_8_gram18_right_eq : splitChild? row19941Orientation.signs box19941_8_gram18_run0 0 0 3 11 (-135120817922786) true = box19941_8_gram18_right := by decide +kernel

private def box19941_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram18_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031))).map Grid.toRows)
private def box19941_8_gram19_run0 : Option (Grid 12) := box19941_8_gram19_run0Rows.map Grid.ofRows
private theorem box19941_8_gram19_run0_eq : (box19941_8_gram18_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031)) = box19941_8_gram19_run0 := by decide +kernel

private theorem box19941_8_gram19_run : box19941_8_gram18_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031) = box19941_8_gram19_run0 :=
  box19941_8_gram19_run0_eq

private def box19941_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram19_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram19_left : Option (Grid 12) := box19941_8_gram19_leftRows.map Grid.ofRows
private theorem box19941_8_gram19_left_eq : splitChild? row19941Orientation.signs box19941_8_gram19_run0 0 0 4 11 (41348115526885) false = box19941_8_gram19_left := by decide +kernel

private def box19941_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram19_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram19_right : Option (Grid 12) := box19941_8_gram19_rightRows.map Grid.ofRows
private theorem box19941_8_gram19_right_eq : splitChild? row19941Orientation.signs box19941_8_gram19_run0 0 0 4 11 (41348115526885) true = box19941_8_gram19_right := by decide +kernel

private theorem box19941_8_gram20_run : box19941_8_gram19_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram19_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram19_left

private def box19941_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram19_left 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram20_left : Option (Grid 12) := box19941_8_gram20_leftRows.map Grid.ofRows
private theorem box19941_8_gram20_left_eq : splitChild? row19941Orientation.signs box19941_8_gram19_left 0 0 1 11 (29626527727397) false = box19941_8_gram20_left := by decide +kernel

private def box19941_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram19_left 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram20_right : Option (Grid 12) := box19941_8_gram20_rightRows.map Grid.ofRows
private theorem box19941_8_gram20_right_eq : splitChild? row19941Orientation.signs box19941_8_gram19_left 0 0 1 11 (29626527727397) true = box19941_8_gram20_right := by decide +kernel

private def box19941_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram20_left.bind (run row19941Orientation.signs 7 0x425343b1431054b142b140b1b031))).map Grid.toRows)
private def box19941_8_gram21_run0 : Option (Grid 12) := box19941_8_gram21_run0Rows.map Grid.ofRows
private theorem box19941_8_gram21_run0_eq : (box19941_8_gram20_left.bind (run row19941Orientation.signs 7 0x425343b1431054b142b140b1b031)) = box19941_8_gram21_run0 := by decide +kernel

private theorem box19941_8_gram21_run : box19941_8_gram20_left.bind (run row19941Orientation.signs 7 0x425343b1431054b142b140b1b031) = box19941_8_gram21_run0 :=
  box19941_8_gram21_run0_eq

private def box19941_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram21_run0 0 0 3 11 (-146842405722274) false).map Grid.toRows)
private def box19941_8_gram21_left : Option (Grid 12) := box19941_8_gram21_leftRows.map Grid.ofRows
private theorem box19941_8_gram21_left_eq : splitChild? row19941Orientation.signs box19941_8_gram21_run0 0 0 3 11 (-146842405722274) false = box19941_8_gram21_left := by decide +kernel

private def box19941_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram21_run0 0 0 3 11 (-146842405722274) true).map Grid.toRows)
private def box19941_8_gram21_right : Option (Grid 12) := box19941_8_gram21_rightRows.map Grid.ofRows
private theorem box19941_8_gram21_right_eq : splitChild? row19941Orientation.signs box19941_8_gram21_run0 0 0 3 11 (-146842405722274) true = box19941_8_gram21_right := by decide +kernel

private def box19941_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram21_left.bind (run row19941Orientation.signs 15 0x813080949083906284b093b860b481b3b943924343b140b1b671b731b031))).map Grid.toRows)
private def box19941_8_gram22_run0 : Option (Grid 12) := box19941_8_gram22_run0Rows.map Grid.ofRows
private theorem box19941_8_gram22_run0_eq : (box19941_8_gram21_left.bind (run row19941Orientation.signs 15 0x813080949083906284b093b860b481b3b943924343b140b1b671b731b031)) = box19941_8_gram22_run0 := by decide +kernel

private theorem box19941_8_gram22_run : box19941_8_gram21_left.bind (run row19941Orientation.signs 15 0x813080949083906284b093b860b481b3b943924343b140b1b671b731b031) = box19941_8_gram22_run0 :=
  box19941_8_gram22_run0_eq

def box19941_8_gram22 : Tree 12 := .close 15 0x813080949083906284b093b860b481b3b943924343b140b1b671b731b031
private theorem box19941_8_gram22_checked : box19941_8_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram22_run (by decide +kernel)

private def box19941_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram21_right.bind (run row19941Orientation.signs 19 0x9043906293b8609490849083b94392439062803184b064b093b884b381b3b943924343b1b031))).map Grid.toRows)
private def box19941_8_gram23_run0 : Option (Grid 12) := box19941_8_gram23_run0Rows.map Grid.ofRows
private theorem box19941_8_gram23_run0_eq : (box19941_8_gram21_right.bind (run row19941Orientation.signs 19 0x9043906293b8609490849083b94392439062803184b064b093b884b381b3b943924343b1b031)) = box19941_8_gram23_run0 := by decide +kernel

private theorem box19941_8_gram23_run : box19941_8_gram21_right.bind (run row19941Orientation.signs 19 0x9043906293b8609490849083b94392439062803184b064b093b884b381b3b943924343b1b031) = box19941_8_gram23_run0 :=
  box19941_8_gram23_run0_eq

def box19941_8_gram23 : Tree 12 := .close 19 0x9043906293b8609490849083b94392439062803184b064b093b884b381b3b943924343b1b031
private theorem box19941_8_gram23_checked : box19941_8_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram23_run (by decide +kernel)

def box19941_8_gram21 : Tree 12 := .split 7 0x425343b1431054b142b140b1b031 3 11 (-146842405722274) box19941_8_gram22 box19941_8_gram23
private theorem box19941_8_gram21_checked : box19941_8_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram21_run box19941_8_gram21_left_eq box19941_8_gram21_right_eq box19941_8_gram22_checked box19941_8_gram23_checked

private def box19941_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram20_right.bind (run row19941Orientation.signs 10 0x4310b07370b140b1b07354b170b1b671b051b731))).map Grid.toRows)
private def box19941_8_gram24_run0 : Option (Grid 12) := box19941_8_gram24_run0Rows.map Grid.ofRows
private theorem box19941_8_gram24_run0_eq : (box19941_8_gram20_right.bind (run row19941Orientation.signs 10 0x4310b07370b140b1b07354b170b1b671b051b731)) = box19941_8_gram24_run0 := by decide +kernel

private theorem box19941_8_gram24_run : box19941_8_gram20_right.bind (run row19941Orientation.signs 10 0x4310b07370b140b1b07354b170b1b671b051b731) = box19941_8_gram24_run0 :=
  box19941_8_gram24_run0_eq

private def box19941_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram24_run0 0 0 3 11 (-146842405722274) false).map Grid.toRows)
private def box19941_8_gram24_left : Option (Grid 12) := box19941_8_gram24_leftRows.map Grid.ofRows
private theorem box19941_8_gram24_left_eq : splitChild? row19941Orientation.signs box19941_8_gram24_run0 0 0 3 11 (-146842405722274) false = box19941_8_gram24_left := by decide +kernel

private def box19941_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram24_run0 0 0 3 11 (-146842405722274) true).map Grid.toRows)
private def box19941_8_gram24_right : Option (Grid 12) := box19941_8_gram24_rightRows.map Grid.ofRows
private theorem box19941_8_gram24_right_eq : splitChild? row19941Orientation.signs box19941_8_gram24_run0 0 0 3 11 (-146842405722274) true = box19941_8_gram24_right := by decide +kernel

private def box19941_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram24_left.bind (run row19941Orientation.signs 19 0x80949062923193b8b94090629231903160b49184817384b093b887b381b340b1b671b731b031))).map Grid.toRows)
private def box19941_8_gram25_run0 : Option (Grid 12) := box19941_8_gram25_run0Rows.map Grid.ofRows
private theorem box19941_8_gram25_run0_eq : (box19941_8_gram24_left.bind (run row19941Orientation.signs 19 0x80949062923193b8b94090629231903160b49184817384b093b887b381b340b1b671b731b031)) = box19941_8_gram25_run0 := by decide +kernel

private theorem box19941_8_gram25_run : box19941_8_gram24_left.bind (run row19941Orientation.signs 19 0x80949062923193b8b94090629231903160b49184817384b093b887b381b340b1b671b731b031) = box19941_8_gram25_run0 :=
  box19941_8_gram25_run0_eq

def box19941_8_gram25 : Tree 12 := .close 19 0x80949062923193b8b94090629231903160b49184817384b093b887b381b340b1b671b731b031
private theorem box19941_8_gram25_checked : box19941_8_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram25_run (by decide +kernel)

private def box19941_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram24_right.bind (run row19941Orientation.signs 29 0x86b0b680b6406420429660b48694425392436052653250b1b67163515341803184b064b061b0652093b860b450b481b34253b94343b140b1b031))).map Grid.toRows)
private def box19941_8_gram26_run0 : Option (Grid 12) := box19941_8_gram26_run0Rows.map Grid.ofRows
private theorem box19941_8_gram26_run0_eq : (box19941_8_gram24_right.bind (run row19941Orientation.signs 29 0x86b0b680b6406420429660b48694425392436052653250b1b67163515341803184b064b061b0652093b860b450b481b34253b94343b140b1b031)) = box19941_8_gram26_run0 := by decide +kernel

private theorem box19941_8_gram26_run : box19941_8_gram24_right.bind (run row19941Orientation.signs 29 0x86b0b680b6406420429660b48694425392436052653250b1b67163515341803184b064b061b0652093b860b450b481b34253b94343b140b1b031) = box19941_8_gram26_run0 :=
  box19941_8_gram26_run0_eq

def box19941_8_gram26 : Tree 12 := .close 29 0x86b0b680b6406420429660b48694425392436052653250b1b67163515341803184b064b061b0652093b860b450b481b34253b94343b140b1b031
private theorem box19941_8_gram26_checked : box19941_8_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram26_run (by decide +kernel)

def box19941_8_gram24 : Tree 12 := .split 10 0x4310b07370b140b1b07354b170b1b671b051b731 3 11 (-146842405722274) box19941_8_gram25 box19941_8_gram26
private theorem box19941_8_gram24_checked : box19941_8_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram24_run box19941_8_gram24_left_eq box19941_8_gram24_right_eq box19941_8_gram25_checked box19941_8_gram26_checked

def box19941_8_gram20 : Tree 12 := .split 0 0x0 1 11 (29626527727397) box19941_8_gram21 box19941_8_gram24
private theorem box19941_8_gram20_checked : box19941_8_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram20_run box19941_8_gram20_left_eq box19941_8_gram20_right_eq box19941_8_gram21_checked box19941_8_gram24_checked

private def box19941_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram19_right.bind (run row19941Orientation.signs 32 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b671637561536152653263756532637571b4653274b184b085b7637587b3b073653270b140b1657161b0851075bab07370b1b7a1b7a4a5b174b174baa1b4))).map Grid.toRows)
private def box19941_8_gram27_run0 : Option (Grid 12) := box19941_8_gram27_run0Rows.map Grid.ofRows
private theorem box19941_8_gram27_run0_eq : (box19941_8_gram19_right.bind (run row19941Orientation.signs 32 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b671637561536152653263756532637571b4653274b184b085b7637587b3b073653270b140b1657161b0851075bab07370b1b7a1b7a4a5b174b174baa1b4)) = box19941_8_gram27_run0 := by decide +kernel

private def box19941_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram27_run0.bind (run row19941Orientation.signs 31 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b67164988496867563758694615361526532))).map Grid.toRows)
private def box19941_8_gram27_run32 : Option (Grid 12) := box19941_8_gram27_run32Rows.map Grid.ofRows
private theorem box19941_8_gram27_run32_eq : (box19941_8_gram27_run0.bind (run row19941Orientation.signs 31 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b67164988496867563758694615361526532)) = box19941_8_gram27_run32 := by decide +kernel

private theorem box19941_8_gram27_run : box19941_8_gram19_right.bind (run row19941Orientation.signs 63 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b671637561536152653263756532637571b4653274b184b085b7637587b3b073653270b140b1657161b0851075bab07370b1b7a1b7a4a5b174b174baa1b4) = box19941_8_gram27_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b671637561536152653263756532637571b4653274b184b085b7637587b3b073653270b140b1657161b0851075bab07370b1b7a1b7a4a5b174b174baa1b4 box19941_8_gram27_run0_eq (box19941_8_gram27_run32_eq)

def box19941_8_gram27 : Tree 12 := .close 63 0xb641b63163b864988496867561b486946152653264b1b671b6416498849686756375869461536152653264b1b6716498849686756375869461536152653264b1b671637561536152653263756532637571b4653274b184b085b7637587b3b073653270b140b1657161b0851075bab07370b1b7a1b7a4a5b174b174baa1b4
private theorem box19941_8_gram27_checked : box19941_8_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram27_run (by decide +kernel)

def box19941_8_gram19 : Tree 12 := .split 7 0x7083817393b887b3b671b731b031 4 11 (41348115526885) box19941_8_gram20 box19941_8_gram27
private theorem box19941_8_gram19_checked : box19941_8_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram19_run box19941_8_gram19_left_eq box19941_8_gram19_right_eq box19941_8_gram20_checked box19941_8_gram27_checked

private def box19941_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031))).map Grid.toRows)
private def box19941_8_gram28_run0 : Option (Grid 12) := box19941_8_gram28_run0Rows.map Grid.ofRows
private theorem box19941_8_gram28_run0_eq : (box19941_8_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031)) = box19941_8_gram28_run0 := by decide +kernel

private theorem box19941_8_gram28_run : box19941_8_gram18_right.bind (run row19941Orientation.signs 4 0x81b0817387b3b031) = box19941_8_gram28_run0 :=
  box19941_8_gram28_run0_eq

private def box19941_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram28_left : Option (Grid 12) := box19941_8_gram28_leftRows.map Grid.ofRows
private theorem box19941_8_gram28_left_eq : splitChild? row19941Orientation.signs box19941_8_gram28_run0 0 0 4 11 (41348115526885) false = box19941_8_gram28_left := by decide +kernel

private def box19941_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram28_right : Option (Grid 12) := box19941_8_gram28_rightRows.map Grid.ofRows
private theorem box19941_8_gram28_right_eq : splitChild? row19941Orientation.signs box19941_8_gram28_run0 0 0 4 11 (41348115526885) true = box19941_8_gram28_right := by decide +kernel

private theorem box19941_8_gram29_run : box19941_8_gram28_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram28_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram28_left

private def box19941_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_left 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram29_left : Option (Grid 12) := box19941_8_gram29_leftRows.map Grid.ofRows
private theorem box19941_8_gram29_left_eq : splitChild? row19941Orientation.signs box19941_8_gram28_left 0 0 1 11 (29626527727397) false = box19941_8_gram29_left := by decide +kernel

private def box19941_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_left 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram29_right : Option (Grid 12) := box19941_8_gram29_rightRows.map Grid.ofRows
private theorem box19941_8_gram29_right_eq : splitChild? row19941Orientation.signs box19941_8_gram28_left 0 0 1 11 (29626527727397) true = box19941_8_gram29_right := by decide +kernel

private def box19941_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram29_left.bind (run row19941Orientation.signs 12 0x612050b4b052605254316520b21050b454b143b140b1b031))).map Grid.toRows)
private def box19941_8_gram30_run0 : Option (Grid 12) := box19941_8_gram30_run0Rows.map Grid.ofRows
private theorem box19941_8_gram30_run0_eq : (box19941_8_gram29_left.bind (run row19941Orientation.signs 12 0x612050b4b052605254316520b21050b454b143b140b1b031)) = box19941_8_gram30_run0 := by decide +kernel

private theorem box19941_8_gram30_run : box19941_8_gram29_left.bind (run row19941Orientation.signs 12 0x612050b4b052605254316520b21050b454b143b140b1b031) = box19941_8_gram30_run0 :=
  box19941_8_gram30_run0_eq

private def box19941_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram30_run0 0 0 3 11 (-123399230123299) false).map Grid.toRows)
private def box19941_8_gram30_left : Option (Grid 12) := box19941_8_gram30_leftRows.map Grid.ofRows
private theorem box19941_8_gram30_left_eq : splitChild? row19941Orientation.signs box19941_8_gram30_run0 0 0 3 11 (-123399230123299) false = box19941_8_gram30_left := by decide +kernel

private def box19941_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram30_run0 0 0 3 11 (-123399230123299) true).map Grid.toRows)
private def box19941_8_gram30_right : Option (Grid 12) := box19941_8_gram30_rightRows.map Grid.ofRows
private theorem box19941_8_gram30_right_eq : splitChild? row19941Orientation.signs box19941_8_gram30_run0 0 0 3 11 (-123399230123299) true = box19941_8_gram30_right := by decide +kernel

private def box19941_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram30_left.bind (run row19941Orientation.signs 32 0x809440939043906290326032324093b84296b9439243605242b140b1803164b021b0321093b850b484b381b34253b943b0526052653243b140b1b671b73121b06320b210))).map Grid.toRows)
private def box19941_8_gram31_run0 : Option (Grid 12) := box19941_8_gram31_run0Rows.map Grid.ofRows
private theorem box19941_8_gram31_run0_eq : (box19941_8_gram30_left.bind (run row19941Orientation.signs 32 0x809440939043906290326032324093b84296b9439243605242b140b1803164b021b0321093b850b484b381b34253b943b0526052653243b140b1b671b73121b06320b210)) = box19941_8_gram31_run0 := by decide +kernel

private def box19941_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram31_run0.bind (run row19941Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box19941_8_gram31_run32 : Option (Grid 12) := box19941_8_gram31_run32Rows.map Grid.ofRows
private theorem box19941_8_gram31_run32_eq : (box19941_8_gram31_run0.bind (run row19941Orientation.signs 2 0x80944093)) = box19941_8_gram31_run32 := by decide +kernel

private theorem box19941_8_gram31_run : box19941_8_gram30_left.bind (run row19941Orientation.signs 34 0x809440939043906290326032324093b84296b9439243605242b140b1803164b021b0321093b850b484b381b34253b943b0526052653243b140b1b671b73121b06320b210) = box19941_8_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809440939043906290326032324093b84296b9439243605242b140b1803164b021b0321093b850b484b381b34253b943b0526052653243b140b1b671b73121b06320b210 box19941_8_gram31_run0_eq (box19941_8_gram31_run32_eq)

def box19941_8_gram31 : Tree 12 := .close 34 0x809440939043906290326032324093b84296b9439243605242b140b1803164b021b0321093b850b484b381b34253b943b0526052653243b140b1b671b73121b06320b210
private theorem box19941_8_gram31_checked : box19941_8_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram31_run (by decide +kernel)

private def box19941_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram30_right.bind (run row19941Orientation.signs 12 0x312032b52153536265323251532121b0b253b052b031b210))).map Grid.toRows)
private def box19941_8_gram32_run0 : Option (Grid 12) := box19941_8_gram32_run0Rows.map Grid.ofRows
private theorem box19941_8_gram32_run0_eq : (box19941_8_gram30_right.bind (run row19941Orientation.signs 12 0x312032b52153536265323251532121b0b253b052b031b210)) = box19941_8_gram32_run0 := by decide +kernel

private theorem box19941_8_gram32_run : box19941_8_gram30_right.bind (run row19941Orientation.signs 12 0x312032b52153536265323251532121b0b253b052b031b210) = box19941_8_gram32_run0 :=
  box19941_8_gram32_run0_eq

def box19941_8_gram32 : Tree 12 := .close 12 0x312032b52153536265323251532121b0b253b052b031b210
private theorem box19941_8_gram32_checked : box19941_8_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram32_run (by decide +kernel)

def box19941_8_gram30 : Tree 12 := .split 12 0x612050b4b052605254316520b21050b454b143b140b1b031 3 11 (-123399230123299) box19941_8_gram31 box19941_8_gram32
private theorem box19941_8_gram30_checked : box19941_8_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram30_run box19941_8_gram30_left_eq box19941_8_gram30_right_eq box19941_8_gram31_checked box19941_8_gram32_checked

private def box19941_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram29_right.bind (run row19941Orientation.signs 32 0x906464539043604390626052653263b19231903164b061b02150b640531093b8918481b3b9436052653250b1435184b064b06520b31050b454b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_8_gram33_run0 : Option (Grid 12) := box19941_8_gram33_run0Rows.map Grid.ofRows
private theorem box19941_8_gram33_run0_eq : (box19941_8_gram29_right.bind (run row19941Orientation.signs 32 0x906464539043604390626052653263b19231903164b061b02150b640531093b8918481b3b9436052653250b1435184b064b06520b31050b454b143b140b1b671b051b731b031)) = box19941_8_gram33_run0 := by decide +kernel

private def box19941_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram33_run0.bind (run row19941Orientation.signs 3 0x906464539043))).map Grid.toRows)
private def box19941_8_gram33_run32 : Option (Grid 12) := box19941_8_gram33_run32Rows.map Grid.ofRows
private theorem box19941_8_gram33_run32_eq : (box19941_8_gram33_run0.bind (run row19941Orientation.signs 3 0x906464539043)) = box19941_8_gram33_run32 := by decide +kernel

private theorem box19941_8_gram33_run : box19941_8_gram29_right.bind (run row19941Orientation.signs 35 0x906464539043604390626052653263b19231903164b061b02150b640531093b8918481b3b9436052653250b1435184b064b06520b31050b454b143b140b1b671b051b731b031) = box19941_8_gram33_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x906464539043604390626052653263b19231903164b061b02150b640531093b8918481b3b9436052653250b1435184b064b06520b31050b454b143b140b1b671b051b731b031 box19941_8_gram33_run0_eq (box19941_8_gram33_run32_eq)

def box19941_8_gram33 : Tree 12 := .close 35 0x906464539043604390626052653263b19231903164b061b02150b640531093b8918481b3b9436052653250b1435184b064b06520b31050b454b143b140b1b671b051b731b031
private theorem box19941_8_gram33_checked : box19941_8_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram33_run (by decide +kernel)

def box19941_8_gram29 : Tree 12 := .split 0 0x0 1 11 (29626527727397) box19941_8_gram30 box19941_8_gram33
private theorem box19941_8_gram29_checked : box19941_8_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram29_run box19941_8_gram29_left_eq box19941_8_gram29_right_eq box19941_8_gram30_checked box19941_8_gram33_checked

private theorem box19941_8_gram34_run : box19941_8_gram28_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram28_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram28_right

private def box19941_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_right 0 0 1 11 (29626527727397) false).map Grid.toRows)
private def box19941_8_gram34_left : Option (Grid 12) := box19941_8_gram34_leftRows.map Grid.ofRows
private theorem box19941_8_gram34_left_eq : splitChild? row19941Orientation.signs box19941_8_gram28_right 0 0 1 11 (29626527727397) false = box19941_8_gram34_left := by decide +kernel

private def box19941_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram28_right 0 0 1 11 (29626527727397) true).map Grid.toRows)
private def box19941_8_gram34_right : Option (Grid 12) := box19941_8_gram34_rightRows.map Grid.ofRows
private theorem box19941_8_gram34_right_eq : splitChild? row19941Orientation.signs box19941_8_gram28_right 0 0 1 11 (29626527727397) true = box19941_8_gram34_right := by decide +kernel

private def box19941_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram34_left.bind (run row19941Orientation.signs 10 0x2153b052b210b052a5b1b7a16571b210a1b4b031))).map Grid.toRows)
private def box19941_8_gram35_run0 : Option (Grid 12) := box19941_8_gram35_run0Rows.map Grid.ofRows
private theorem box19941_8_gram35_run0_eq : (box19941_8_gram34_left.bind (run row19941Orientation.signs 10 0x2153b052b210b052a5b1b7a16571b210a1b4b031)) = box19941_8_gram35_run0 := by decide +kernel

private theorem box19941_8_gram35_run : box19941_8_gram34_left.bind (run row19941Orientation.signs 10 0x2153b052b210b052a5b1b7a16571b210a1b4b031) = box19941_8_gram35_run0 :=
  box19941_8_gram35_run0_eq

private def box19941_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram35_run0 0 0 3 11 (-123399230123299) false).map Grid.toRows)
private def box19941_8_gram35_left : Option (Grid 12) := box19941_8_gram35_leftRows.map Grid.ofRows
private theorem box19941_8_gram35_left_eq : splitChild? row19941Orientation.signs box19941_8_gram35_run0 0 0 3 11 (-123399230123299) false = box19941_8_gram35_left := by decide +kernel

private def box19941_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram35_run0 0 0 3 11 (-123399230123299) true).map Grid.toRows)
private def box19941_8_gram35_right : Option (Grid 12) := box19941_8_gram35_rightRows.map Grid.ofRows
private theorem box19941_8_gram35_right_eq : splitChild? row19941Orientation.signs box19941_8_gram35_run0 0 0 3 11 (-123399230123299) true = box19941_8_gram35_right := by decide +kernel

private def box19941_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram35_left.bind (run row19941Orientation.signs 32 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430321075ba637571b32153b05260526532603285b142b140b1b7a1502121b06320b210321075ba74ba84b381b371b32153b052605243b1b731502121b0b2103210))).map Grid.toRows)
private def box19941_8_gram36_run0 : Option (Grid 12) := box19941_8_gram36_run0Rows.map Grid.ofRows
private theorem box19941_8_gram36_run0_eq : (box19941_8_gram35_left.bind (run row19941Orientation.signs 32 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430321075ba637571b32153b05260526532603285b142b140b1b7a1502121b06320b210321075ba74ba84b381b371b32153b052605243b1b731502121b0b2103210)) = box19941_8_gram36_run0 := by decide +kernel

private def box19941_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram36_run0.bind (run row19941Orientation.signs 28 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430))).map Grid.toRows)
private def box19941_8_gram36_run32 : Option (Grid 12) := box19941_8_gram36_run32Rows.map Grid.ofRows
private theorem box19941_8_gram36_run32_eq : (box19941_8_gram36_run0.bind (run row19941Orientation.signs 28 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430)) = box19941_8_gram36_run32 := by decide +kernel

private theorem box19941_8_gram36_run : box19941_8_gram35_left.bind (run row19941Orientation.signs 60 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430321075ba637571b32153b05260526532603285b142b140b1b7a1502121b06320b210321075ba74ba84b381b371b32153b052605243b1b731502121b0b2103210) = box19941_8_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430321075ba637571b32153b05260526532603285b142b140b1b7a1502121b06320b210321075ba74ba84b381b371b32153b052605243b1b731502121b0b2103210 box19941_8_gram36_run0_eq (box19941_8_gram36_run32_eq)

def box19941_8_gram36 : Tree 12 := .close 60 0x6432436063406498849642768675637586946043653274b172b1643075ba649886756375869487b360526532603240b1b7a1502121b06430321075ba637571b32153b05260526532603285b142b140b1b7a1502121b06320b210321075ba74ba84b381b371b32153b052605243b1b731502121b0b2103210
private theorem box19941_8_gram36_checked : box19941_8_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram36_run (by decide +kernel)

private def box19941_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram35_right.bind (run row19941Orientation.signs 10 0x312032b52153536265323251532121b0b253b031))).map Grid.toRows)
private def box19941_8_gram37_run0 : Option (Grid 12) := box19941_8_gram37_run0Rows.map Grid.ofRows
private theorem box19941_8_gram37_run0_eq : (box19941_8_gram35_right.bind (run row19941Orientation.signs 10 0x312032b52153536265323251532121b0b253b031)) = box19941_8_gram37_run0 := by decide +kernel

private theorem box19941_8_gram37_run : box19941_8_gram35_right.bind (run row19941Orientation.signs 10 0x312032b52153536265323251532121b0b253b031) = box19941_8_gram37_run0 :=
  box19941_8_gram37_run0_eq

def box19941_8_gram37 : Tree 12 := .close 10 0x312032b52153536265323251532121b0b253b031
private theorem box19941_8_gram37_checked : box19941_8_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram37_run (by decide +kernel)

def box19941_8_gram35 : Tree 12 := .split 10 0x2153b052b210b052a5b1b7a16571b210a1b4b031 3 11 (-123399230123299) box19941_8_gram36 box19941_8_gram37
private theorem box19941_8_gram35_checked : box19941_8_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram35_run box19941_8_gram35_left_eq box19941_8_gram35_right_eq box19941_8_gram36_checked box19941_8_gram37_checked

private def box19941_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram34_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b64080b3b6526052653243b150b1b6714351b73161b06520b310531050b454b140b1b671b051b731b031b210))).map Grid.toRows)
private def box19941_8_gram38_run0 : Option (Grid 12) := box19941_8_gram38_run0Rows.map Grid.ofRows
private theorem box19941_8_gram38_run0_eq : (box19941_8_gram34_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b64080b3b6526052653243b150b1b6714351b73161b06520b310531050b454b140b1b671b051b731b031b210)) = box19941_8_gram38_run0 := by decide +kernel

private theorem box19941_8_gram38_run : box19941_8_gram34_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b64080b3b6526052653243b150b1b6714351b73161b06520b310531050b454b140b1b671b051b731b031b210) = box19941_8_gram38_run0 :=
  box19941_8_gram38_run0_eq

def box19941_8_gram38 : Tree 12 := .close 30 0x849686946453653263b186b084b061b0b64080b3b6526052653243b150b1b6714351b73161b06520b310531050b454b140b1b671b051b731b031b210
private theorem box19941_8_gram38_checked : box19941_8_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram38_run (by decide +kernel)

def box19941_8_gram34 : Tree 12 := .split 0 0x0 1 11 (29626527727397) box19941_8_gram35 box19941_8_gram38
private theorem box19941_8_gram34_checked : box19941_8_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram34_run box19941_8_gram34_left_eq box19941_8_gram34_right_eq box19941_8_gram35_checked box19941_8_gram38_checked

def box19941_8_gram28 : Tree 12 := .split 4 0x81b0817387b3b031 4 11 (41348115526885) box19941_8_gram29 box19941_8_gram34
private theorem box19941_8_gram28_checked : box19941_8_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram28_run box19941_8_gram28_left_eq box19941_8_gram28_right_eq box19941_8_gram29_checked box19941_8_gram34_checked

def box19941_8_gram18 : Tree 12 := .split 5 0x4371b652b05274b1b251 3 11 (-135120817922786) box19941_8_gram19 box19941_8_gram28
private theorem box19941_8_gram18_checked : box19941_8_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram18_run box19941_8_gram18_left_eq box19941_8_gram18_right_eq box19941_8_gram19_checked box19941_8_gram28_checked

private theorem box19941_8_gram39_run : box19941_8_gram17_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram17_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram17_right

private def box19941_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram17_right 0 0 3 11 (-135120817922786) false).map Grid.toRows)
private def box19941_8_gram39_left : Option (Grid 12) := box19941_8_gram39_leftRows.map Grid.ofRows
private theorem box19941_8_gram39_left_eq : splitChild? row19941Orientation.signs box19941_8_gram17_right 0 0 3 11 (-135120817922786) false = box19941_8_gram39_left := by decide +kernel

private def box19941_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram17_right 0 0 3 11 (-135120817922786) true).map Grid.toRows)
private def box19941_8_gram39_right : Option (Grid 12) := box19941_8_gram39_rightRows.map Grid.ofRows
private theorem box19941_8_gram39_right_eq : splitChild? row19941Orientation.signs box19941_8_gram17_right 0 0 3 11 (-135120817922786) true = box19941_8_gram39_right := by decide +kernel

private def box19941_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram39_left.bind (run row19941Orientation.signs 5 0x9083817393b887b3b731))).map Grid.toRows)
private def box19941_8_gram40_run0 : Option (Grid 12) := box19941_8_gram40_run0Rows.map Grid.ofRows
private theorem box19941_8_gram40_run0_eq : (box19941_8_gram39_left.bind (run row19941Orientation.signs 5 0x9083817393b887b3b731)) = box19941_8_gram40_run0 := by decide +kernel

private theorem box19941_8_gram40_run : box19941_8_gram39_left.bind (run row19941Orientation.signs 5 0x9083817393b887b3b731) = box19941_8_gram40_run0 :=
  box19941_8_gram40_run0_eq

private def box19941_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram40_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram40_left : Option (Grid 12) := box19941_8_gram40_leftRows.map Grid.ofRows
private theorem box19941_8_gram40_left_eq : splitChild? row19941Orientation.signs box19941_8_gram40_run0 0 0 4 11 (41348115526885) false = box19941_8_gram40_left := by decide +kernel

private def box19941_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram40_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram40_right : Option (Grid 12) := box19941_8_gram40_rightRows.map Grid.ofRows
private theorem box19941_8_gram40_right_eq : splitChild? row19941Orientation.signs box19941_8_gram40_run0 0 0 4 11 (41348115526885) true = box19941_8_gram40_right := by decide +kernel

private def box19941_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram40_left.bind (run row19941Orientation.signs 4 0x705175baa5b454b1))).map Grid.toRows)
private def box19941_8_gram41_run0 : Option (Grid 12) := box19941_8_gram41_run0Rows.map Grid.ofRows
private theorem box19941_8_gram41_run0_eq : (box19941_8_gram40_left.bind (run row19941Orientation.signs 4 0x705175baa5b454b1)) = box19941_8_gram41_run0 := by decide +kernel

private theorem box19941_8_gram41_run : box19941_8_gram40_left.bind (run row19941Orientation.signs 4 0x705175baa5b454b1) = box19941_8_gram41_run0 :=
  box19941_8_gram41_run0_eq

private def box19941_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram41_run0 0 0 1 11 (53069703326372) false).map Grid.toRows)
private def box19941_8_gram41_left : Option (Grid 12) := box19941_8_gram41_leftRows.map Grid.ofRows
private theorem box19941_8_gram41_left_eq : splitChild? row19941Orientation.signs box19941_8_gram41_run0 0 0 1 11 (53069703326372) false = box19941_8_gram41_left := by decide +kernel

private def box19941_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram41_run0 0 0 1 11 (53069703326372) true).map Grid.toRows)
private def box19941_8_gram41_right : Option (Grid 12) := box19941_8_gram41_rightRows.map Grid.ofRows
private theorem box19941_8_gram41_right_eq : splitChild? row19941Orientation.signs box19941_8_gram41_run0 0 0 1 11 (53069703326372) true = box19941_8_gram41_right := by decide +kernel

private def box19941_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram41_left.bind (run row19941Orientation.signs 13 0x65326320605250b140b1b07370b16571b073b652b671b251b051))).map Grid.toRows)
private def box19941_8_gram42_run0 : Option (Grid 12) := box19941_8_gram42_run0Rows.map Grid.ofRows
private theorem box19941_8_gram42_run0_eq : (box19941_8_gram41_left.bind (run row19941Orientation.signs 13 0x65326320605250b140b1b07370b16571b073b652b671b251b051)) = box19941_8_gram42_run0 := by decide +kernel

private theorem box19941_8_gram42_run : box19941_8_gram41_left.bind (run row19941Orientation.signs 13 0x65326320605250b140b1b07370b16571b073b652b671b251b051) = box19941_8_gram42_run0 :=
  box19941_8_gram42_run0_eq

private def box19941_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram42_run0 0 0 3 11 (-146842405722274) false).map Grid.toRows)
private def box19941_8_gram42_left : Option (Grid 12) := box19941_8_gram42_leftRows.map Grid.ofRows
private theorem box19941_8_gram42_left_eq : splitChild? row19941Orientation.signs box19941_8_gram42_run0 0 0 3 11 (-146842405722274) false = box19941_8_gram42_left := by decide +kernel

private def box19941_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram42_run0 0 0 3 11 (-146842405722274) true).map Grid.toRows)
private def box19941_8_gram42_right : Option (Grid 12) := box19941_8_gram42_rightRows.map Grid.ofRows
private theorem box19941_8_gram42_right_eq : splitChild? row19941Orientation.signs box19941_8_gram42_run0 0 0 3 11 (-146842405722274) true = box19941_8_gram42_right := by decide +kernel

private def box19941_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram42_left.bind (run row19941Orientation.signs 20 0x8130809490629231903160b491848173605250b140b184b093b887b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_8_gram43_run0 : Option (Grid 12) := box19941_8_gram43_run0Rows.map Grid.ofRows
private theorem box19941_8_gram43_run0_eq : (box19941_8_gram42_left.bind (run row19941Orientation.signs 20 0x8130809490629231903160b491848173605250b140b184b093b887b381b3b07370b1b671b731b031)) = box19941_8_gram43_run0 := by decide +kernel

private theorem box19941_8_gram43_run : box19941_8_gram42_left.bind (run row19941Orientation.signs 20 0x8130809490629231903160b491848173605250b140b184b093b887b381b3b07370b1b671b731b031) = box19941_8_gram43_run0 :=
  box19941_8_gram43_run0_eq

def box19941_8_gram43 : Tree 12 := .close 20 0x8130809490629231903160b491848173605250b140b184b093b887b381b3b07370b1b671b731b031
private theorem box19941_8_gram43_checked : box19941_8_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram43_run (by decide +kernel)

private def box19941_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram42_right.bind (run row19941Orientation.signs 31 0x9084906490626052653260b163519231903164b061b0b68093b861b48694918460526532b671635184b064b081b061b0b94081b39062605250b140b1b031))).map Grid.toRows)
private def box19941_8_gram44_run0 : Option (Grid 12) := box19941_8_gram44_run0Rows.map Grid.ofRows
private theorem box19941_8_gram44_run0_eq : (box19941_8_gram42_right.bind (run row19941Orientation.signs 31 0x9084906490626052653260b163519231903164b061b0b68093b861b48694918460526532b671635184b064b081b061b0b94081b39062605250b140b1b031)) = box19941_8_gram44_run0 := by decide +kernel

private theorem box19941_8_gram44_run : box19941_8_gram42_right.bind (run row19941Orientation.signs 31 0x9084906490626052653260b163519231903164b061b0b68093b861b48694918460526532b671635184b064b081b061b0b94081b39062605250b140b1b031) = box19941_8_gram44_run0 :=
  box19941_8_gram44_run0_eq

def box19941_8_gram44 : Tree 12 := .close 31 0x9084906490626052653260b163519231903164b061b0b68093b861b48694918460526532b671635184b064b081b061b0b94081b39062605250b140b1b031
private theorem box19941_8_gram44_checked : box19941_8_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram44_run (by decide +kernel)

def box19941_8_gram42 : Tree 12 := .split 13 0x65326320605250b140b1b07370b16571b073b652b671b251b051 3 11 (-146842405722274) box19941_8_gram43 box19941_8_gram44
private theorem box19941_8_gram42_checked : box19941_8_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram42_run box19941_8_gram42_left_eq box19941_8_gram42_right_eq box19941_8_gram43_checked box19941_8_gram44_checked

private def box19941_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram41_right.bind (run row19941Orientation.signs 22 0x61b460b484b06052653250b140b16320b073605264b170b150b1b0737081b671657181b3b652b251b051b731))).map Grid.toRows)
private def box19941_8_gram45_run0 : Option (Grid 12) := box19941_8_gram45_run0Rows.map Grid.ofRows
private theorem box19941_8_gram45_run0_eq : (box19941_8_gram41_right.bind (run row19941Orientation.signs 22 0x61b460b484b06052653250b140b16320b073605264b170b150b1b0737081b671657181b3b652b251b051b731)) = box19941_8_gram45_run0 := by decide +kernel

private theorem box19941_8_gram45_run : box19941_8_gram41_right.bind (run row19941Orientation.signs 22 0x61b460b484b06052653250b140b16320b073605264b170b150b1b0737081b671657181b3b652b251b051b731) = box19941_8_gram45_run0 :=
  box19941_8_gram45_run0_eq

private def box19941_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram45_run0 0 0 3 11 (-146842405722274) false).map Grid.toRows)
private def box19941_8_gram45_left : Option (Grid 12) := box19941_8_gram45_leftRows.map Grid.ofRows
private theorem box19941_8_gram45_left_eq : splitChild? row19941Orientation.signs box19941_8_gram45_run0 0 0 3 11 (-146842405722274) false = box19941_8_gram45_left := by decide +kernel

private def box19941_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram45_run0 0 0 3 11 (-146842405722274) true).map Grid.toRows)
private def box19941_8_gram45_right : Option (Grid 12) := box19941_8_gram45_rightRows.map Grid.ofRows
private theorem box19941_8_gram45_right_eq : splitChild? row19941Orientation.signs box19941_8_gram45_run0 0 0 3 11 (-146842405722274) true = box19941_8_gram45_right := by decide +kernel

private def box19941_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram45_left.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19231903184b02130321093b860b4918487b381b380b370b3b073215364b153b1b971b671b731b0316120))).map Grid.toRows)
private def box19941_8_gram46_run0 : Option (Grid 12) := box19941_8_gram46_run0Rows.map Grid.ofRows
private theorem box19941_8_gram46_run0_eq : (box19941_8_gram45_left.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19231903184b02130321093b860b4918487b381b380b370b3b073215364b153b1b971b671b731b0316120)) = box19941_8_gram46_run0 := by decide +kernel

private theorem box19941_8_gram46_run : box19941_8_gram45_left.bind (run row19941Orientation.signs 28 0x4098809480739062605250b140b19231903184b02130321093b860b4918487b381b380b370b3b073215364b153b1b971b671b731b0316120) = box19941_8_gram46_run0 :=
  box19941_8_gram46_run0_eq

def box19941_8_gram46 : Tree 12 := .close 28 0x4098809480739062605250b140b19231903184b02130321093b860b4918487b381b380b370b3b073215364b153b1b971b671b731b0316120
private theorem box19941_8_gram46_checked : box19941_8_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram46_run (by decide +kernel)

private def box19941_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram45_right.bind (run row19941Orientation.signs 25 0x93414390913093b890b8b051b940906250629231903160b4918484b064b08173605250b140b187b381b3b07343b1b6716120))).map Grid.toRows)
private def box19941_8_gram47_run0 : Option (Grid 12) := box19941_8_gram47_run0Rows.map Grid.ofRows
private theorem box19941_8_gram47_run0_eq : (box19941_8_gram45_right.bind (run row19941Orientation.signs 25 0x93414390913093b890b8b051b940906250629231903160b4918484b064b08173605250b140b187b381b3b07343b1b6716120)) = box19941_8_gram47_run0 := by decide +kernel

private theorem box19941_8_gram47_run : box19941_8_gram45_right.bind (run row19941Orientation.signs 25 0x93414390913093b890b8b051b940906250629231903160b4918484b064b08173605250b140b187b381b3b07343b1b6716120) = box19941_8_gram47_run0 :=
  box19941_8_gram47_run0_eq

def box19941_8_gram47 : Tree 12 := .close 25 0x93414390913093b890b8b051b940906250629231903160b4918484b064b08173605250b140b187b381b3b07343b1b6716120
private theorem box19941_8_gram47_checked : box19941_8_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram47_run (by decide +kernel)

def box19941_8_gram45 : Tree 12 := .split 22 0x61b460b484b06052653250b140b16320b073605264b170b150b1b0737081b671657181b3b652b251b051b731 3 11 (-146842405722274) box19941_8_gram46 box19941_8_gram47
private theorem box19941_8_gram45_checked : box19941_8_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram45_run box19941_8_gram45_left_eq box19941_8_gram45_right_eq box19941_8_gram46_checked box19941_8_gram47_checked

def box19941_8_gram41 : Tree 12 := .split 4 0x705175baa5b454b1 1 11 (53069703326372) box19941_8_gram42 box19941_8_gram45
private theorem box19941_8_gram41_checked : box19941_8_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram41_run box19941_8_gram41_left_eq box19941_8_gram41_right_eq box19941_8_gram42_checked box19941_8_gram45_checked

private def box19941_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram40_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_8_gram48_run0 : Option (Grid 12) := box19941_8_gram48_run0Rows.map Grid.ofRows
private theorem box19941_8_gram48_run0_eq : (box19941_8_gram40_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_8_gram48_run0 := by decide +kernel

private theorem box19941_8_gram48_run : box19941_8_gram40_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_8_gram48_run0 :=
  box19941_8_gram48_run0_eq

private def box19941_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram48_run0 0 0 1 11 (53069703326372) false).map Grid.toRows)
private def box19941_8_gram48_left : Option (Grid 12) := box19941_8_gram48_leftRows.map Grid.ofRows
private theorem box19941_8_gram48_left_eq : splitChild? row19941Orientation.signs box19941_8_gram48_run0 0 0 1 11 (53069703326372) false = box19941_8_gram48_left := by decide +kernel

private def box19941_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram48_run0 0 0 1 11 (53069703326372) true).map Grid.toRows)
private def box19941_8_gram48_right : Option (Grid 12) := box19941_8_gram48_rightRows.map Grid.ofRows
private theorem box19941_8_gram48_right_eq : splitChild? row19941Orientation.signs box19941_8_gram48_run0 0 0 1 11 (53069703326372) true = box19941_8_gram48_right := by decide +kernel

private def box19941_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram48_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741))).map Grid.toRows)
private def box19941_8_gram49_run0 : Option (Grid 12) := box19941_8_gram49_run0Rows.map Grid.ofRows
private theorem box19941_8_gram49_run0_eq : (box19941_8_gram48_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741)) = box19941_8_gram49_run0 := by decide +kernel

private theorem box19941_8_gram49_run : box19941_8_gram48_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741) = box19941_8_gram49_run0 :=
  box19941_8_gram49_run0_eq

def box19941_8_gram49 : Tree 12 := .close 8 0xb7a1b74174ba71baa1b4b7a474b1b741
private theorem box19941_8_gram49_checked : box19941_8_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram49_run (by decide +kernel)

private def box19941_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram48_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_8_gram50_run0 : Option (Grid 12) := box19941_8_gram50_run0Rows.map Grid.ofRows
private theorem box19941_8_gram50_run0_eq : (box19941_8_gram48_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b74174ba71baa1b4b731)) = box19941_8_gram50_run0 := by decide +kernel

private theorem box19941_8_gram50_run : box19941_8_gram48_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b74174ba71baa1b4b731) = box19941_8_gram50_run0 :=
  box19941_8_gram50_run0_eq

def box19941_8_gram50 : Tree 12 := .close 8 0xb1a7b7a474b1b74174ba71baa1b4b731
private theorem box19941_8_gram50_checked : box19941_8_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram50_run (by decide +kernel)

def box19941_8_gram48 : Tree 12 := .split 1 0x74ba 1 11 (53069703326372) box19941_8_gram49 box19941_8_gram50
private theorem box19941_8_gram48_checked : box19941_8_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram48_run box19941_8_gram48_left_eq box19941_8_gram48_right_eq box19941_8_gram49_checked box19941_8_gram50_checked

def box19941_8_gram40 : Tree 12 := .split 5 0x9083817393b887b3b731 4 11 (41348115526885) box19941_8_gram41 box19941_8_gram48
private theorem box19941_8_gram40_checked : box19941_8_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram40_run box19941_8_gram40_left_eq box19941_8_gram40_right_eq box19941_8_gram41_checked box19941_8_gram48_checked

private theorem box19941_8_gram51_run : box19941_8_gram39_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram39_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram39_right

private def box19941_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram39_right 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram51_left : Option (Grid 12) := box19941_8_gram51_leftRows.map Grid.ofRows
private theorem box19941_8_gram51_left_eq : splitChild? row19941Orientation.signs box19941_8_gram39_right 0 0 4 11 (41348115526885) false = box19941_8_gram51_left := by decide +kernel

private def box19941_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram39_right 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram51_right : Option (Grid 12) := box19941_8_gram51_rightRows.map Grid.ofRows
private theorem box19941_8_gram51_right_eq : splitChild? row19941Orientation.signs box19941_8_gram39_right 0 0 4 11 (41348115526885) true = box19941_8_gram51_right := by decide +kernel

private theorem box19941_8_gram52_run : box19941_8_gram51_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram51_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram51_left

private def box19941_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram51_left 0 0 1 11 (53069703326372) false).map Grid.toRows)
private def box19941_8_gram52_left : Option (Grid 12) := box19941_8_gram52_leftRows.map Grid.ofRows
private theorem box19941_8_gram52_left_eq : splitChild? row19941Orientation.signs box19941_8_gram51_left 0 0 1 11 (53069703326372) false = box19941_8_gram52_left := by decide +kernel

private def box19941_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram51_left 0 0 1 11 (53069703326372) true).map Grid.toRows)
private def box19941_8_gram52_right : Option (Grid 12) := box19941_8_gram52_rightRows.map Grid.ofRows
private theorem box19941_8_gram52_right_eq : splitChild? row19941Orientation.signs box19941_8_gram51_left 0 0 1 11 (53069703326372) true = box19941_8_gram52_right := by decide +kernel

private def box19941_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram52_left.bind (run row19941Orientation.signs 29 0x205454b34293b45392534253954353b1b310321093b82153b94350b140b153415431b031b31093b8b943b04343b14371435195a474b154b1b051))).map Grid.toRows)
private def box19941_8_gram53_run0 : Option (Grid 12) := box19941_8_gram53_run0Rows.map Grid.ofRows
private theorem box19941_8_gram53_run0_eq : (box19941_8_gram52_left.bind (run row19941Orientation.signs 29 0x205454b34293b45392534253954353b1b310321093b82153b94350b140b153415431b031b31093b8b943b04343b14371435195a474b154b1b051)) = box19941_8_gram53_run0 := by decide +kernel

private theorem box19941_8_gram53_run : box19941_8_gram52_left.bind (run row19941Orientation.signs 29 0x205454b34293b45392534253954353b1b310321093b82153b94350b140b153415431b031b31093b8b943b04343b14371435195a474b154b1b051) = box19941_8_gram53_run0 :=
  box19941_8_gram53_run0_eq

def box19941_8_gram53 : Tree 12 := .close 29 0x205454b34293b45392534253954353b1b310321093b82153b94350b140b153415431b031b31093b8b943b04343b14371435195a474b154b1b051
private theorem box19941_8_gram53_checked : box19941_8_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram53_run (by decide +kernel)

private def box19941_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_8_gram54_run0 : Option (Grid 12) := box19941_8_gram54_run0Rows.map Grid.ofRows
private theorem box19941_8_gram54_run0_eq : (box19941_8_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731)) = box19941_8_gram54_run0 := by decide +kernel

private theorem box19941_8_gram54_run : box19941_8_gram52_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731) = box19941_8_gram54_run0 :=
  box19941_8_gram54_run0_eq

private def box19941_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram54_run0 0 0 3 11 (-123399230123299) false).map Grid.toRows)
private def box19941_8_gram54_left : Option (Grid 12) := box19941_8_gram54_leftRows.map Grid.ofRows
private theorem box19941_8_gram54_left_eq : splitChild? row19941Orientation.signs box19941_8_gram54_run0 0 0 3 11 (-123399230123299) false = box19941_8_gram54_left := by decide +kernel

private def box19941_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram54_run0 0 0 3 11 (-123399230123299) true).map Grid.toRows)
private def box19941_8_gram54_right : Option (Grid 12) := box19941_8_gram54_rightRows.map Grid.ofRows
private theorem box19941_8_gram54_right_eq : splitChild? row19941Orientation.signs box19941_8_gram54_run0 0 0 3 11 (-123399230123299) true = box19941_8_gram54_right := by decide +kernel

private def box19941_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram54_left.bind (run row19941Orientation.signs 26 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b140b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_8_gram55_run0 : Option (Grid 12) := box19941_8_gram55_run0Rows.map Grid.ofRows
private theorem box19941_8_gram55_run0_eq : (box19941_8_gram54_left.bind (run row19941Orientation.signs 26 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b140b1708187b381b3b073b731)) = box19941_8_gram55_run0 := by decide +kernel

private theorem box19941_8_gram55_run : box19941_8_gram54_left.bind (run row19941Orientation.signs 26 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b140b1708187b381b3b073b731) = box19941_8_gram55_run0 :=
  box19941_8_gram55_run0_eq

def box19941_8_gram55 : Tree 12 := .close 26 0x6540652060b460526532b67164b061b0b73063206052653250b140b1b671b031652050b4b07370b140b1708187b381b3b073b731
private theorem box19941_8_gram55_checked : box19941_8_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram55_run (by decide +kernel)

private def box19941_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram54_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_8_gram56_run0 : Option (Grid 12) := box19941_8_gram56_run0Rows.map Grid.ofRows
private theorem box19941_8_gram56_run0_eq : (box19941_8_gram54_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_8_gram56_run0 := by decide +kernel

private theorem box19941_8_gram56_run : box19941_8_gram54_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_8_gram56_run0 :=
  box19941_8_gram56_run0_eq

def box19941_8_gram56 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_8_gram56_checked : box19941_8_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram56_run (by decide +kernel)

def box19941_8_gram54 : Tree 12 := .split 9 0xb073705175baa5b4b65254b1b251b051b731 3 11 (-123399230123299) box19941_8_gram55 box19941_8_gram56
private theorem box19941_8_gram54_checked : box19941_8_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram54_run box19941_8_gram54_left_eq box19941_8_gram54_right_eq box19941_8_gram55_checked box19941_8_gram56_checked

def box19941_8_gram52 : Tree 12 := .split 0 0x0 1 11 (53069703326372) box19941_8_gram53 box19941_8_gram54
private theorem box19941_8_gram52_checked : box19941_8_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram52_run box19941_8_gram52_left_eq box19941_8_gram52_right_eq box19941_8_gram53_checked box19941_8_gram54_checked

private def box19941_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram51_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_8_gram57_run0 : Option (Grid 12) := box19941_8_gram57_run0Rows.map Grid.ofRows
private theorem box19941_8_gram57_run0_eq : (box19941_8_gram51_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_8_gram57_run0 := by decide +kernel

private theorem box19941_8_gram57_run : box19941_8_gram51_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_8_gram57_run0 :=
  box19941_8_gram57_run0_eq

private def box19941_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram57_run0 0 0 1 11 (53069703326372) false).map Grid.toRows)
private def box19941_8_gram57_left : Option (Grid 12) := box19941_8_gram57_leftRows.map Grid.ofRows
private theorem box19941_8_gram57_left_eq : splitChild? row19941Orientation.signs box19941_8_gram57_run0 0 0 1 11 (53069703326372) false = box19941_8_gram57_left := by decide +kernel

private def box19941_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram57_run0 0 0 1 11 (53069703326372) true).map Grid.toRows)
private def box19941_8_gram57_right : Option (Grid 12) := box19941_8_gram57_rightRows.map Grid.ofRows
private theorem box19941_8_gram57_right_eq : splitChild? row19941Orientation.signs box19941_8_gram57_run0 0 0 1 11 (53069703326372) true = box19941_8_gram57_right := by decide +kernel

private def box19941_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram57_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506520b31050b140b1b031b073705175bab652a5b1b671b251b051b731))).map Grid.toRows)
private def box19941_8_gram58_run0 : Option (Grid 12) := box19941_8_gram58_run0Rows.map Grid.ofRows
private theorem box19941_8_gram58_run0_eq : (box19941_8_gram57_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506520b31050b140b1b031b073705175bab652a5b1b671b251b051b731)) = box19941_8_gram58_run0 := by decide +kernel

private theorem box19941_8_gram58_run : box19941_8_gram57_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506520b31050b140b1b031b073705175bab652a5b1b671b251b051b731) = box19941_8_gram58_run0 :=
  box19941_8_gram58_run0_eq

def box19941_8_gram58 : Tree 12 := .close 26 0x86b0b680b640869480b3b65260526532b25184b064b021506520b31050b140b1b031b073705175bab652a5b1b671b251b051b731
private theorem box19941_8_gram58_checked : box19941_8_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram58_run (by decide +kernel)

private def box19941_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram57_right.bind (run row19941Orientation.signs 32 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052653250b140b1b671b0316320612074ba71bab754b073605270b150b174bab754b073653265714351a051705175ba74ba71bab652a5b174b154b1b251b051b731))).map Grid.toRows)
private def box19941_8_gram59_run0 : Option (Grid 12) := box19941_8_gram59_run0Rows.map Grid.ofRows
private theorem box19941_8_gram59_run0_eq : (box19941_8_gram57_right.bind (run row19941Orientation.signs 32 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052653250b140b1b671b0316320612074ba71bab754b073605270b150b174bab754b073653265714351a051705175ba74ba71bab652a5b174b154b1b251b051b731)) = box19941_8_gram59_run0 := by decide +kernel

private def box19941_8_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram59_run0.bind (run row19941Orientation.signs 30 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052))).map Grid.toRows)
private def box19941_8_gram59_run32 : Option (Grid 12) := box19941_8_gram59_run32Rows.map Grid.ofRows
private theorem box19941_8_gram59_run32_eq : (box19941_8_gram59_run0.bind (run row19941Orientation.signs 30 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052)) = box19941_8_gram59_run32 := by decide +kernel

private theorem box19941_8_gram59_run : box19941_8_gram57_right.bind (run row19941Orientation.signs 62 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052653250b140b1b671b0316320612074ba71bab754b073605270b150b174bab754b073653265714351a051705175ba74ba71bab652a5b174b154b1b251b051b731) = box19941_8_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052653250b140b1b671b0316320612074ba71bab754b073605270b150b174bab754b073653265714351a051705175ba74ba71bab652a5b174b154b1b251b051b731 box19941_8_gram59_run0_eq (box19941_8_gram59_run32_eq)

def box19941_8_gram59 : Tree 12 := .close 62 0x653161b0b6a0b680a68053608640654063406320321060b4869421536052653243b1b671a8b084b064b061b0b73063205310431071baa0b4b7546052653250b140b1b671b0316320612074ba71bab754b073605270b150b174bab754b073653265714351a051705175ba74ba71bab652a5b174b154b1b251b051b731
private theorem box19941_8_gram59_checked : box19941_8_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram59_run (by decide +kernel)

def box19941_8_gram57 : Tree 12 := .split 1 0xa1b4 1 11 (53069703326372) box19941_8_gram58 box19941_8_gram59
private theorem box19941_8_gram57_checked : box19941_8_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram57_run box19941_8_gram57_left_eq box19941_8_gram57_right_eq box19941_8_gram58_checked box19941_8_gram59_checked

def box19941_8_gram51 : Tree 12 := .split 0 0x0 4 11 (41348115526885) box19941_8_gram52 box19941_8_gram57
private theorem box19941_8_gram51_checked : box19941_8_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram51_run box19941_8_gram51_left_eq box19941_8_gram51_right_eq box19941_8_gram52_checked box19941_8_gram57_checked

def box19941_8_gram39 : Tree 12 := .split 0 0x0 3 11 (-135120817922786) box19941_8_gram40 box19941_8_gram51
private theorem box19941_8_gram39_checked : box19941_8_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram39_run box19941_8_gram39_left_eq box19941_8_gram39_right_eq box19941_8_gram40_checked box19941_8_gram51_checked

def box19941_8_gram17 : Tree 12 := .split 0 0x0 1 11 (41348115526885) box19941_8_gram18 box19941_8_gram39
theorem box19941_8_gram17_checked : box19941_8_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram17_run box19941_8_gram17_left_eq box19941_8_gram17_right_eq box19941_8_gram18_checked box19941_8_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
