module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box12.Bounds

/-! # Gram checks for row 19941 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731))).map Grid.toRows)
private def box19941_12_gram20_run0 : Option (Grid 12) := box19941_12_gram20_run0Rows.map Grid.ofRows
private theorem box19941_12_gram20_run0_eq : (box19941_12_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731)) = box19941_12_gram20_run0 := by decide +kernel

private theorem box19941_12_gram20_run : box19941_12_gram19_left.bind (run row19941Orientation.signs 6 0xb0737083817393b887b3b731) = box19941_12_gram20_run0 :=
  box19941_12_gram20_run0_eq

private def box19941_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram20_run0 0 0 1 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram20_left : Option (Grid 12) := box19941_12_gram20_leftRows.map Grid.ofRows
private theorem box19941_12_gram20_left_eq : splitChild? row19941Orientation.signs box19941_12_gram20_run0 0 0 1 11 (43329746641927) false = box19941_12_gram20_left := by decide +kernel

private def box19941_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram20_run0 0 0 1 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram20_right : Option (Grid 12) := box19941_12_gram20_rightRows.map Grid.ofRows
private theorem box19941_12_gram20_right_eq : splitChild? row19941Orientation.signs box19941_12_gram20_run0 0 0 1 11 (43329746641927) true = box19941_12_gram20_right := by decide +kernel

private def box19941_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram20_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram21_run0 : Option (Grid 12) := box19941_12_gram21_run0Rows.map Grid.ofRows
private theorem box19941_12_gram21_run0_eq : (box19941_12_gram20_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031)) = box19941_12_gram21_run0 := by decide +kernel

private theorem box19941_12_gram21_run : box19941_12_gram20_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031) = box19941_12_gram21_run0 :=
  box19941_12_gram21_run0_eq

private def box19941_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram21_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram21_left : Option (Grid 12) := box19941_12_gram21_leftRows.map Grid.ofRows
private theorem box19941_12_gram21_left_eq : splitChild? row19941Orientation.signs box19941_12_gram21_run0 0 0 4 11 (43329746641927) false = box19941_12_gram21_left := by decide +kernel

private def box19941_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram21_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram21_right : Option (Grid 12) := box19941_12_gram21_rightRows.map Grid.ofRows
private theorem box19941_12_gram21_right_eq : splitChild? row19941Orientation.signs box19941_12_gram21_run0 0 0 4 11 (43329746641927) true = box19941_12_gram21_right := by decide +kernel

private theorem box19941_12_gram22_run : box19941_12_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram21_left

private def box19941_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram21_left 0 0 3 11 (-148025120143702) false).map Grid.toRows)
private def box19941_12_gram22_left : Option (Grid 12) := box19941_12_gram22_leftRows.map Grid.ofRows
private theorem box19941_12_gram22_left_eq : splitChild? row19941Orientation.signs box19941_12_gram21_left 0 0 3 11 (-148025120143702) false = box19941_12_gram22_left := by decide +kernel

private def box19941_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram21_left 0 0 3 11 (-148025120143702) true).map Grid.toRows)
private def box19941_12_gram22_right : Option (Grid 12) := box19941_12_gram22_rightRows.map Grid.ofRows
private theorem box19941_12_gram22_right_eq : splitChild? row19941Orientation.signs box19941_12_gram21_left 0 0 3 11 (-148025120143702) true = box19941_12_gram22_right := by decide +kernel

private def box19941_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram22_left.bind (run row19941Orientation.signs 3 0x8173b07387b3))).map Grid.toRows)
private def box19941_12_gram23_run0 : Option (Grid 12) := box19941_12_gram23_run0Rows.map Grid.ofRows
private theorem box19941_12_gram23_run0_eq : (box19941_12_gram22_left.bind (run row19941Orientation.signs 3 0x8173b07387b3)) = box19941_12_gram23_run0 := by decide +kernel

private theorem box19941_12_gram23_run : box19941_12_gram22_left.bind (run row19941Orientation.signs 3 0x8173b07387b3) = box19941_12_gram23_run0 :=
  box19941_12_gram23_run0_eq

private def box19941_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram23_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram23_left : Option (Grid 12) := box19941_12_gram23_leftRows.map Grid.ofRows
private theorem box19941_12_gram23_left_eq : splitChild? row19941Orientation.signs box19941_12_gram23_run0 0 0 1 11 (31696927363952) false = box19941_12_gram23_left := by decide +kernel

private def box19941_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram23_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram23_right : Option (Grid 12) := box19941_12_gram23_rightRows.map Grid.ofRows
private theorem box19941_12_gram23_right_eq : splitChild? row19941Orientation.signs box19941_12_gram23_run0 0 0 1 11 (31696927363952) true = box19941_12_gram23_right := by decide +kernel

private def box19941_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram23_left.bind (run row19941Orientation.signs 30 0x80949062923193b8918460b1b961904184b061b061b49184b6526052b671b2518031502184b064b061b02130321081b3215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram24_run0 : Option (Grid 12) := box19941_12_gram24_run0Rows.map Grid.ofRows
private theorem box19941_12_gram24_run0_eq : (box19941_12_gram23_left.bind (run row19941Orientation.signs 30 0x80949062923193b8918460b1b961904184b061b061b49184b6526052b671b2518031502184b064b061b02130321081b3215353b140b1b671b731b031)) = box19941_12_gram24_run0 := by decide +kernel

private theorem box19941_12_gram24_run : box19941_12_gram23_left.bind (run row19941Orientation.signs 30 0x80949062923193b8918460b1b961904184b061b061b49184b6526052b671b2518031502184b064b061b02130321081b3215353b140b1b671b731b031) = box19941_12_gram24_run0 :=
  box19941_12_gram24_run0_eq

def box19941_12_gram24 : Tree 12 := .close 30 0x80949062923193b8918460b1b961904184b061b061b49184b6526052b671b2518031502184b064b061b02130321081b3215353b140b1b671b731b031
private theorem box19941_12_gram24_checked : box19941_12_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram24_run (by decide +kernel)

private def box19941_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram23_right.bind (run row19941Orientation.signs 22 0x60b46052903150212130321093b89184215384b0213032107183215340b181b3b07353b170b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram25_run0 : Option (Grid 12) := box19941_12_gram25_run0Rows.map Grid.ofRows
private theorem box19941_12_gram25_run0_eq : (box19941_12_gram23_right.bind (run row19941Orientation.signs 22 0x60b46052903150212130321093b89184215384b0213032107183215340b181b3b07353b170b1b671b731b031)) = box19941_12_gram25_run0 := by decide +kernel

private theorem box19941_12_gram25_run : box19941_12_gram23_right.bind (run row19941Orientation.signs 22 0x60b46052903150212130321093b89184215384b0213032107183215340b181b3b07353b170b1b671b731b031) = box19941_12_gram25_run0 :=
  box19941_12_gram25_run0_eq

private def box19941_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram25_run0 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram25_left : Option (Grid 12) := box19941_12_gram25_leftRows.map Grid.ofRows
private theorem box19941_12_gram25_left_eq : splitChild? row19941Orientation.signs box19941_12_gram25_run0 0 0 4 11 (31696927363952) false = box19941_12_gram25_left := by decide +kernel

private def box19941_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram25_run0 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram25_right : Option (Grid 12) := box19941_12_gram25_rightRows.map Grid.ofRows
private theorem box19941_12_gram25_right_eq : splitChild? row19941Orientation.signs box19941_12_gram25_run0 0 0 4 11 (31696927363952) true = box19941_12_gram25_right := by decide +kernel

private def box19941_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram25_left.bind (run row19941Orientation.signs 28 0x93414390913093b89084906292318490b94093b860b491849062b671923184b0b94061204310907660b49184908443b140b1b67184b06120))).map Grid.toRows)
private def box19941_12_gram26_run0 : Option (Grid 12) := box19941_12_gram26_run0Rows.map Grid.ofRows
private theorem box19941_12_gram26_run0_eq : (box19941_12_gram25_left.bind (run row19941Orientation.signs 28 0x93414390913093b89084906292318490b94093b860b491849062b671923184b0b94061204310907660b49184908443b140b1b67184b06120)) = box19941_12_gram26_run0 := by decide +kernel

private theorem box19941_12_gram26_run : box19941_12_gram25_left.bind (run row19941Orientation.signs 28 0x93414390913093b89084906292318490b94093b860b491849062b671923184b0b94061204310907660b49184908443b140b1b67184b06120) = box19941_12_gram26_run0 :=
  box19941_12_gram26_run0_eq

def box19941_12_gram26 : Tree 12 := .close 28 0x93414390913093b89084906292318490b94093b860b491849062b671923184b0b94061204310907660b49184908443b140b1b67184b06120
private theorem box19941_12_gram26_checked : box19941_12_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram26_run (by decide +kernel)

private def box19941_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram25_right.bind (run row19941Orientation.signs 9 0x80949062923193b8b94090629231918484b0))).map Grid.toRows)
private def box19941_12_gram27_run0 : Option (Grid 12) := box19941_12_gram27_run0Rows.map Grid.ofRows
private theorem box19941_12_gram27_run0_eq : (box19941_12_gram25_right.bind (run row19941Orientation.signs 9 0x80949062923193b8b94090629231918484b0)) = box19941_12_gram27_run0 := by decide +kernel

private theorem box19941_12_gram27_run : box19941_12_gram25_right.bind (run row19941Orientation.signs 9 0x80949062923193b8b94090629231918484b0) = box19941_12_gram27_run0 :=
  box19941_12_gram27_run0_eq

def box19941_12_gram27 : Tree 12 := .close 9 0x80949062923193b8b94090629231918484b0
private theorem box19941_12_gram27_checked : box19941_12_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram27_run (by decide +kernel)

def box19941_12_gram25 : Tree 12 := .split 22 0x60b46052903150212130321093b89184215384b0213032107183215340b181b3b07353b170b1b671b731b031 4 11 (31696927363952) box19941_12_gram26 box19941_12_gram27
private theorem box19941_12_gram25_checked : box19941_12_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram25_run box19941_12_gram25_left_eq box19941_12_gram25_right_eq box19941_12_gram26_checked box19941_12_gram27_checked

def box19941_12_gram23 : Tree 12 := .split 3 0x8173b07387b3 1 11 (31696927363952) box19941_12_gram24 box19941_12_gram25
private theorem box19941_12_gram23_checked : box19941_12_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram23_run box19941_12_gram23_left_eq box19941_12_gram23_right_eq box19941_12_gram24_checked box19941_12_gram25_checked

private def box19941_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram22_right.bind (run row19941Orientation.signs 3 0x431040b1b031))).map Grid.toRows)
private def box19941_12_gram28_run0 : Option (Grid 12) := box19941_12_gram28_run0Rows.map Grid.ofRows
private theorem box19941_12_gram28_run0_eq : (box19941_12_gram22_right.bind (run row19941Orientation.signs 3 0x431040b1b031)) = box19941_12_gram28_run0 := by decide +kernel

private theorem box19941_12_gram28_run : box19941_12_gram22_right.bind (run row19941Orientation.signs 3 0x431040b1b031) = box19941_12_gram28_run0 :=
  box19941_12_gram28_run0_eq

private def box19941_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram28_run0 0 0 1 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram28_left : Option (Grid 12) := box19941_12_gram28_leftRows.map Grid.ofRows
private theorem box19941_12_gram28_left_eq : splitChild? row19941Orientation.signs box19941_12_gram28_run0 0 0 1 11 (31696927363952) false = box19941_12_gram28_left := by decide +kernel

private def box19941_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram28_run0 0 0 1 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram28_right : Option (Grid 12) := box19941_12_gram28_rightRows.map Grid.ofRows
private theorem box19941_12_gram28_right_eq : splitChild? row19941Orientation.signs box19941_12_gram28_run0 0 0 1 11 (31696927363952) true = box19941_12_gram28_right := by decide +kernel

private def box19941_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram28_left.bind (run row19941Orientation.signs 25 0x81308094906260b184b061b061b49243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram29_run0 : Option (Grid 12) := box19941_12_gram29_run0Rows.map Grid.ofRows
private theorem box19941_12_gram29_run0_eq : (box19941_12_gram28_left.bind (run row19941Orientation.signs 25 0x81308094906260b184b061b061b49243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031)) = box19941_12_gram29_run0 := by decide +kernel

private theorem box19941_12_gram29_run : box19941_12_gram28_left.bind (run row19941Orientation.signs 25 0x81308094906260b184b061b061b49243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031) = box19941_12_gram29_run0 :=
  box19941_12_gram29_run0_eq

def box19941_12_gram29 : Tree 12 := .close 25 0x81308094906260b184b061b061b49243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031
private theorem box19941_12_gram29_checked : box19941_12_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram29_run (by decide +kernel)

private def box19941_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram28_right.bind (run row19941Orientation.signs 21 0xb680b640869460526532b671635184b064b061b06052653250b1b671534150b454b143b140b1b731b031))).map Grid.toRows)
private def box19941_12_gram30_run0 : Option (Grid 12) := box19941_12_gram30_run0Rows.map Grid.ofRows
private theorem box19941_12_gram30_run0_eq : (box19941_12_gram28_right.bind (run row19941Orientation.signs 21 0xb680b640869460526532b671635184b064b061b06052653250b1b671534150b454b143b140b1b731b031)) = box19941_12_gram30_run0 := by decide +kernel

private theorem box19941_12_gram30_run : box19941_12_gram28_right.bind (run row19941Orientation.signs 21 0xb680b640869460526532b671635184b064b061b06052653250b1b671534150b454b143b140b1b731b031) = box19941_12_gram30_run0 :=
  box19941_12_gram30_run0_eq

def box19941_12_gram30 : Tree 12 := .close 21 0xb680b640869460526532b671635184b064b061b06052653250b1b671534150b454b143b140b1b731b031
private theorem box19941_12_gram30_checked : box19941_12_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram30_run (by decide +kernel)

def box19941_12_gram28 : Tree 12 := .split 3 0x431040b1b031 1 11 (31696927363952) box19941_12_gram29 box19941_12_gram30
private theorem box19941_12_gram28_checked : box19941_12_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram28_run box19941_12_gram28_left_eq box19941_12_gram28_right_eq box19941_12_gram29_checked box19941_12_gram30_checked

def box19941_12_gram22 : Tree 12 := .split 0 0x0 3 11 (-148025120143702) box19941_12_gram23 box19941_12_gram28
private theorem box19941_12_gram22_checked : box19941_12_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram22_run box19941_12_gram22_left_eq box19941_12_gram22_right_eq box19941_12_gram23_checked box19941_12_gram28_checked

private def box19941_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram21_right.bind (run row19941Orientation.signs 32 0x6375615361526532637565326375653263756532637565326375653285b184b063758173653240b16571437161b075ba87b3b07374b170b1b7a1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_12_gram31_run0 : Option (Grid 12) := box19941_12_gram31_run0Rows.map Grid.ofRows
private theorem box19941_12_gram31_run0_eq : (box19941_12_gram21_right.bind (run row19941Orientation.signs 32 0x6375615361526532637565326375653263756532637565326375653285b184b063758173653240b16571437161b075ba87b3b07374b170b1b7a1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1)) = box19941_12_gram31_run0 := by decide +kernel

private def box19941_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram31_run0.bind (run row19941Orientation.signs 7 0x6375615361526532637565326375))).map Grid.toRows)
private def box19941_12_gram31_run32 : Option (Grid 12) := box19941_12_gram31_run32Rows.map Grid.ofRows
private theorem box19941_12_gram31_run32_eq : (box19941_12_gram31_run0.bind (run row19941Orientation.signs 7 0x6375615361526532637565326375)) = box19941_12_gram31_run32 := by decide +kernel

private theorem box19941_12_gram31_run : box19941_12_gram21_right.bind (run row19941Orientation.signs 39 0x6375615361526532637565326375653263756532637565326375653285b184b063758173653240b16571437161b075ba87b3b07374b170b1b7a1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1) = box19941_12_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x6375615361526532637565326375653263756532637565326375653285b184b063758173653240b16571437161b075ba87b3b07374b170b1b7a1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1 box19941_12_gram31_run0_eq (box19941_12_gram31_run32_eq)

private def box19941_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram31_run32 0 0 3 11 (-148025120143702) false).map Grid.toRows)
private def box19941_12_gram31_left : Option (Grid 12) := box19941_12_gram31_leftRows.map Grid.ofRows
private theorem box19941_12_gram31_left_eq : splitChild? row19941Orientation.signs box19941_12_gram31_run32 0 0 3 11 (-148025120143702) false = box19941_12_gram31_left := by decide +kernel

private def box19941_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram31_run32 0 0 3 11 (-148025120143702) true).map Grid.toRows)
private def box19941_12_gram31_right : Option (Grid 12) := box19941_12_gram31_rightRows.map Grid.ofRows
private theorem box19941_12_gram31_right_eq : splitChild? row19941Orientation.signs box19941_12_gram31_run32 0 0 3 11 (-148025120143702) true = box19941_12_gram31_right := by decide +kernel

private def box19941_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram31_left.bind (run row19941Orientation.signs 24 0x76949784976487b374b164b1b7a1b671b4718471b74174ba71ba6498a1b78496867561b4869487b381b364b1b671b731))).map Grid.toRows)
private def box19941_12_gram32_run0 : Option (Grid 12) := box19941_12_gram32_run0Rows.map Grid.ofRows
private theorem box19941_12_gram32_run0_eq : (box19941_12_gram31_left.bind (run row19941Orientation.signs 24 0x76949784976487b374b164b1b7a1b671b4718471b74174ba71ba6498a1b78496867561b4869487b381b364b1b671b731)) = box19941_12_gram32_run0 := by decide +kernel

private theorem box19941_12_gram32_run : box19941_12_gram31_left.bind (run row19941Orientation.signs 24 0x76949784976487b374b164b1b7a1b671b4718471b74174ba71ba6498a1b78496867561b4869487b381b364b1b671b731) = box19941_12_gram32_run0 :=
  box19941_12_gram32_run0_eq

def box19941_12_gram32 : Tree 12 := .close 24 0x76949784976487b374b164b1b7a1b671b4718471b74174ba71ba6498a1b78496867561b4869487b381b364b1b671b731
private theorem box19941_12_gram32_checked : box19941_12_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram32_run (by decide +kernel)

private def box19941_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram31_right.bind (run row19941Orientation.signs 32 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b38173653285b164b1b7a1b671803184b075ba849686756375869487b371b38173b07361536152653285b164b1b7a1b67184b0637587b381b371b3b07361536152653243b1))).map Grid.toRows)
private def box19941_12_gram33_run0 : Option (Grid 12) := box19941_12_gram33_run0Rows.map Grid.ofRows
private theorem box19941_12_gram33_run0_eq : (box19941_12_gram31_right.bind (run row19941Orientation.signs 32 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b38173653285b164b1b7a1b671803184b075ba849686756375869487b371b38173b07361536152653285b164b1b7a1b67184b0637587b381b371b3b07361536152653243b1)) = box19941_12_gram33_run0 := by decide +kernel

private def box19941_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram33_run0.bind (run row19941Orientation.signs 32 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b381736532))).map Grid.toRows)
private def box19941_12_gram33_run32 : Option (Grid 12) := box19941_12_gram33_run32Rows.map Grid.ofRows
private theorem box19941_12_gram33_run32_eq : (box19941_12_gram33_run0.bind (run row19941Orientation.signs 32 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b381736532)) = box19941_12_gram33_run32 := by decide +kernel

private def box19941_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram33_run32.bind (run row19941Orientation.signs 20 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba6498849686756375))).map Grid.toRows)
private def box19941_12_gram33_run64 : Option (Grid 12) := box19941_12_gram33_run64Rows.map Grid.ofRows
private theorem box19941_12_gram33_run64_eq : (box19941_12_gram33_run32.bind (run row19941Orientation.signs 20 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba6498849686756375)) = box19941_12_gram33_run64 := by decide +kernel

private theorem box19941_12_gram33_run : box19941_12_gram31_right.bind (run row19941Orientation.signs 84 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b38173653285b164b1b7a1b671803184b075ba849686756375869487b371b38173b07361536152653285b164b1b7a1b67184b0637587b381b371b3b07361536152653243b1) = box19941_12_gram33_run64 :=
  run_from_eq row19941Orientation.signs 32 52 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b38173653285b164b1b7a1b671803184b075ba849686756375869487b371b38173b07361536152653285b164b1b7a1b67184b0637587b381b371b3b07361536152653243b1 box19941_12_gram33_run0_eq (run_from_eq row19941Orientation.signs 32 20 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b381736532 box19941_12_gram33_run32_eq (box19941_12_gram33_run64_eq))

def box19941_12_gram33 : Tree 12 := .close 84 0x643063b843b8649884968675637560b48694653264b1b671b641854184b075ba649884968675637561b48694653285b164b1803184b06498849686756375869487b38173b07361536152653285b1b7a1803184b075ba6498849686756375869487b371b38173653285b164b1b7a1b671803184b075ba849686756375869487b371b38173b07361536152653285b164b1b7a1b67184b0637587b381b371b3b07361536152653243b1
private theorem box19941_12_gram33_checked : box19941_12_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram33_run (by decide +kernel)

def box19941_12_gram31 : Tree 12 := .split 39 0x6375615361526532637565326375653263756532637565326375653285b184b063758173653240b16571437161b075ba87b3b07374b170b1b7a1b7a474b1b7a474b1b7a474baa5b4a1b474b154b1 3 11 (-148025120143702) box19941_12_gram32 box19941_12_gram33
private theorem box19941_12_gram31_checked : box19941_12_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram31_run box19941_12_gram31_left_eq box19941_12_gram31_right_eq box19941_12_gram32_checked box19941_12_gram33_checked

def box19941_12_gram21 : Tree 12 := .split 5 0xb652b671b251b731b031 4 11 (43329746641927) box19941_12_gram22 box19941_12_gram31
private theorem box19941_12_gram21_checked : box19941_12_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram21_run box19941_12_gram21_left_eq box19941_12_gram21_right_eq box19941_12_gram22_checked box19941_12_gram31_checked

private def box19941_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram20_right.bind (run row19941Orientation.signs 3 0x708181b3b731))).map Grid.toRows)
private def box19941_12_gram34_run0 : Option (Grid 12) := box19941_12_gram34_run0Rows.map Grid.ofRows
private theorem box19941_12_gram34_run0_eq : (box19941_12_gram20_right.bind (run row19941Orientation.signs 3 0x708181b3b731)) = box19941_12_gram34_run0 := by decide +kernel

private theorem box19941_12_gram34_run : box19941_12_gram20_right.bind (run row19941Orientation.signs 3 0x708181b3b731) = box19941_12_gram34_run0 :=
  box19941_12_gram34_run0_eq

private def box19941_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram34_run0 0 0 4 11 (43329746641927) false).map Grid.toRows)
private def box19941_12_gram34_left : Option (Grid 12) := box19941_12_gram34_leftRows.map Grid.ofRows
private theorem box19941_12_gram34_left_eq : splitChild? row19941Orientation.signs box19941_12_gram34_run0 0 0 4 11 (43329746641927) false = box19941_12_gram34_left := by decide +kernel

private def box19941_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram34_run0 0 0 4 11 (43329746641927) true).map Grid.toRows)
private def box19941_12_gram34_right : Option (Grid 12) := box19941_12_gram34_rightRows.map Grid.ofRows
private theorem box19941_12_gram34_right_eq : splitChild? row19941Orientation.signs box19941_12_gram34_run0 0 0 4 11 (43329746641927) true = box19941_12_gram34_right := by decide +kernel

private theorem box19941_12_gram35_run : box19941_12_gram34_left.bind (run row19941Orientation.signs 0 0x0) = box19941_12_gram34_left :=
  run_from_zero row19941Orientation.signs 0 box19941_12_gram34_left

private def box19941_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram34_left 0 0 1 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram35_left : Option (Grid 12) := box19941_12_gram35_leftRows.map Grid.ofRows
private theorem box19941_12_gram35_left_eq : splitChild? row19941Orientation.signs box19941_12_gram34_left 0 0 1 11 (54962565919902) false = box19941_12_gram35_left := by decide +kernel

private def box19941_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram34_left 0 0 1 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram35_right : Option (Grid 12) := box19941_12_gram35_rightRows.map Grid.ofRows
private theorem box19941_12_gram35_right_eq : splitChild? row19941Orientation.signs box19941_12_gram34_left 0 0 1 11 (54962565919902) true = box19941_12_gram35_right := by decide +kernel

private def box19941_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram35_left.bind (run row19941Orientation.signs 8 0x70b140b1b073b65270b1b251b051b731))).map Grid.toRows)
private def box19941_12_gram36_run0 : Option (Grid 12) := box19941_12_gram36_run0Rows.map Grid.ofRows
private theorem box19941_12_gram36_run0_eq : (box19941_12_gram35_left.bind (run row19941Orientation.signs 8 0x70b140b1b073b65270b1b251b051b731)) = box19941_12_gram36_run0 := by decide +kernel

private theorem box19941_12_gram36_run : box19941_12_gram35_left.bind (run row19941Orientation.signs 8 0x70b140b1b073b65270b1b251b051b731) = box19941_12_gram36_run0 :=
  box19941_12_gram36_run0_eq

private def box19941_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram36_run0 0 0 3 11 (-148025120143702) false).map Grid.toRows)
private def box19941_12_gram36_left : Option (Grid 12) := box19941_12_gram36_leftRows.map Grid.ofRows
private theorem box19941_12_gram36_left_eq : splitChild? row19941Orientation.signs box19941_12_gram36_run0 0 0 3 11 (-148025120143702) false = box19941_12_gram36_left := by decide +kernel

private def box19941_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram36_run0 0 0 3 11 (-148025120143702) true).map Grid.toRows)
private def box19941_12_gram36_right : Option (Grid 12) := box19941_12_gram36_rightRows.map Grid.ofRows
private theorem box19941_12_gram36_right_eq : splitChild? row19941Orientation.signs box19941_12_gram36_run0 0 0 3 11 (-148025120143702) true = box19941_12_gram36_right := by decide +kernel

private def box19941_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram36_left.bind (run row19941Orientation.signs 25 0x81308094906292319031213060b4918481736052653250b140b1b67184b0321093b887b381b3b073215353b170b1b731b031))).map Grid.toRows)
private def box19941_12_gram37_run0 : Option (Grid 12) := box19941_12_gram37_run0Rows.map Grid.ofRows
private theorem box19941_12_gram37_run0_eq : (box19941_12_gram36_left.bind (run row19941Orientation.signs 25 0x81308094906292319031213060b4918481736052653250b140b1b67184b0321093b887b381b3b073215353b170b1b731b031)) = box19941_12_gram37_run0 := by decide +kernel

private theorem box19941_12_gram37_run : box19941_12_gram36_left.bind (run row19941Orientation.signs 25 0x81308094906292319031213060b4918481736052653250b140b1b67184b0321093b887b381b3b073215353b170b1b731b031) = box19941_12_gram37_run0 :=
  box19941_12_gram37_run0_eq

def box19941_12_gram37 : Tree 12 := .close 25 0x81308094906292319031213060b4918481736052653250b140b1b67184b0321093b887b381b3b073215353b170b1b731b031
private theorem box19941_12_gram37_checked : box19941_12_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram37_run (by decide +kernel)

private def box19941_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram36_right.bind (run row19941Orientation.signs 21 0xb671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073))).map Grid.toRows)
private def box19941_12_gram38_run0 : Option (Grid 12) := box19941_12_gram38_run0Rows.map Grid.ofRows
private theorem box19941_12_gram38_run0_eq : (box19941_12_gram36_right.bind (run row19941Orientation.signs 21 0xb671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073)) = box19941_12_gram38_run0 := by decide +kernel

private theorem box19941_12_gram38_run : box19941_12_gram36_right.bind (run row19941Orientation.signs 21 0xb671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073) = box19941_12_gram38_run0 :=
  box19941_12_gram38_run0_eq

private def box19941_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram38_run0 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram38_left : Option (Grid 12) := box19941_12_gram38_leftRows.map Grid.ofRows
private theorem box19941_12_gram38_left_eq : splitChild? row19941Orientation.signs box19941_12_gram38_run0 0 0 4 11 (31696927363952) false = box19941_12_gram38_left := by decide +kernel

private def box19941_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram38_run0 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram38_right : Option (Grid 12) := box19941_12_gram38_rightRows.map Grid.ofRows
private theorem box19941_12_gram38_right_eq : splitChild? row19941Orientation.signs box19941_12_gram38_run0 0 0 4 11 (31696927363952) true = box19941_12_gram38_right := by decide +kernel

private def box19941_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram38_left.bind (run row19941Orientation.signs 32 0x90b3b093b98393629062b05192316350b940652093b89062506263519231b940612060b49184908490629231903184b064b0b68086949184b05184b064b05062b05160b45062b671612060b4))).map Grid.toRows)
private def box19941_12_gram39_run0 : Option (Grid 12) := box19941_12_gram39_run0Rows.map Grid.ofRows
private theorem box19941_12_gram39_run0_eq : (box19941_12_gram38_left.bind (run row19941Orientation.signs 32 0x90b3b093b98393629062b05192316350b940652093b89062506263519231b940612060b49184908490629231903184b064b0b68086949184b05184b064b05062b05160b45062b671612060b4)) = box19941_12_gram39_run0 := by decide +kernel

private def box19941_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram39_run0.bind (run row19941Orientation.signs 6 0x90b3b093b98393629062b051))).map Grid.toRows)
private def box19941_12_gram39_run32 : Option (Grid 12) := box19941_12_gram39_run32Rows.map Grid.ofRows
private theorem box19941_12_gram39_run32_eq : (box19941_12_gram39_run0.bind (run row19941Orientation.signs 6 0x90b3b093b98393629062b051)) = box19941_12_gram39_run32 := by decide +kernel

private theorem box19941_12_gram39_run : box19941_12_gram38_left.bind (run row19941Orientation.signs 38 0x90b3b093b98393629062b05192316350b940652093b89062506263519231b940612060b49184908490629231903184b064b0b68086949184b05184b064b05062b05160b45062b671612060b4) = box19941_12_gram39_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x90b3b093b98393629062b05192316350b940652093b89062506263519231b940612060b49184908490629231903184b064b0b68086949184b05184b064b05062b05160b45062b671612060b4 box19941_12_gram39_run0_eq (box19941_12_gram39_run32_eq)

def box19941_12_gram39 : Tree 12 := .close 38 0x90b3b093b98393629062b05192316350b940652093b89062506263519231b940612060b49184908490629231903184b064b0b68086949184b05184b064b05062b05160b45062b671612060b4
private theorem box19941_12_gram39_checked : box19941_12_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram39_run (by decide +kernel)

private def box19941_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram38_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b67184b0612074ba71baa1b461b460b464b140b1))).map Grid.toRows)
private def box19941_12_gram40_run0 : Option (Grid 12) := box19941_12_gram40_run0Rows.map Grid.ofRows
private theorem box19941_12_gram40_run0_eq : (box19941_12_gram38_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b67184b0612074ba71baa1b461b460b464b140b1)) = box19941_12_gram40_run0 := by decide +kernel

private theorem box19941_12_gram40_run : box19941_12_gram38_right.bind (run row19941Orientation.signs 14 0x612061b460b464b1b67184b0612074ba71baa1b461b460b464b140b1) = box19941_12_gram40_run0 :=
  box19941_12_gram40_run0_eq

private def box19941_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram40_run0 0 0 1 11 (49146156280914) false).map Grid.toRows)
private def box19941_12_gram40_left : Option (Grid 12) := box19941_12_gram40_leftRows.map Grid.ofRows
private theorem box19941_12_gram40_left_eq : splitChild? row19941Orientation.signs box19941_12_gram40_run0 0 0 1 11 (49146156280914) false = box19941_12_gram40_left := by decide +kernel

private def box19941_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram40_run0 0 0 1 11 (49146156280914) true).map Grid.toRows)
private def box19941_12_gram40_right : Option (Grid 12) := box19941_12_gram40_rightRows.map Grid.ofRows
private theorem box19941_12_gram40_right_eq : splitChild? row19941Orientation.signs box19941_12_gram40_run0 0 0 1 11 (49146156280914) true = box19941_12_gram40_right := by decide +kernel

private def box19941_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram40_left.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062b652605254b160b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram41_run0 : Option (Grid 12) := box19941_12_gram41_run0Rows.map Grid.ofRows
private theorem box19941_12_gram41_run0_eq : (box19941_12_gram40_left.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062b652605254b160b150b140b1b671b251b731b031)) = box19941_12_gram41_run0 := by decide +kernel

private theorem box19941_12_gram41_run : box19941_12_gram40_left.bind (run row19941Orientation.signs 15 0x6540652060b4b0545062b652605254b160b150b140b1b671b251b731b031) = box19941_12_gram41_run0 :=
  box19941_12_gram41_run0_eq

def box19941_12_gram41 : Tree 12 := .close 15 0x6540652060b4b0545062b652605254b160b150b140b1b671b251b731b031
private theorem box19941_12_gram41_checked : box19941_12_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram41_run (by decide +kernel)

private def box19941_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram40_right.bind (run row19941Orientation.signs 26 0xb981b94081308094906292717261903184b061b0b68071ba61b460b486949184976481b3605274b164b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_12_gram42_run0 : Option (Grid 12) := box19941_12_gram42_run0Rows.map Grid.ofRows
private theorem box19941_12_gram42_run0_eq : (box19941_12_gram40_right.bind (run row19941Orientation.signs 26 0xb981b94081308094906292717261903184b061b0b68071ba61b460b486949184976481b3605274b164b150b140b1b671b731b031)) = box19941_12_gram42_run0 := by decide +kernel

private theorem box19941_12_gram42_run : box19941_12_gram40_right.bind (run row19941Orientation.signs 26 0xb981b94081308094906292717261903184b061b0b68071ba61b460b486949184976481b3605274b164b150b140b1b671b731b031) = box19941_12_gram42_run0 :=
  box19941_12_gram42_run0_eq

def box19941_12_gram42 : Tree 12 := .close 26 0xb981b94081308094906292717261903184b061b0b68071ba61b460b486949184976481b3605274b164b150b140b1b671b731b031
private theorem box19941_12_gram42_checked : box19941_12_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram42_run (by decide +kernel)

def box19941_12_gram40 : Tree 12 := .split 14 0x612061b460b464b1b67184b0612074ba71baa1b461b460b464b140b1 1 11 (49146156280914) box19941_12_gram41 box19941_12_gram42
private theorem box19941_12_gram40_checked : box19941_12_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram40_run box19941_12_gram40_left_eq box19941_12_gram40_right_eq box19941_12_gram41_checked box19941_12_gram42_checked

def box19941_12_gram38 : Tree 12 := .split 21 0xb671612060b46052653250b140b1b6716320612060b471838173b073605270b150b1b67187b381b3b073 4 11 (31696927363952) box19941_12_gram39 box19941_12_gram40
private theorem box19941_12_gram38_checked : box19941_12_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram38_run box19941_12_gram38_left_eq box19941_12_gram38_right_eq box19941_12_gram39_checked box19941_12_gram40_checked

def box19941_12_gram36 : Tree 12 := .split 8 0x70b140b1b073b65270b1b251b051b731 3 11 (-148025120143702) box19941_12_gram37 box19941_12_gram38
private theorem box19941_12_gram36_checked : box19941_12_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram36_run box19941_12_gram36_left_eq box19941_12_gram36_right_eq box19941_12_gram37_checked box19941_12_gram38_checked

private def box19941_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram35_right.bind (run row19941Orientation.signs 11 0xb07370b1708181b3b07365b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram43_run0 : Option (Grid 12) := box19941_12_gram43_run0Rows.map Grid.ofRows
private theorem box19941_12_gram43_run0_eq : (box19941_12_gram35_right.bind (run row19941Orientation.signs 11 0xb07370b1708181b3b07365b2b652b671b251b731b031)) = box19941_12_gram43_run0 := by decide +kernel

private theorem box19941_12_gram43_run : box19941_12_gram35_right.bind (run row19941Orientation.signs 11 0xb07370b1708181b3b07365b2b652b671b251b731b031) = box19941_12_gram43_run0 :=
  box19941_12_gram43_run0_eq

private def box19941_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram43_run0 0 0 4 11 (31696927363952) false).map Grid.toRows)
private def box19941_12_gram43_left : Option (Grid 12) := box19941_12_gram43_leftRows.map Grid.ofRows
private theorem box19941_12_gram43_left_eq : splitChild? row19941Orientation.signs box19941_12_gram43_run0 0 0 4 11 (31696927363952) false = box19941_12_gram43_left := by decide +kernel

private def box19941_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram43_run0 0 0 4 11 (31696927363952) true).map Grid.toRows)
private def box19941_12_gram43_right : Option (Grid 12) := box19941_12_gram43_rightRows.map Grid.ofRows
private theorem box19941_12_gram43_right_eq : splitChild? row19941Orientation.signs box19941_12_gram43_run0 0 0 4 11 (31696927363952) true = box19941_12_gram43_right := by decide +kernel

private def box19941_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram43_left.bind (run row19941Orientation.signs 4 0xb07340b1b34143ba))).map Grid.toRows)
private def box19941_12_gram44_run0 : Option (Grid 12) := box19941_12_gram44_run0Rows.map Grid.ofRows
private theorem box19941_12_gram44_run0_eq : (box19941_12_gram43_left.bind (run row19941Orientation.signs 4 0xb07340b1b34143ba)) = box19941_12_gram44_run0 := by decide +kernel

private theorem box19941_12_gram44_run : box19941_12_gram43_left.bind (run row19941Orientation.signs 4 0xb07340b1b34143ba) = box19941_12_gram44_run0 :=
  box19941_12_gram44_run0_eq

private def box19941_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram44_run0 0 0 3 11 (-146669943091252) false).map Grid.toRows)
private def box19941_12_gram44_left : Option (Grid 12) := box19941_12_gram44_leftRows.map Grid.ofRows
private theorem box19941_12_gram44_left_eq : splitChild? row19941Orientation.signs box19941_12_gram44_run0 0 0 3 11 (-146669943091252) false = box19941_12_gram44_left := by decide +kernel

private def box19941_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram44_run0 0 0 3 11 (-146669943091252) true).map Grid.toRows)
private def box19941_12_gram44_right : Option (Grid 12) := box19941_12_gram44_rightRows.map Grid.ofRows
private theorem box19941_12_gram44_right_eq : splitChild? row19941Orientation.signs box19941_12_gram44_run0 0 0 3 11 (-146669943091252) true = box19941_12_gram44_right := by decide +kernel

private def box19941_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram44_left.bind (run row19941Orientation.signs 26 0x9084807390626052653292b150b140b1b981b97184b0b26560b4918487b381b371b380b370b3b07370b140b1b671b731b03184b0))).map Grid.toRows)
private def box19941_12_gram45_run0 : Option (Grid 12) := box19941_12_gram45_run0Rows.map Grid.ofRows
private theorem box19941_12_gram45_run0_eq : (box19941_12_gram44_left.bind (run row19941Orientation.signs 26 0x9084807390626052653292b150b140b1b981b97184b0b26560b4918487b381b371b380b370b3b07370b140b1b671b731b03184b0)) = box19941_12_gram45_run0 := by decide +kernel

private theorem box19941_12_gram45_run : box19941_12_gram44_left.bind (run row19941Orientation.signs 26 0x9084807390626052653292b150b140b1b981b97184b0b26560b4918487b381b371b380b370b3b07370b140b1b671b731b03184b0) = box19941_12_gram45_run0 :=
  box19941_12_gram45_run0_eq

def box19941_12_gram45 : Tree 12 := .close 26 0x9084807390626052653292b150b140b1b981b97184b0b26560b4918487b381b371b380b370b3b07370b140b1b671b731b03184b0
private theorem box19941_12_gram45_checked : box19941_12_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram45_run (by decide +kernel)

private def box19941_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram44_right.bind (run row19941Orientation.signs 26 0x813080949062923184b060b4918481736052653250b140b1b671903184b064b0612060b4918487b381b3b073605250b140b184b0))).map Grid.toRows)
private def box19941_12_gram46_run0 : Option (Grid 12) := box19941_12_gram46_run0Rows.map Grid.ofRows
private theorem box19941_12_gram46_run0_eq : (box19941_12_gram44_right.bind (run row19941Orientation.signs 26 0x813080949062923184b060b4918481736052653250b140b1b671903184b064b0612060b4918487b381b3b073605250b140b184b0)) = box19941_12_gram46_run0 := by decide +kernel

private theorem box19941_12_gram46_run : box19941_12_gram44_right.bind (run row19941Orientation.signs 26 0x813080949062923184b060b4918481736052653250b140b1b671903184b064b0612060b4918487b381b3b073605250b140b184b0) = box19941_12_gram46_run0 :=
  box19941_12_gram46_run0_eq

def box19941_12_gram46 : Tree 12 := .close 26 0x813080949062923184b060b4918481736052653250b140b1b671903184b064b0612060b4918487b381b3b073605250b140b184b0
private theorem box19941_12_gram46_checked : box19941_12_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram46_run (by decide +kernel)

def box19941_12_gram44 : Tree 12 := .split 4 0xb07340b1b34143ba 3 11 (-146669943091252) box19941_12_gram45 box19941_12_gram46
private theorem box19941_12_gram44_checked : box19941_12_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram44_run box19941_12_gram44_left_eq box19941_12_gram44_right_eq box19941_12_gram45_checked box19941_12_gram46_checked

private def box19941_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram43_right.bind (run row19941Orientation.signs 32 0x80949062605250b1923184b093b860b4918464b0b940b6a7b073906260526532a6b150b140b1b3419231903184b060b4918481b38173b073b6714371b34184b06120431071baa1b461b460b487b3b07374b164b140b1b341))).map Grid.toRows)
private def box19941_12_gram47_run0 : Option (Grid 12) := box19941_12_gram47_run0Rows.map Grid.ofRows
private theorem box19941_12_gram47_run0_eq : (box19941_12_gram43_right.bind (run row19941Orientation.signs 32 0x80949062605250b1923184b093b860b4918464b0b940b6a7b073906260526532a6b150b140b1b3419231903184b060b4918481b38173b073b6714371b34184b06120431071baa1b461b460b487b3b07374b164b140b1b341)) = box19941_12_gram47_run0 := by decide +kernel

private def box19941_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram47_run0.bind (run row19941Orientation.signs 12 0x80949062605250b1923184b093b860b4918464b0b940b6a7))).map Grid.toRows)
private def box19941_12_gram47_run32 : Option (Grid 12) := box19941_12_gram47_run32Rows.map Grid.ofRows
private theorem box19941_12_gram47_run32_eq : (box19941_12_gram47_run0.bind (run row19941Orientation.signs 12 0x80949062605250b1923184b093b860b4918464b0b940b6a7)) = box19941_12_gram47_run32 := by decide +kernel

private theorem box19941_12_gram47_run : box19941_12_gram43_right.bind (run row19941Orientation.signs 44 0x80949062605250b1923184b093b860b4918464b0b940b6a7b073906260526532a6b150b140b1b3419231903184b060b4918481b38173b073b6714371b34184b06120431071baa1b461b460b487b3b07374b164b140b1b341) = box19941_12_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x80949062605250b1923184b093b860b4918464b0b940b6a7b073906260526532a6b150b140b1b3419231903184b060b4918481b38173b073b6714371b34184b06120431071baa1b461b460b487b3b07374b164b140b1b341 box19941_12_gram47_run0_eq (box19941_12_gram47_run32_eq)

def box19941_12_gram47 : Tree 12 := .close 44 0x80949062605250b1923184b093b860b4918464b0b940b6a7b073906260526532a6b150b140b1b3419231903184b060b4918481b38173b073b6714371b34184b06120431071baa1b461b460b487b3b07374b164b140b1b341
private theorem box19941_12_gram47_checked : box19941_12_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram47_run (by decide +kernel)

def box19941_12_gram43 : Tree 12 := .split 11 0xb07370b1708181b3b07365b2b652b671b251b731b031 4 11 (31696927363952) box19941_12_gram44 box19941_12_gram47
private theorem box19941_12_gram43_checked : box19941_12_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram43_run box19941_12_gram43_left_eq box19941_12_gram43_right_eq box19941_12_gram44_checked box19941_12_gram47_checked

def box19941_12_gram35 : Tree 12 := .split 0 0x0 1 11 (54962565919902) box19941_12_gram36 box19941_12_gram43
private theorem box19941_12_gram35_checked : box19941_12_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram35_run box19941_12_gram35_left_eq box19941_12_gram35_right_eq box19941_12_gram36_checked box19941_12_gram43_checked

private def box19941_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram34_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4))).map Grid.toRows)
private def box19941_12_gram48_run0 : Option (Grid 12) := box19941_12_gram48_run0Rows.map Grid.ofRows
private theorem box19941_12_gram48_run0_eq : (box19941_12_gram34_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4)) = box19941_12_gram48_run0 := by decide +kernel

private theorem box19941_12_gram48_run : box19941_12_gram34_right.bind (run row19941Orientation.signs 5 0xb073703174ba71baa1b4) = box19941_12_gram48_run0 :=
  box19941_12_gram48_run0_eq

private def box19941_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram48_run0 0 0 1 11 (54962565919902) false).map Grid.toRows)
private def box19941_12_gram48_left : Option (Grid 12) := box19941_12_gram48_leftRows.map Grid.ofRows
private theorem box19941_12_gram48_left_eq : splitChild? row19941Orientation.signs box19941_12_gram48_run0 0 0 1 11 (54962565919902) false = box19941_12_gram48_left := by decide +kernel

private def box19941_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_12_gram48_run0 0 0 1 11 (54962565919902) true).map Grid.toRows)
private def box19941_12_gram48_right : Option (Grid 12) := box19941_12_gram48_rightRows.map Grid.ofRows
private theorem box19941_12_gram48_right_eq : splitChild? row19941Orientation.signs box19941_12_gram48_run0 0 0 1 11 (54962565919902) true = box19941_12_gram48_right := by decide +kernel

private def box19941_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram48_left.bind (run row19941Orientation.signs 11 0xb7a1b74174ba71bab7a474b1b74174baa1b4b7a474b1))).map Grid.toRows)
private def box19941_12_gram49_run0 : Option (Grid 12) := box19941_12_gram49_run0Rows.map Grid.ofRows
private theorem box19941_12_gram49_run0_eq : (box19941_12_gram48_left.bind (run row19941Orientation.signs 11 0xb7a1b74174ba71bab7a474b1b74174baa1b4b7a474b1)) = box19941_12_gram49_run0 := by decide +kernel

private theorem box19941_12_gram49_run : box19941_12_gram48_left.bind (run row19941Orientation.signs 11 0xb7a1b74174ba71bab7a474b1b74174baa1b4b7a474b1) = box19941_12_gram49_run0 :=
  box19941_12_gram49_run0_eq

def box19941_12_gram49 : Tree 12 := .close 11 0xb7a1b74174ba71bab7a474b1b74174baa1b4b7a474b1
private theorem box19941_12_gram49_checked : box19941_12_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_12_gram49_run (by decide +kernel)

private def box19941_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b192719761726184b061b460b49174976464b140b1612074bab6a761b460b49184b07360526532a6b164b150b140b1b671b74184b06370612074ba71ba61b460b481b3b073b652605274b164b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_12_gram50_run0 : Option (Grid 12) := box19941_12_gram50_run0Rows.map Grid.ofRows
private theorem box19941_12_gram50_run0_eq : (box19941_12_gram48_right.bind (run row19941Orientation.signs 32 0x80949062605250b192719761726184b061b460b49174976464b140b1612074bab6a761b460b49184b07360526532a6b164b150b140b1b671b74184b06370612074ba71ba61b460b481b3b073b652605274b164b150b140b1b671b251b731b031)) = box19941_12_gram50_run0 := by decide +kernel

private def box19941_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_12_gram50_run0.bind (run row19941Orientation.signs 16 0x80949062605250b192719761726184b061b460b49174976464b140b1612074ba))).map Grid.toRows)
private def box19941_12_gram50_run32 : Option (Grid 12) := box19941_12_gram50_run32Rows.map Grid.ofRows
private theorem box19941_12_gram50_run32_eq : (box19941_12_gram50_run0.bind (run row19941Orientation.signs 16 0x80949062605250b192719761726184b061b460b49174976464b140b1612074ba)) = box19941_12_gram50_run32 := by decide +kernel

private theorem box19941_12_gram50_run : box19941_12_gram48_right.bind (run row19941Orientation.signs 48 0x80949062605250b192719761726184b061b460b49174976464b140b1612074bab6a761b460b49184b07360526532a6b164b150b140b1b671b74184b06370612074ba71ba61b460b481b3b073b652605274b164b150b140b1b671b251b731b031) = box19941_12_gram50_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x80949062605250b192719761726184b061b460b49174976464b140b1612074bab6a761b460b49184b07360526532a6b164b150b140b1b671b74184b06370612074ba71ba61b460b481b3b073b652605274b164b150b140b1b671b251b731b031 box19941_12_gram50_run0_eq (box19941_12_gram50_run32_eq)

def box19941_12_gram50 : Tree 12 := .close 48 0x80949062605250b192719761726184b061b460b49174976464b140b1612074bab6a761b460b49184b07360526532a6b164b150b140b1b671b74184b06370612074ba71ba61b460b481b3b073b652605274b164b150b140b1b671b251b731b031
private theorem box19941_12_gram50_checked : box19941_12_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_12_gram50_run (by decide +kernel)

def box19941_12_gram48 : Tree 12 := .split 5 0xb073703174ba71baa1b4 1 11 (54962565919902) box19941_12_gram49 box19941_12_gram50
private theorem box19941_12_gram48_checked : box19941_12_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram48_run box19941_12_gram48_left_eq box19941_12_gram48_right_eq box19941_12_gram49_checked box19941_12_gram50_checked

def box19941_12_gram34 : Tree 12 := .split 3 0x708181b3b731 4 11 (43329746641927) box19941_12_gram35 box19941_12_gram48
private theorem box19941_12_gram34_checked : box19941_12_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_12_gram34_run box19941_12_gram34_left_eq box19941_12_gram34_right_eq box19941_12_gram35_checked box19941_12_gram48_checked

def box19941_12_gram20 : Tree 12 := .split 6 0xb0737083817393b887b3b731 1 11 (43329746641927) box19941_12_gram21 box19941_12_gram34
theorem box19941_12_gram20_checked : box19941_12_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_12_gram20_run box19941_12_gram20_left_eq box19941_12_gram20_right_eq box19941_12_gram21_checked box19941_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
