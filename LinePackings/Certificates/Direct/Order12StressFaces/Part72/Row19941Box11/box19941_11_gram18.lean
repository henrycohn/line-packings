module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box11.Bounds

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram17_left.bind (run row19941Orientation.signs 7 0xb0737083817393b887b381b3b731))).map Grid.toRows)
private def box19941_11_gram18_run0 : Option (Grid 12) := box19941_11_gram18_run0Rows.map Grid.ofRows
private theorem box19941_11_gram18_run0_eq : (box19941_11_gram17_left.bind (run row19941Orientation.signs 7 0xb0737083817393b887b381b3b731)) = box19941_11_gram18_run0 := by decide +kernel

private theorem box19941_11_gram18_run : box19941_11_gram17_left.bind (run row19941Orientation.signs 7 0xb0737083817393b887b381b3b731) = box19941_11_gram18_run0 :=
  box19941_11_gram18_run0_eq

private def box19941_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram18_run0 0 0 1 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram18_left : Option (Grid 12) := box19941_11_gram18_leftRows.map Grid.ofRows
private theorem box19941_11_gram18_left_eq : splitChild? row19941Orientation.signs box19941_11_gram18_run0 0 0 1 11 (42833702452090) false = box19941_11_gram18_left := by decide +kernel

private def box19941_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram18_run0 0 0 1 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram18_right : Option (Grid 12) := box19941_11_gram18_rightRows.map Grid.ofRows
private theorem box19941_11_gram18_right_eq : splitChild? row19941Orientation.signs box19941_11_gram18_run0 0 0 1 11 (42833702452090) true = box19941_11_gram18_right := by decide +kernel

private def box19941_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram18_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031))).map Grid.toRows)
private def box19941_11_gram19_run0 : Option (Grid 12) := box19941_11_gram19_run0Rows.map Grid.ofRows
private theorem box19941_11_gram19_run0_eq : (box19941_11_gram18_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031)) = box19941_11_gram19_run0 := by decide +kernel

private theorem box19941_11_gram19_run : box19941_11_gram18_left.bind (run row19941Orientation.signs 5 0xb652b671b251b731b031) = box19941_11_gram19_run0 :=
  box19941_11_gram19_run0_eq

private def box19941_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram19_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram19_left : Option (Grid 12) := box19941_11_gram19_leftRows.map Grid.ofRows
private theorem box19941_11_gram19_left_eq : splitChild? row19941Orientation.signs box19941_11_gram19_run0 0 0 4 11 (42833702452090) false = box19941_11_gram19_left := by decide +kernel

private def box19941_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram19_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram19_right : Option (Grid 12) := box19941_11_gram19_rightRows.map Grid.ofRows
private theorem box19941_11_gram19_right_eq : splitChild? row19941Orientation.signs box19941_11_gram19_run0 0 0 4 11 (42833702452090) true = box19941_11_gram19_right := by decide +kernel

private theorem box19941_11_gram20_run : box19941_11_gram19_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram19_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram19_left

private def box19941_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram19_left 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram20_left : Option (Grid 12) := box19941_11_gram20_leftRows.map Grid.ofRows
private theorem box19941_11_gram20_left_eq : splitChild? row19941Orientation.signs box19941_11_gram19_left 0 0 1 11 (31178645585803) false = box19941_11_gram20_left := by decide +kernel

private def box19941_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram19_left 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram20_right : Option (Grid 12) := box19941_11_gram20_rightRows.map Grid.ofRows
private theorem box19941_11_gram20_right_eq : splitChild? row19941Orientation.signs box19941_11_gram19_left 0 0 1 11 (31178645585803) true = box19941_11_gram20_right := by decide +kernel

private def box19941_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram20_left.bind (run row19941Orientation.signs 8 0x81b04310b65254b140b1b251b731b031))).map Grid.toRows)
private def box19941_11_gram21_run0 : Option (Grid 12) := box19941_11_gram21_run0Rows.map Grid.ofRows
private theorem box19941_11_gram21_run0_eq : (box19941_11_gram20_left.bind (run row19941Orientation.signs 8 0x81b04310b65254b140b1b251b731b031)) = box19941_11_gram21_run0 := by decide +kernel

private theorem box19941_11_gram21_run : box19941_11_gram20_left.bind (run row19941Orientation.signs 8 0x81b04310b65254b140b1b251b731b031) = box19941_11_gram21_run0 :=
  box19941_11_gram21_run0_eq

private def box19941_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram21_run0 0 0 3 11 (-147729214248675) false).map Grid.toRows)
private def box19941_11_gram21_left : Option (Grid 12) := box19941_11_gram21_leftRows.map Grid.ofRows
private theorem box19941_11_gram21_left_eq : splitChild? row19941Orientation.signs box19941_11_gram21_run0 0 0 3 11 (-147729214248675) false = box19941_11_gram21_left := by decide +kernel

private def box19941_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram21_run0 0 0 3 11 (-147729214248675) true).map Grid.toRows)
private def box19941_11_gram21_right : Option (Grid 12) := box19941_11_gram21_rightRows.map Grid.ofRows
private theorem box19941_11_gram21_right_eq : splitChild? row19941Orientation.signs box19941_11_gram21_run0 0 0 3 11 (-147729214248675) true = box19941_11_gram21_right := by decide +kernel

private def box19941_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram21_left.bind (run row19941Orientation.signs 25 0x8094906260529031502160b49184924342b1b671803184b061b02130321093b881b34253215353b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram22_run0 : Option (Grid 12) := box19941_11_gram22_run0Rows.map Grid.ofRows
private theorem box19941_11_gram22_run0_eq : (box19941_11_gram21_left.bind (run row19941Orientation.signs 25 0x8094906260529031502160b49184924342b1b671803184b061b02130321093b881b34253215353b143b140b1b671b731b031)) = box19941_11_gram22_run0 := by decide +kernel

private theorem box19941_11_gram22_run : box19941_11_gram21_left.bind (run row19941Orientation.signs 25 0x8094906260529031502160b49184924342b1b671803184b061b02130321093b881b34253215353b143b140b1b671b731b031) = box19941_11_gram22_run0 :=
  box19941_11_gram22_run0_eq

def box19941_11_gram22 : Tree 12 := .close 25 0x8094906260529031502160b49184924342b1b671803184b061b02130321093b881b34253215353b143b140b1b671b731b031
private theorem box19941_11_gram22_checked : box19941_11_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram22_run (by decide +kernel)

private def box19941_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram21_right.bind (run row19941Orientation.signs 20 0x209660949043906260b1b67161b093b861b49083b9439243b67164b061b093b84253b94343b1b031))).map Grid.toRows)
private def box19941_11_gram23_run0 : Option (Grid 12) := box19941_11_gram23_run0Rows.map Grid.ofRows
private theorem box19941_11_gram23_run0_eq : (box19941_11_gram21_right.bind (run row19941Orientation.signs 20 0x209660949043906260b1b67161b093b861b49083b9439243b67164b061b093b84253b94343b1b031)) = box19941_11_gram23_run0 := by decide +kernel

private theorem box19941_11_gram23_run : box19941_11_gram21_right.bind (run row19941Orientation.signs 20 0x209660949043906260b1b67161b093b861b49083b9439243b67164b061b093b84253b94343b1b031) = box19941_11_gram23_run0 :=
  box19941_11_gram23_run0_eq

def box19941_11_gram23 : Tree 12 := .close 20 0x209660949043906260b1b67161b093b861b49083b9439243b67164b061b093b84253b94343b1b031
private theorem box19941_11_gram23_checked : box19941_11_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram23_run (by decide +kernel)

def box19941_11_gram21 : Tree 12 := .split 8 0x81b04310b65254b140b1b251b731b031 3 11 (-147729214248675) box19941_11_gram22 box19941_11_gram23
private theorem box19941_11_gram21_checked : box19941_11_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram21_run box19941_11_gram21_left_eq box19941_11_gram21_right_eq box19941_11_gram22_checked box19941_11_gram23_checked

private def box19941_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram20_right.bind (run row19941Orientation.signs 5 0xb07354b170b1b731b031))).map Grid.toRows)
private def box19941_11_gram24_run0 : Option (Grid 12) := box19941_11_gram24_run0Rows.map Grid.ofRows
private theorem box19941_11_gram24_run0_eq : (box19941_11_gram20_right.bind (run row19941Orientation.signs 5 0xb07354b170b1b731b031)) = box19941_11_gram24_run0 := by decide +kernel

private theorem box19941_11_gram24_run : box19941_11_gram20_right.bind (run row19941Orientation.signs 5 0xb07354b170b1b731b031) = box19941_11_gram24_run0 :=
  box19941_11_gram24_run0_eq

private def box19941_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram24_run0 0 0 3 11 (-147729214248675) false).map Grid.toRows)
private def box19941_11_gram24_left : Option (Grid 12) := box19941_11_gram24_leftRows.map Grid.ofRows
private theorem box19941_11_gram24_left_eq : splitChild? row19941Orientation.signs box19941_11_gram24_run0 0 0 3 11 (-147729214248675) false = box19941_11_gram24_left := by decide +kernel

private def box19941_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram24_run0 0 0 3 11 (-147729214248675) true).map Grid.toRows)
private def box19941_11_gram24_right : Option (Grid 12) := box19941_11_gram24_rightRows.map Grid.ofRows
private theorem box19941_11_gram24_right_eq : splitChild? row19941Orientation.signs box19941_11_gram24_run0 0 0 3 11 (-147729214248675) true = box19941_11_gram24_right := by decide +kernel

private def box19941_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram24_left.bind (run row19941Orientation.signs 14 0x90319184b67184b07183817340b193b887b381b3b07370b1b731b031))).map Grid.toRows)
private def box19941_11_gram25_run0 : Option (Grid 12) := box19941_11_gram25_run0Rows.map Grid.ofRows
private theorem box19941_11_gram25_run0_eq : (box19941_11_gram24_left.bind (run row19941Orientation.signs 14 0x90319184b67184b07183817340b193b887b381b3b07370b1b731b031)) = box19941_11_gram25_run0 := by decide +kernel

private theorem box19941_11_gram25_run : box19941_11_gram24_left.bind (run row19941Orientation.signs 14 0x90319184b67184b07183817340b193b887b381b3b07370b1b731b031) = box19941_11_gram25_run0 :=
  box19941_11_gram25_run0_eq

private def box19941_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram25_run0 0 0 4 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram25_left : Option (Grid 12) := box19941_11_gram25_leftRows.map Grid.ofRows
private theorem box19941_11_gram25_left_eq : splitChild? row19941Orientation.signs box19941_11_gram25_run0 0 0 4 11 (31178645585803) false = box19941_11_gram25_left := by decide +kernel

private def box19941_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram25_run0 0 0 4 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram25_right : Option (Grid 12) := box19941_11_gram25_rightRows.map Grid.ofRows
private theorem box19941_11_gram25_right_eq : splitChild? row19941Orientation.signs box19941_11_gram25_run0 0 0 4 11 (31178645585803) true = box19941_11_gram25_right := by decide +kernel

private def box19941_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram25_left.bind (run row19941Orientation.signs 23 0x93414390913093b89084906292318490b94060b4918490849062b671923184b06120431060b4918443b140b184b0))).map Grid.toRows)
private def box19941_11_gram26_run0 : Option (Grid 12) := box19941_11_gram26_run0Rows.map Grid.ofRows
private theorem box19941_11_gram26_run0_eq : (box19941_11_gram25_left.bind (run row19941Orientation.signs 23 0x93414390913093b89084906292318490b94060b4918490849062b671923184b06120431060b4918443b140b184b0)) = box19941_11_gram26_run0 := by decide +kernel

private theorem box19941_11_gram26_run : box19941_11_gram25_left.bind (run row19941Orientation.signs 23 0x93414390913093b89084906292318490b94060b4918490849062b671923184b06120431060b4918443b140b184b0) = box19941_11_gram26_run0 :=
  box19941_11_gram26_run0_eq

def box19941_11_gram26 : Tree 12 := .close 23 0x93414390913093b89084906292318490b94060b4918490849062b671923184b06120431060b4918443b140b184b0
private theorem box19941_11_gram26_checked : box19941_11_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram26_run (by decide +kernel)

private def box19941_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram25_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0))).map Grid.toRows)
private def box19941_11_gram27_run0 : Option (Grid 12) := box19941_11_gram27_run0Rows.map Grid.ofRows
private theorem box19941_11_gram27_run0_eq : (box19941_11_gram25_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0)) = box19941_11_gram27_run0 := by decide +kernel

private theorem box19941_11_gram27_run : box19941_11_gram25_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0) = box19941_11_gram27_run0 :=
  box19941_11_gram27_run0_eq

def box19941_11_gram27 : Tree 12 := .close 10 0x80949062923193b8b9409062923160b4918484b0
private theorem box19941_11_gram27_checked : box19941_11_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram27_run (by decide +kernel)

def box19941_11_gram25 : Tree 12 := .split 14 0x90319184b67184b07183817340b193b887b381b3b07370b1b731b031 4 11 (31178645585803) box19941_11_gram26 box19941_11_gram27
private theorem box19941_11_gram25_checked : box19941_11_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram25_run box19941_11_gram25_left_eq box19941_11_gram25_right_eq box19941_11_gram26_checked box19941_11_gram27_checked

private def box19941_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram24_right.bind (run row19941Orientation.signs 18 0xb680b640869460526532b671635184b064b061b06052653250b1b671652050b440b1b031))).map Grid.toRows)
private def box19941_11_gram28_run0 : Option (Grid 12) := box19941_11_gram28_run0Rows.map Grid.ofRows
private theorem box19941_11_gram28_run0_eq : (box19941_11_gram24_right.bind (run row19941Orientation.signs 18 0xb680b640869460526532b671635184b064b061b06052653250b1b671652050b440b1b031)) = box19941_11_gram28_run0 := by decide +kernel

private theorem box19941_11_gram28_run : box19941_11_gram24_right.bind (run row19941Orientation.signs 18 0xb680b640869460526532b671635184b064b061b06052653250b1b671652050b440b1b031) = box19941_11_gram28_run0 :=
  box19941_11_gram28_run0_eq

def box19941_11_gram28 : Tree 12 := .close 18 0xb680b640869460526532b671635184b064b061b06052653250b1b671652050b440b1b031
private theorem box19941_11_gram28_checked : box19941_11_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram28_run (by decide +kernel)

def box19941_11_gram24 : Tree 12 := .split 5 0xb07354b170b1b731b031 3 11 (-147729214248675) box19941_11_gram25 box19941_11_gram28
private theorem box19941_11_gram24_checked : box19941_11_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram24_run box19941_11_gram24_left_eq box19941_11_gram24_right_eq box19941_11_gram25_checked box19941_11_gram28_checked

def box19941_11_gram20 : Tree 12 := .split 0 0x0 1 11 (31178645585803) box19941_11_gram21 box19941_11_gram24
private theorem box19941_11_gram20_checked : box19941_11_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram20_run box19941_11_gram20_left_eq box19941_11_gram20_right_eq box19941_11_gram21_checked box19941_11_gram24_checked

private def box19941_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram19_right.bind (run row19941Orientation.signs 32 0x615361526532637565326375653263756532637565326375653284b063758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a4a5b174baa1b474b1))).map Grid.toRows)
private def box19941_11_gram29_run0 : Option (Grid 12) := box19941_11_gram29_run0Rows.map Grid.ofRows
private theorem box19941_11_gram29_run0_eq : (box19941_11_gram19_right.bind (run row19941Orientation.signs 32 0x615361526532637565326375653263756532637565326375653284b063758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a4a5b174baa1b474b1)) = box19941_11_gram29_run0 := by decide +kernel

private theorem box19941_11_gram29_run : box19941_11_gram19_right.bind (run row19941Orientation.signs 32 0x615361526532637565326375653263756532637565326375653284b063758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a4a5b174baa1b474b1) = box19941_11_gram29_run0 :=
  box19941_11_gram29_run0_eq

private def box19941_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram29_run0 0 0 1 11 (31178645585803) false).map Grid.toRows)
private def box19941_11_gram29_left : Option (Grid 12) := box19941_11_gram29_leftRows.map Grid.ofRows
private theorem box19941_11_gram29_left_eq : splitChild? row19941Orientation.signs box19941_11_gram29_run0 0 0 1 11 (31178645585803) false = box19941_11_gram29_left := by decide +kernel

private def box19941_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram29_run0 0 0 1 11 (31178645585803) true).map Grid.toRows)
private def box19941_11_gram29_right : Option (Grid 12) := box19941_11_gram29_rightRows.map Grid.ofRows
private theorem box19941_11_gram29_right_eq : splitChild? row19941Orientation.signs box19941_11_gram29_run0 0 0 1 11 (31178645585803) true = box19941_11_gram29_right := by decide +kernel

private def box19941_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram29_left.bind (run row19941Orientation.signs 29 0xb641649884968675869487b36152653264b1b7a1b67184b075ba71ba6498849686756375a1b4b7a4869487b385b174b164b140b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram30_run0 : Option (Grid 12) := box19941_11_gram30_run0Rows.map Grid.ofRows
private theorem box19941_11_gram30_run0_eq : (box19941_11_gram29_left.bind (run row19941Orientation.signs 29 0xb641649884968675869487b36152653264b1b7a1b67184b075ba71ba6498849686756375a1b4b7a4869487b385b174b164b140b1b671b731b031)) = box19941_11_gram30_run0 := by decide +kernel

private theorem box19941_11_gram30_run : box19941_11_gram29_left.bind (run row19941Orientation.signs 29 0xb641649884968675869487b36152653264b1b7a1b67184b075ba71ba6498849686756375a1b4b7a4869487b385b174b164b140b1b671b731b031) = box19941_11_gram30_run0 :=
  box19941_11_gram30_run0_eq

def box19941_11_gram30 : Tree 12 := .close 29 0xb641649884968675869487b36152653264b1b7a1b67184b075ba71ba6498849686756375a1b4b7a4869487b385b174b164b140b1b671b731b031
private theorem box19941_11_gram30_checked : box19941_11_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram30_run (by decide +kernel)

private def box19941_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram29_right.bind (run row19941Orientation.signs 20 0xb064605250b1b67171ba64988496867550b4869487b385b175b164b154b140b1b7a1b671b731b031))).map Grid.toRows)
private def box19941_11_gram31_run0 : Option (Grid 12) := box19941_11_gram31_run0Rows.map Grid.ofRows
private theorem box19941_11_gram31_run0_eq : (box19941_11_gram29_right.bind (run row19941Orientation.signs 20 0xb064605250b1b67171ba64988496867550b4869487b385b175b164b154b140b1b7a1b671b731b031)) = box19941_11_gram31_run0 := by decide +kernel

private theorem box19941_11_gram31_run : box19941_11_gram29_right.bind (run row19941Orientation.signs 20 0xb064605250b1b67171ba64988496867550b4869487b385b175b164b154b140b1b7a1b671b731b031) = box19941_11_gram31_run0 :=
  box19941_11_gram31_run0_eq

def box19941_11_gram31 : Tree 12 := .close 20 0xb064605250b1b67171ba64988496867550b4869487b385b175b164b154b140b1b7a1b671b731b031
private theorem box19941_11_gram31_checked : box19941_11_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram31_run (by decide +kernel)

def box19941_11_gram29 : Tree 12 := .split 32 0x615361526532637565326375653263756532637565326375653284b063758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a4a5b174baa1b474b1 1 11 (31178645585803) box19941_11_gram30 box19941_11_gram31
private theorem box19941_11_gram29_checked : box19941_11_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram29_run box19941_11_gram29_left_eq box19941_11_gram29_right_eq box19941_11_gram30_checked box19941_11_gram31_checked

def box19941_11_gram19 : Tree 12 := .split 5 0xb652b671b251b731b031 4 11 (42833702452090) box19941_11_gram20 box19941_11_gram29
private theorem box19941_11_gram19_checked : box19941_11_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram19_run box19941_11_gram19_left_eq box19941_11_gram19_right_eq box19941_11_gram20_checked box19941_11_gram29_checked

private def box19941_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram18_right.bind (run row19941Orientation.signs 3 0x708181b3b731))).map Grid.toRows)
private def box19941_11_gram32_run0 : Option (Grid 12) := box19941_11_gram32_run0Rows.map Grid.ofRows
private theorem box19941_11_gram32_run0_eq : (box19941_11_gram18_right.bind (run row19941Orientation.signs 3 0x708181b3b731)) = box19941_11_gram32_run0 := by decide +kernel

private theorem box19941_11_gram32_run : box19941_11_gram18_right.bind (run row19941Orientation.signs 3 0x708181b3b731) = box19941_11_gram32_run0 :=
  box19941_11_gram32_run0_eq

private def box19941_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram32_run0 0 0 4 11 (42833702452090) false).map Grid.toRows)
private def box19941_11_gram32_left : Option (Grid 12) := box19941_11_gram32_leftRows.map Grid.ofRows
private theorem box19941_11_gram32_left_eq : splitChild? row19941Orientation.signs box19941_11_gram32_run0 0 0 4 11 (42833702452090) false = box19941_11_gram32_left := by decide +kernel

private def box19941_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram32_run0 0 0 4 11 (42833702452090) true).map Grid.toRows)
private def box19941_11_gram32_right : Option (Grid 12) := box19941_11_gram32_rightRows.map Grid.ofRows
private theorem box19941_11_gram32_right_eq : splitChild? row19941Orientation.signs box19941_11_gram32_run0 0 0 4 11 (42833702452090) true = box19941_11_gram32_right := by decide +kernel

private theorem box19941_11_gram33_run : box19941_11_gram32_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram32_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram32_left

private def box19941_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram32_left 0 0 1 11 (54488759318377) false).map Grid.toRows)
private def box19941_11_gram33_left : Option (Grid 12) := box19941_11_gram33_leftRows.map Grid.ofRows
private theorem box19941_11_gram33_left_eq : splitChild? row19941Orientation.signs box19941_11_gram32_left 0 0 1 11 (54488759318377) false = box19941_11_gram33_left := by decide +kernel

private def box19941_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram32_left 0 0 1 11 (54488759318377) true).map Grid.toRows)
private def box19941_11_gram33_right : Option (Grid 12) := box19941_11_gram33_rightRows.map Grid.ofRows
private theorem box19941_11_gram33_right_eq : splitChild? row19941Orientation.signs box19941_11_gram32_left 0 0 1 11 (54488759318377) true = box19941_11_gram33_right := by decide +kernel

private def box19941_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram33_left.bind (run row19941Orientation.signs 18 0x65326520632060b4b073605270b150b140b1b073b65274b154b170b1b671b251b051b731))).map Grid.toRows)
private def box19941_11_gram34_run0 : Option (Grid 12) := box19941_11_gram34_run0Rows.map Grid.ofRows
private theorem box19941_11_gram34_run0_eq : (box19941_11_gram33_left.bind (run row19941Orientation.signs 18 0x65326520632060b4b073605270b150b140b1b073b65274b154b170b1b671b251b051b731)) = box19941_11_gram34_run0 := by decide +kernel

private theorem box19941_11_gram34_run : box19941_11_gram33_left.bind (run row19941Orientation.signs 18 0x65326520632060b4b073605270b150b140b1b073b65274b154b170b1b671b251b051b731) = box19941_11_gram34_run0 :=
  box19941_11_gram34_run0_eq

private def box19941_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram34_run0 0 0 3 11 (-147729214248675) false).map Grid.toRows)
private def box19941_11_gram34_left : Option (Grid 12) := box19941_11_gram34_leftRows.map Grid.ofRows
private theorem box19941_11_gram34_left_eq : splitChild? row19941Orientation.signs box19941_11_gram34_run0 0 0 3 11 (-147729214248675) false = box19941_11_gram34_left := by decide +kernel

private def box19941_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram34_run0 0 0 3 11 (-147729214248675) true).map Grid.toRows)
private def box19941_11_gram34_right : Option (Grid 12) := box19941_11_gram34_rightRows.map Grid.ofRows
private theorem box19941_11_gram34_right_eq : splitChild? row19941Orientation.signs box19941_11_gram34_run0 0 0 3 11 (-147729214248675) true = box19941_11_gram34_right := by decide +kernel

private def box19941_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram34_left.bind (run row19941Orientation.signs 24 0x813080949062923190312130321060b4918481732153605250b140b184b093b887b381b3b07353b170b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram35_run0 : Option (Grid 12) := box19941_11_gram35_run0Rows.map Grid.ofRows
private theorem box19941_11_gram35_run0_eq : (box19941_11_gram34_left.bind (run row19941Orientation.signs 24 0x813080949062923190312130321060b4918481732153605250b140b184b093b887b381b3b07353b170b1b671b731b031)) = box19941_11_gram35_run0 := by decide +kernel

private theorem box19941_11_gram35_run : box19941_11_gram34_left.bind (run row19941Orientation.signs 24 0x813080949062923190312130321060b4918481732153605250b140b184b093b887b381b3b07353b170b1b671b731b031) = box19941_11_gram35_run0 :=
  box19941_11_gram35_run0_eq

def box19941_11_gram35 : Tree 12 := .close 24 0x813080949062923190312130321060b4918481732153605250b140b184b093b887b381b3b07353b170b1b671b731b031
private theorem box19941_11_gram35_checked : box19941_11_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram35_run (by decide +kernel)

private def box19941_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram34_right.bind (run row19941Orientation.signs 32 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b68063506520531061b460b48694b0545062635164b0b68060b4869464b0b6808694b67184b064b0612060b471838173605250b140b1b671b031612060b487b381b3b073))).map Grid.toRows)
private def box19941_11_gram36_run0 : Option (Grid 12) := box19941_11_gram36_run0Rows.map Grid.ofRows
private theorem box19941_11_gram36_run0_eq : (box19941_11_gram34_right.bind (run row19941Orientation.signs 32 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b68063506520531061b460b48694b0545062635164b0b68060b4869464b0b6808694b67184b064b0612060b471838173605250b140b1b671b031612060b487b381b3b073)) = box19941_11_gram36_run0 := by decide +kernel

private def box19941_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram36_run0.bind (run row19941Orientation.signs 17 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b6806350))).map Grid.toRows)
private def box19941_11_gram36_run32 : Option (Grid 12) := box19941_11_gram36_run32Rows.map Grid.ofRows
private theorem box19941_11_gram36_run32_eq : (box19941_11_gram36_run0.bind (run row19941Orientation.signs 17 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b6806350)) = box19941_11_gram36_run32 := by decide +kernel

private theorem box19941_11_gram36_run : box19941_11_gram34_right.bind (run row19941Orientation.signs 49 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b68063506520531061b460b48694b0545062635164b0b68060b4869464b0b6808694b67184b064b0612060b471838173605250b140b1b671b031612060b487b381b3b073) = box19941_11_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b68063506520531061b460b48694b0545062635164b0b68060b4869464b0b6808694b67184b064b0612060b471838173605250b140b1b671b031612060b487b381b3b073 box19941_11_gram36_run0_eq (box19941_11_gram36_run32_eq)

def box19941_11_gram36 : Tree 12 := .close 49 0x9084906292719761726184b060b49184976480b361526532b05184b064b0b68063506520531061b460b48694b0545062635164b0b68060b4869464b0b6808694b67184b064b0612060b471838173605250b140b1b671b031612060b487b381b3b073
private theorem box19941_11_gram36_checked : box19941_11_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram36_run (by decide +kernel)

def box19941_11_gram34 : Tree 12 := .split 18 0x65326520632060b4b073605270b150b140b1b073b65274b154b170b1b671b251b051b731 3 11 (-147729214248675) box19941_11_gram35 box19941_11_gram36
private theorem box19941_11_gram34_checked : box19941_11_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram34_run box19941_11_gram34_left_eq box19941_11_gram34_right_eq box19941_11_gram35_checked box19941_11_gram36_checked

private def box19941_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram33_right.bind (run row19941Orientation.signs 18 0x84b0612060b46052653270b150b140b1b0737081a1b481b365b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_11_gram37_run0 : Option (Grid 12) := box19941_11_gram37_run0Rows.map Grid.ofRows
private theorem box19941_11_gram37_run0_eq : (box19941_11_gram33_right.bind (run row19941Orientation.signs 18 0x84b0612060b46052653270b150b140b1b0737081a1b481b365b2b652b671b251b731b031)) = box19941_11_gram37_run0 := by decide +kernel

private theorem box19941_11_gram37_run : box19941_11_gram33_right.bind (run row19941Orientation.signs 18 0x84b0612060b46052653270b150b140b1b0737081a1b481b365b2b652b671b251b731b031) = box19941_11_gram37_run0 :=
  box19941_11_gram37_run0_eq

private def box19941_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram37_run0 0 0 3 11 (-147729214248675) false).map Grid.toRows)
private def box19941_11_gram37_left : Option (Grid 12) := box19941_11_gram37_leftRows.map Grid.ofRows
private theorem box19941_11_gram37_left_eq : splitChild? row19941Orientation.signs box19941_11_gram37_run0 0 0 3 11 (-147729214248675) false = box19941_11_gram37_left := by decide +kernel

private def box19941_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram37_run0 0 0 3 11 (-147729214248675) true).map Grid.toRows)
private def box19941_11_gram37_right : Option (Grid 12) := box19941_11_gram37_rightRows.map Grid.ofRows
private theorem box19941_11_gram37_right_eq : splitChild? row19941Orientation.signs box19941_11_gram37_run0 0 0 3 11 (-147729214248675) true = box19941_11_gram37_right := by decide +kernel

private def box19941_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram37_left.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b063b02130632061203210a3b7b6a7a087637561b460b49184a8b387b381b371b3a0b380b3b073a6532153a043653275b164b1a3b163b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_11_gram38_run0 : Option (Grid 12) := box19941_11_gram38_run0Rows.map Grid.ofRows
private theorem box19941_11_gram38_run0_eq : (box19941_11_gram37_left.bind (run row19941Orientation.signs 32 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b063b02130632061203210a3b7b6a7a087637561b460b49184a8b387b381b371b3a0b380b3b073a6532153a043653275b164b1a3b163b153b143b1b671b731b031)) = box19941_11_gram38_run0 := by decide +kernel

private def box19941_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram38_run0.bind (run row19941Orientation.signs 19 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b0))).map Grid.toRows)
private def box19941_11_gram38_run32 : Option (Grid 12) := box19941_11_gram38_run32Rows.map Grid.ofRows
private theorem box19941_11_gram38_run32_eq : (box19941_11_gram38_run0.bind (run row19941Orientation.signs 19 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b0)) = box19941_11_gram38_run32 := by decide +kernel

private theorem box19941_11_gram38_run : box19941_11_gram37_left.bind (run row19941Orientation.signs 51 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b063b02130632061203210a3b7b6a7a087637561b460b49184a8b387b381b371b3a0b380b3b073a6532153a043653275b164b1a3b163b153b143b1b671b731b031) = box19941_11_gram38_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b063b02130632061203210a3b7b6a7a087637561b460b49184a8b387b381b371b3a0b380b3b073a6532153a043653275b164b1a3b163b153b143b1b671b731b031 box19941_11_gram38_run0_eq (box19941_11_gram38_run32_eq)

def box19941_11_gram38 : Tree 12 := .close 51 0x908480a3a063a65390626052653292b160b150b140b1b981b971b671b251b2314031a8b084b063b02130632061203210a3b7b6a7a087637561b460b49184a8b387b381b371b3a0b380b3b073a6532153a043653275b164b1a3b163b153b143b1b671b731b031
private theorem box19941_11_gram38_checked : box19941_11_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram38_run (by decide +kernel)

private def box19941_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram37_right.bind (run row19941Orientation.signs 18 0x80949062923193b860b4b940906292319031918484b08173605250b140b187b381b3b073))).map Grid.toRows)
private def box19941_11_gram39_run0 : Option (Grid 12) := box19941_11_gram39_run0Rows.map Grid.ofRows
private theorem box19941_11_gram39_run0_eq : (box19941_11_gram37_right.bind (run row19941Orientation.signs 18 0x80949062923193b860b4b940906292319031918484b08173605250b140b187b381b3b073)) = box19941_11_gram39_run0 := by decide +kernel

private theorem box19941_11_gram39_run : box19941_11_gram37_right.bind (run row19941Orientation.signs 18 0x80949062923193b860b4b940906292319031918484b08173605250b140b187b381b3b073) = box19941_11_gram39_run0 :=
  box19941_11_gram39_run0_eq

def box19941_11_gram39 : Tree 12 := .close 18 0x80949062923193b860b4b940906292319031918484b08173605250b140b187b381b3b073
private theorem box19941_11_gram39_checked : box19941_11_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram39_run (by decide +kernel)

def box19941_11_gram37 : Tree 12 := .split 18 0x84b0612060b46052653270b150b140b1b0737081a1b481b365b2b652b671b251b731b031 3 11 (-147729214248675) box19941_11_gram38 box19941_11_gram39
private theorem box19941_11_gram37_checked : box19941_11_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram37_run box19941_11_gram37_left_eq box19941_11_gram37_right_eq box19941_11_gram38_checked box19941_11_gram39_checked

def box19941_11_gram33 : Tree 12 := .split 0 0x0 1 11 (54488759318377) box19941_11_gram34 box19941_11_gram37
private theorem box19941_11_gram33_checked : box19941_11_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram33_run box19941_11_gram33_left_eq box19941_11_gram33_right_eq box19941_11_gram34_checked box19941_11_gram37_checked

private def box19941_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram32_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4))).map Grid.toRows)
private def box19941_11_gram40_run0 : Option (Grid 12) := box19941_11_gram40_run0Rows.map Grid.ofRows
private theorem box19941_11_gram40_run0_eq : (box19941_11_gram32_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4)) = box19941_11_gram40_run0 := by decide +kernel

private theorem box19941_11_gram40_run : box19941_11_gram32_right.bind (run row19941Orientation.signs 3 0x74ba71baa1b4) = box19941_11_gram40_run0 :=
  box19941_11_gram40_run0_eq

private def box19941_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram40_run0 0 0 1 11 (54488759318377) false).map Grid.toRows)
private def box19941_11_gram40_left : Option (Grid 12) := box19941_11_gram40_leftRows.map Grid.ofRows
private theorem box19941_11_gram40_left_eq : splitChild? row19941Orientation.signs box19941_11_gram40_run0 0 0 1 11 (54488759318377) false = box19941_11_gram40_left := by decide +kernel

private def box19941_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram40_run0 0 0 1 11 (54488759318377) true).map Grid.toRows)
private def box19941_11_gram40_right : Option (Grid 12) := box19941_11_gram40_rightRows.map Grid.ofRows
private theorem box19941_11_gram40_right_eq : splitChild? row19941Orientation.signs box19941_11_gram40_run0 0 0 1 11 (54488759318377) true = box19941_11_gram40_right := by decide +kernel

private def box19941_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram40_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b74174ba71baa1b4b7a474b1b741))).map Grid.toRows)
private def box19941_11_gram41_run0 : Option (Grid 12) := box19941_11_gram41_run0Rows.map Grid.ofRows
private theorem box19941_11_gram41_run0_eq : (box19941_11_gram40_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b74174ba71baa1b4b7a474b1b741)) = box19941_11_gram41_run0 := by decide +kernel

private theorem box19941_11_gram41_run : box19941_11_gram40_left.bind (run row19941Orientation.signs 10 0xb1a7b7a474b1b74174ba71baa1b4b7a474b1b741) = box19941_11_gram41_run0 :=
  box19941_11_gram41_run0_eq

def box19941_11_gram41 : Tree 12 := .close 10 0xb1a7b7a474b1b74174ba71baa1b4b7a474b1b741
private theorem box19941_11_gram41_checked : box19941_11_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box19941_11_gram41_run (by decide +kernel)

private def box19941_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram40_right.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7b7a4a174b74174bab74174ba71baa1b474b1b731))).map Grid.toRows)
private def box19941_11_gram42_run0 : Option (Grid 12) := box19941_11_gram42_run0Rows.map Grid.ofRows
private theorem box19941_11_gram42_run0_eq : (box19941_11_gram40_right.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7b7a4a174b74174bab74174ba71baa1b474b1b731)) = box19941_11_gram42_run0 := by decide +kernel

private theorem box19941_11_gram42_run : box19941_11_gram40_right.bind (run row19941Orientation.signs 15 0xba71b74174ba71bab1a7b7a4a174b74174bab74174ba71baa1b474b1b731) = box19941_11_gram42_run0 :=
  box19941_11_gram42_run0_eq

def box19941_11_gram42 : Tree 12 := .close 15 0xba71b74174ba71bab1a7b7a4a174b74174bab74174ba71baa1b474b1b731
private theorem box19941_11_gram42_checked : box19941_11_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box19941_11_gram42_run (by decide +kernel)

def box19941_11_gram40 : Tree 12 := .split 3 0x74ba71baa1b4 1 11 (54488759318377) box19941_11_gram41 box19941_11_gram42
private theorem box19941_11_gram40_checked : box19941_11_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram40_run box19941_11_gram40_left_eq box19941_11_gram40_right_eq box19941_11_gram41_checked box19941_11_gram42_checked

def box19941_11_gram32 : Tree 12 := .split 3 0x708181b3b731 4 11 (42833702452090) box19941_11_gram33 box19941_11_gram40
private theorem box19941_11_gram32_checked : box19941_11_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_11_gram32_run box19941_11_gram32_left_eq box19941_11_gram32_right_eq box19941_11_gram33_checked box19941_11_gram40_checked

def box19941_11_gram18 : Tree 12 := .split 7 0xb0737083817393b887b381b3b731 1 11 (42833702452090) box19941_11_gram19 box19941_11_gram32
theorem box19941_11_gram18_checked : box19941_11_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box19941_11_gram18_run box19941_11_gram18_left_eq box19941_11_gram18_right_eq box19941_11_gram19_checked box19941_11_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
