module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram12_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731))).map Grid.toRows)
private def box19941_19_gram13_run0 : Option (Grid 12) := box19941_19_gram13_run0Rows.map Grid.ofRows
private theorem box19941_19_gram13_run0_eq : (box19941_19_gram12_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731)) = box19941_19_gram13_run0 := by decide +kernel

private theorem box19941_19_gram13_run : box19941_19_gram12_left.bind (run row19941Orientation.signs 5 0x817393b887b381b3b731) = box19941_19_gram13_run0 :=
  box19941_19_gram13_run0_eq

private def box19941_19_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram13_run0 0 0 4 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram13_left : Option (Grid 12) := box19941_19_gram13_leftRows.map Grid.ofRows
private theorem box19941_19_gram13_left_eq : splitChild? row19941Orientation.signs box19941_19_gram13_run0 0 0 4 11 (46813935644152) false = box19941_19_gram13_left := by decide +kernel

private def box19941_19_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram13_run0 0 0 4 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram13_right : Option (Grid 12) := box19941_19_gram13_rightRows.map Grid.ofRows
private theorem box19941_19_gram13_right_eq : splitChild? row19941Orientation.signs box19941_19_gram13_run0 0 0 4 11 (46813935644152) true = box19941_19_gram13_right := by decide +kernel

private theorem box19941_19_gram14_run : box19941_19_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram13_left

private def box19941_19_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram13_left 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram14_left : Option (Grid 12) := box19941_19_gram14_leftRows.map Grid.ofRows
private theorem box19941_19_gram14_left_eq : splitChild? row19941Orientation.signs box19941_19_gram13_left 0 0 1 11 (35337628032460) false = box19941_19_gram14_left := by decide +kernel

private def box19941_19_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram13_left 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram14_right : Option (Grid 12) := box19941_19_gram14_rightRows.map Grid.ofRows
private theorem box19941_19_gram14_right_eq : splitChild? row19941Orientation.signs box19941_19_gram13_left 0 0 1 11 (35337628032460) true = box19941_19_gram14_right := by decide +kernel

private def box19941_19_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram14_left.bind (run row19941Orientation.signs 5 0xb652b05254b142b1b251))).map Grid.toRows)
private def box19941_19_gram15_run0 : Option (Grid 12) := box19941_19_gram15_run0Rows.map Grid.ofRows
private theorem box19941_19_gram15_run0_eq : (box19941_19_gram14_left.bind (run row19941Orientation.signs 5 0xb652b05254b142b1b251)) = box19941_19_gram15_run0 := by decide +kernel

private theorem box19941_19_gram15_run : box19941_19_gram14_left.bind (run row19941Orientation.signs 5 0xb652b05254b142b1b251) = box19941_19_gram15_run0 :=
  box19941_19_gram15_run0_eq

private def box19941_19_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram15_run0 0 0 3 11 (-150100704149381) false).map Grid.toRows)
private def box19941_19_gram15_left : Option (Grid 12) := box19941_19_gram15_leftRows.map Grid.ofRows
private theorem box19941_19_gram15_left_eq : splitChild? row19941Orientation.signs box19941_19_gram15_run0 0 0 3 11 (-150100704149381) false = box19941_19_gram15_left := by decide +kernel

private def box19941_19_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram15_run0 0 0 3 11 (-150100704149381) true).map Grid.toRows)
private def box19941_19_gram15_right : Option (Grid 12) := box19941_19_gram15_rightRows.map Grid.ofRows
private theorem box19941_19_gram15_right_eq : splitChild? row19941Orientation.signs box19941_19_gram15_run0 0 0 3 11 (-150100704149381) true = box19941_19_gram15_right := by decide +kernel

private def box19941_19_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram15_left.bind (run row19941Orientation.signs 32 0x53626532321063b8869421535362b65264b163b1b671b25184b021303210215353626152653263b140b1b0312130321061b4b07321536152653264b163b153b170b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram16_run0 : Option (Grid 12) := box19941_19_gram16_run0Rows.map Grid.ofRows
private theorem box19941_19_gram16_run0_eq : (box19941_19_gram15_left.bind (run row19941Orientation.signs 32 0x53626532321063b8869421535362b65264b163b1b671b25184b021303210215353626152653263b140b1b0312130321061b4b07321536152653264b163b153b170b1b671b731b031)) = box19941_19_gram16_run0 := by decide +kernel

private def box19941_19_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram16_run0.bind (run row19941Orientation.signs 4 0x53626532321063b8))).map Grid.toRows)
private def box19941_19_gram16_run32 : Option (Grid 12) := box19941_19_gram16_run32Rows.map Grid.ofRows
private theorem box19941_19_gram16_run32_eq : (box19941_19_gram16_run0.bind (run row19941Orientation.signs 4 0x53626532321063b8)) = box19941_19_gram16_run32 := by decide +kernel

private theorem box19941_19_gram16_run : box19941_19_gram15_left.bind (run row19941Orientation.signs 36 0x53626532321063b8869421535362b65264b163b1b671b25184b021303210215353626152653263b140b1b0312130321061b4b07321536152653264b163b153b170b1b671b731b031) = box19941_19_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x53626532321063b8869421535362b65264b163b1b671b25184b021303210215353626152653263b140b1b0312130321061b4b07321536152653264b163b153b170b1b671b731b031 box19941_19_gram16_run0_eq (box19941_19_gram16_run32_eq)

def box19941_19_gram16 : Tree 12 := .close 36 0x53626532321063b8869421535362b65264b163b1b671b25184b021303210215353626152653263b140b1b0312130321061b4b07321536152653264b163b153b170b1b671b731b031
private theorem box19941_19_gram16_checked : box19941_19_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram16_run (by decide +kernel)

private def box19941_19_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram15_right.bind (run row19941Orientation.signs 28 0x80949062609492439043906260b1903193b861b4b67164b061b0b940906290419184924384b060b4425343b1b671803143b081b340b1b031))).map Grid.toRows)
private def box19941_19_gram17_run0 : Option (Grid 12) := box19941_19_gram17_run0Rows.map Grid.ofRows
private theorem box19941_19_gram17_run0_eq : (box19941_19_gram15_right.bind (run row19941Orientation.signs 28 0x80949062609492439043906260b1903193b861b4b67164b061b0b940906290419184924384b060b4425343b1b671803143b081b340b1b031)) = box19941_19_gram17_run0 := by decide +kernel

private theorem box19941_19_gram17_run : box19941_19_gram15_right.bind (run row19941Orientation.signs 28 0x80949062609492439043906260b1903193b861b4b67164b061b0b940906290419184924384b060b4425343b1b671803143b081b340b1b031) = box19941_19_gram17_run0 :=
  box19941_19_gram17_run0_eq

def box19941_19_gram17 : Tree 12 := .close 28 0x80949062609492439043906260b1903193b861b4b67164b061b0b940906290419184924384b060b4425343b1b671803143b081b340b1b031
private theorem box19941_19_gram17_checked : box19941_19_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram17_run (by decide +kernel)

def box19941_19_gram15 : Tree 12 := .split 5 0xb652b05254b142b1b251 3 11 (-150100704149381) box19941_19_gram16 box19941_19_gram17
private theorem box19941_19_gram15_checked : box19941_19_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram15_run box19941_19_gram15_left_eq box19941_19_gram15_right_eq box19941_19_gram16_checked box19941_19_gram17_checked

private def box19941_19_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram14_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_19_gram18_run0 : Option (Grid 12) := box19941_19_gram18_run0Rows.map Grid.ofRows
private theorem box19941_19_gram18_run0_eq : (box19941_19_gram14_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_19_gram18_run0 := by decide +kernel

private theorem box19941_19_gram18_run : box19941_19_gram14_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_19_gram18_run0 :=
  box19941_19_gram18_run0_eq

private def box19941_19_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram18_run0 0 0 3 11 (-150100704149381) false).map Grid.toRows)
private def box19941_19_gram18_left : Option (Grid 12) := box19941_19_gram18_leftRows.map Grid.ofRows
private theorem box19941_19_gram18_left_eq : splitChild? row19941Orientation.signs box19941_19_gram18_run0 0 0 3 11 (-150100704149381) false = box19941_19_gram18_left := by decide +kernel

private def box19941_19_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram18_run0 0 0 3 11 (-150100704149381) true).map Grid.toRows)
private def box19941_19_gram18_right : Option (Grid 12) := box19941_19_gram18_rightRows.map Grid.ofRows
private theorem box19941_19_gram18_right_eq : splitChild? row19941Orientation.signs box19941_19_gram18_run0 0 0 3 11 (-150100704149381) true = box19941_19_gram18_right := by decide +kernel

private def box19941_19_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram18_left.bind (run row19941Orientation.signs 16 0x21535362213032102153536221303210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_19_gram19_run0 : Option (Grid 12) := box19941_19_gram19_run0Rows.map Grid.ofRows
private theorem box19941_19_gram19_run0_eq : (box19941_19_gram18_left.bind (run row19941Orientation.signs 16 0x21535362213032102153536221303210215353626532213063203210215353b1)) = box19941_19_gram19_run0 := by decide +kernel

private theorem box19941_19_gram19_run : box19941_19_gram18_left.bind (run row19941Orientation.signs 16 0x21535362213032102153536221303210215353626532213063203210215353b1) = box19941_19_gram19_run0 :=
  box19941_19_gram19_run0_eq

def box19941_19_gram19 : Tree 12 := .close 16 0x21535362213032102153536221303210215353626532213063203210215353b1
private theorem box19941_19_gram19_checked : box19941_19_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram19_run (by decide +kernel)

private def box19941_19_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram18_right.bind (run row19941Orientation.signs 11 0xb67161b0b652431065b240b1b671b031b073708181b3))).map Grid.toRows)
private def box19941_19_gram20_run0 : Option (Grid 12) := box19941_19_gram20_run0Rows.map Grid.ofRows
private theorem box19941_19_gram20_run0_eq : (box19941_19_gram18_right.bind (run row19941Orientation.signs 11 0xb67161b0b652431065b240b1b671b031b073708181b3)) = box19941_19_gram20_run0 := by decide +kernel

private theorem box19941_19_gram20_run : box19941_19_gram18_right.bind (run row19941Orientation.signs 11 0xb67161b0b652431065b240b1b671b031b073708181b3) = box19941_19_gram20_run0 :=
  box19941_19_gram20_run0_eq

private def box19941_19_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram20_run0 0 0 4 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram20_left : Option (Grid 12) := box19941_19_gram20_leftRows.map Grid.ofRows
private theorem box19941_19_gram20_left_eq : splitChild? row19941Orientation.signs box19941_19_gram20_run0 0 0 4 11 (35337628032460) false = box19941_19_gram20_left := by decide +kernel

private def box19941_19_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram20_run0 0 0 4 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram20_right : Option (Grid 12) := box19941_19_gram20_rightRows.map Grid.ofRows
private theorem box19941_19_gram20_right_eq : splitChild? row19941Orientation.signs box19941_19_gram20_run0 0 0 4 11 (35337628032460) true = box19941_19_gram20_right := by decide +kernel

private def box19941_19_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram20_left.bind (run row19941Orientation.signs 25 0x80949062923193b860b4b96464b0b6808694b67164b061b06052653263b150b1534150b49184b65254b143b1b25184b061b0))).map Grid.toRows)
private def box19941_19_gram21_run0 : Option (Grid 12) := box19941_19_gram21_run0Rows.map Grid.ofRows
private theorem box19941_19_gram21_run0_eq : (box19941_19_gram20_left.bind (run row19941Orientation.signs 25 0x80949062923193b860b4b96464b0b6808694b67164b061b06052653263b150b1534150b49184b65254b143b1b25184b061b0)) = box19941_19_gram21_run0 := by decide +kernel

private theorem box19941_19_gram21_run : box19941_19_gram20_left.bind (run row19941Orientation.signs 25 0x80949062923193b860b4b96464b0b6808694b67164b061b06052653263b150b1534150b49184b65254b143b1b25184b061b0) = box19941_19_gram21_run0 :=
  box19941_19_gram21_run0_eq

def box19941_19_gram21 : Tree 12 := .close 25 0x80949062923193b860b4b96464b0b6808694b67164b061b06052653263b150b1534150b49184b65254b143b1b25184b061b0
private theorem box19941_19_gram21_checked : box19941_19_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram21_run (by decide +kernel)

private def box19941_19_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram20_right.bind (run row19941Orientation.signs 31 0x8094906260b4924393b842b5b265b96464b0b68060b486946532b671635164b061b06052653263b150b15341904150b49184b65254b143b1b25184b061b0))).map Grid.toRows)
private def box19941_19_gram22_run0 : Option (Grid 12) := box19941_19_gram22_run0Rows.map Grid.ofRows
private theorem box19941_19_gram22_run0_eq : (box19941_19_gram20_right.bind (run row19941Orientation.signs 31 0x8094906260b4924393b842b5b265b96464b0b68060b486946532b671635164b061b06052653263b150b15341904150b49184b65254b143b1b25184b061b0)) = box19941_19_gram22_run0 := by decide +kernel

private theorem box19941_19_gram22_run : box19941_19_gram20_right.bind (run row19941Orientation.signs 31 0x8094906260b4924393b842b5b265b96464b0b68060b486946532b671635164b061b06052653263b150b15341904150b49184b65254b143b1b25184b061b0) = box19941_19_gram22_run0 :=
  box19941_19_gram22_run0_eq

def box19941_19_gram22 : Tree 12 := .close 31 0x8094906260b4924393b842b5b265b96464b0b68060b486946532b671635164b061b06052653263b150b15341904150b49184b65254b143b1b25184b061b0
private theorem box19941_19_gram22_checked : box19941_19_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram20_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram22_run (by decide +kernel)

def box19941_19_gram20 : Tree 12 := .split 11 0xb67161b0b652431065b240b1b671b031b073708181b3 4 11 (35337628032460) box19941_19_gram21 box19941_19_gram22
private theorem box19941_19_gram20_checked : box19941_19_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram20_run box19941_19_gram20_left_eq box19941_19_gram20_right_eq box19941_19_gram21_checked box19941_19_gram22_checked

def box19941_19_gram18 : Tree 12 := .split 1 0xb731 3 11 (-150100704149381) box19941_19_gram19 box19941_19_gram20
private theorem box19941_19_gram18_checked : box19941_19_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram18_run box19941_19_gram18_left_eq box19941_19_gram18_right_eq box19941_19_gram19_checked box19941_19_gram20_checked

def box19941_19_gram14 : Tree 12 := .split 0 0x0 1 11 (35337628032460) box19941_19_gram15 box19941_19_gram18
private theorem box19941_19_gram14_checked : box19941_19_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram14_run box19941_19_gram14_left_eq box19941_19_gram14_right_eq box19941_19_gram15_checked box19941_19_gram18_checked

private def box19941_19_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_19_gram23_run0 : Option (Grid 12) := box19941_19_gram23_run0Rows.map Grid.ofRows
private theorem box19941_19_gram23_run0_eq : (box19941_19_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_19_gram23_run0 := by decide +kernel

private theorem box19941_19_gram23_run : box19941_19_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_19_gram23_run0 :=
  box19941_19_gram23_run0_eq

private def box19941_19_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram23_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram23_left : Option (Grid 12) := box19941_19_gram23_leftRows.map Grid.ofRows
private theorem box19941_19_gram23_left_eq : splitChild? row19941Orientation.signs box19941_19_gram23_run0 0 0 1 11 (35337628032460) false = box19941_19_gram23_left := by decide +kernel

private def box19941_19_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram23_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram23_right : Option (Grid 12) := box19941_19_gram23_rightRows.map Grid.ofRows
private theorem box19941_19_gram23_right_eq : splitChild? row19941Orientation.signs box19941_19_gram23_run0 0 0 1 11 (35337628032460) true = box19941_19_gram23_right := by decide +kernel

private def box19941_19_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram23_left.bind (run row19941Orientation.signs 32 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532637565326375653285b184b0637581737253653263b140b161b075ba43b787b3b07374b170b1b7a1b7a4a5b174b1b67171baa1b4b7a4b65274b1b251b731b031))).map Grid.toRows)
private def box19941_19_gram24_run0 : Option (Grid 12) := box19941_19_gram24_run0Rows.map Grid.ofRows
private theorem box19941_19_gram24_run0_eq : (box19941_19_gram23_left.bind (run row19941Orientation.signs 32 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532637565326375653285b184b0637581737253653263b140b161b075ba43b787b3b07374b170b1b7a1b7a4a5b174b1b67171baa1b4b7a4b65274b1b251b731b031)) = box19941_19_gram24_run0 := by decide +kernel

private def box19941_19_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram24_run0.bind (run row19941Orientation.signs 32 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532))).map Grid.toRows)
private def box19941_19_gram24_run32 : Option (Grid 12) := box19941_19_gram24_run32Rows.map Grid.ofRows
private theorem box19941_19_gram24_run32_eq : (box19941_19_gram24_run0.bind (run row19941Orientation.signs 32 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532)) = box19941_19_gram24_run32 := by decide +kernel

private def box19941_19_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram24_run32.bind (run row19941Orientation.signs 15 0x93b863b864988496427661b48694b974b674976464b16498849661b48694))).map Grid.toRows)
private def box19941_19_gram24_run64 : Option (Grid 12) := box19941_19_gram24_run64Rows.map Grid.ofRows
private theorem box19941_19_gram24_run64_eq : (box19941_19_gram24_run32.bind (run row19941Orientation.signs 15 0x93b863b864988496427661b48694b974b674976464b16498849661b48694)) = box19941_19_gram24_run64 := by decide +kernel

private theorem box19941_19_gram24_run : box19941_19_gram23_left.bind (run row19941Orientation.signs 79 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532637565326375653285b184b0637581737253653263b140b161b075ba43b787b3b07374b170b1b7a1b7a4a5b174b1b67171baa1b4b7a4b65274b1b251b731b031) = box19941_19_gram24_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532637565326375653285b184b0637581737253653263b140b161b075ba43b787b3b07374b170b1b7a1b7a4a5b174b1b67171baa1b4b7a4b65274b1b251b731b031 box19941_19_gram24_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532 box19941_19_gram24_run32_eq (box19941_19_gram24_run64_eq))

private def box19941_19_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram24_run64 0 0 3 11 (-150100704149381) false).map Grid.toRows)
private def box19941_19_gram24_left : Option (Grid 12) := box19941_19_gram24_leftRows.map Grid.ofRows
private theorem box19941_19_gram24_left_eq : splitChild? row19941Orientation.signs box19941_19_gram24_run64 0 0 3 11 (-150100704149381) false = box19941_19_gram24_left := by decide +kernel

private def box19941_19_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram24_run64 0 0 3 11 (-150100704149381) true).map Grid.toRows)
private def box19941_19_gram24_right : Option (Grid 12) := box19941_19_gram24_rightRows.map Grid.ofRows
private theorem box19941_19_gram24_right_eq : splitChild? row19941Orientation.signs box19941_19_gram24_run64 0 0 3 11 (-150100704149381) true = box19941_19_gram24_right := by decide +kernel

private def box19941_19_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram24_left.bind (run row19941Orientation.signs 7 0x9263924363b143b142b1b64143b0))).map Grid.toRows)
private def box19941_19_gram25_run0 : Option (Grid 12) := box19941_19_gram25_run0Rows.map Grid.ofRows
private theorem box19941_19_gram25_run0_eq : (box19941_19_gram24_left.bind (run row19941Orientation.signs 7 0x9263924363b143b142b1b64143b0)) = box19941_19_gram25_run0 := by decide +kernel

private theorem box19941_19_gram25_run : box19941_19_gram24_left.bind (run row19941Orientation.signs 7 0x9263924363b143b142b1b64143b0) = box19941_19_gram25_run0 :=
  box19941_19_gram25_run0_eq

def box19941_19_gram25 : Tree 12 := .close 7 0x9263924363b143b142b1b64143b0
private theorem box19941_19_gram25_checked : box19941_19_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram25_run (by decide +kernel)

private def box19941_19_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram24_right.bind (run row19941Orientation.signs 4 0x649363b143b1b641))).map Grid.toRows)
private def box19941_19_gram26_run0 : Option (Grid 12) := box19941_19_gram26_run0Rows.map Grid.ofRows
private theorem box19941_19_gram26_run0_eq : (box19941_19_gram24_right.bind (run row19941Orientation.signs 4 0x649363b143b1b641)) = box19941_19_gram26_run0 := by decide +kernel

private theorem box19941_19_gram26_run : box19941_19_gram24_right.bind (run row19941Orientation.signs 4 0x649363b143b1b641) = box19941_19_gram26_run0 :=
  box19941_19_gram26_run0_eq

def box19941_19_gram26 : Tree 12 := .close 4 0x649363b143b1b641
private theorem box19941_19_gram26_checked : box19941_19_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram26_run (by decide +kernel)

def box19941_19_gram24 : Tree 12 := .split 79 0x93b863b864988496427661b48694b974b674976464b16498849661b4869464b1b67164988496867561b486946152653264b1649886756375869461536152653264b1b671649886756375869461536152653264b1b6716375615361526532637565326375653285b184b0637581737253653263b140b161b075ba43b787b3b07374b170b1b7a1b7a4a5b174b1b67171baa1b4b7a4b65274b1b251b731b031 3 11 (-150100704149381) box19941_19_gram25 box19941_19_gram26
private theorem box19941_19_gram24_checked : box19941_19_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram23_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram24_run box19941_19_gram24_left_eq box19941_19_gram24_right_eq box19941_19_gram25_checked box19941_19_gram26_checked

private def box19941_19_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram23_right.bind (run row19941Orientation.signs 32 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071637075ba74ba71bab7a4b07374b164b1703174ba71bab7a474b1b7a474b171bab7a474b1b7a474b1b7a4a5b174b174ba71baa1b470b4b65254b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram27_run0 : Option (Grid 12) := box19941_19_gram27_run0Rows.map Grid.ofRows
private theorem box19941_19_gram27_run0_eq : (box19941_19_gram23_right.bind (run row19941Orientation.signs 32 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071637075ba74ba71bab7a4b07374b164b1703174ba71bab7a474b1b7a474b171bab7a474b1b7a474b1b7a4a5b174b174ba71baa1b470b4b65254b1b671b731b031)) = box19941_19_gram27_run0 := by decide +kernel

private def box19941_19_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram27_run0.bind (run row19941Orientation.signs 32 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071))).map Grid.toRows)
private def box19941_19_gram27_run32 : Option (Grid 12) := box19941_19_gram27_run32Rows.map Grid.ofRows
private theorem box19941_19_gram27_run32_eq : (box19941_19_gram27_run0.bind (run row19941Orientation.signs 32 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071)) = box19941_19_gram27_run32 := by decide +kernel

private def box19941_19_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram27_run32.bind (run row19941Orientation.signs 5 0xb38663758694653264b1))).map Grid.toRows)
private def box19941_19_gram27_run64 : Option (Grid 12) := box19941_19_gram27_run64Rows.map Grid.ofRows
private theorem box19941_19_gram27_run64_eq : (box19941_19_gram27_run32.bind (run row19941Orientation.signs 5 0xb38663758694653264b1)) = box19941_19_gram27_run64 := by decide +kernel

private theorem box19941_19_gram27_run : box19941_19_gram23_right.bind (run row19941Orientation.signs 69 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071637075ba74ba71bab7a4b07374b164b1703174ba71bab7a474b1b7a474b171bab7a474b1b7a474b1b7a4a5b174b174ba71baa1b470b4b65254b1b671b731b031) = box19941_19_gram27_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071637075ba74ba71bab7a4b07374b164b1703174ba71bab7a474b1b7a474b171bab7a474b1b7a474b1b7a4a5b174b174ba71baa1b470b4b65254b1b671b731b031 box19941_19_gram27_run0_eq (run_from_eq row19941Orientation.signs 32 5 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071 box19941_19_gram27_run32_eq (box19941_19_gram27_run64_eq))

def box19941_19_gram27 : Tree 12 := .close 69 0xb38663758694653264b163b1b671b47186b084b061b0b64075ba61b4b674b07460526532a5b174b150b140b1b7a1b67161b0637550b4a174b0736052653275b174b140b1b7a1b6715071637075ba74ba71bab7a4b07374b164b1703174ba71bab7a474b1b7a474b171bab7a474b1b7a474b1b7a4a5b174b174ba71baa1b470b4b65254b1b671b731b031
private theorem box19941_19_gram27_checked : box19941_19_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram27_run (by decide +kernel)

def box19941_19_gram23 : Tree 12 := .split 1 0x74ba 1 11 (35337628032460) box19941_19_gram24 box19941_19_gram27
private theorem box19941_19_gram23_checked : box19941_19_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram23_run box19941_19_gram23_left_eq box19941_19_gram23_right_eq box19941_19_gram24_checked box19941_19_gram27_checked

def box19941_19_gram13 : Tree 12 := .split 5 0x817393b887b381b3b731 4 11 (46813935644152) box19941_19_gram14 box19941_19_gram23
theorem box19941_19_gram13_checked : box19941_19_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram13_run box19941_19_gram13_left_eq box19941_19_gram13_right_eq box19941_19_gram14_checked box19941_19_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
