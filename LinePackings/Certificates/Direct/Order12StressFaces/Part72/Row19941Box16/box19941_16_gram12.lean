module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_16_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3))).map Grid.toRows)
private def box19941_16_gram12_run0 : Option (Grid 12) := box19941_16_gram12_run0Rows.map Grid.ofRows
private theorem box19941_16_gram12_run0_eq : (box19941_16_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3)) = box19941_16_gram12_run0 := by decide +kernel

private theorem box19941_16_gram12_run : box19941_16_gram11_left.bind (run row19941Orientation.signs 4 0x7083817393b887b3) = box19941_16_gram12_run0 :=
  box19941_16_gram12_run0_eq

private def box19941_16_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram12_run0 0 0 1 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram12_left : Option (Grid 12) := box19941_16_gram12_leftRows.map Grid.ofRows
private theorem box19941_16_gram12_left_eq : splitChild? row19941Orientation.signs box19941_16_gram12_run0 0 0 1 11 (45318166141760) false = box19941_16_gram12_left := by decide +kernel

private def box19941_16_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram12_run0 0 0 1 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram12_right : Option (Grid 12) := box19941_16_gram12_rightRows.map Grid.ofRows
private theorem box19941_16_gram12_right_eq : splitChild? row19941Orientation.signs box19941_16_gram12_run0 0 0 1 11 (45318166141760) true = box19941_16_gram12_right := by decide +kernel

private def box19941_16_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731))).map Grid.toRows)
private def box19941_16_gram13_run0 : Option (Grid 12) := box19941_16_gram13_run0Rows.map Grid.ofRows
private theorem box19941_16_gram13_run0_eq : (box19941_16_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731)) = box19941_16_gram13_run0 := by decide +kernel

private theorem box19941_16_gram13_run : box19941_16_gram12_left.bind (run row19941Orientation.signs 3 0xb652b251b731) = box19941_16_gram13_run0 :=
  box19941_16_gram13_run0_eq

private def box19941_16_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram13_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram13_left : Option (Grid 12) := box19941_16_gram13_leftRows.map Grid.ofRows
private theorem box19941_16_gram13_left_eq : splitChild? row19941Orientation.signs box19941_16_gram13_run0 0 0 4 11 (45318166141760) false = box19941_16_gram13_left := by decide +kernel

private def box19941_16_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram13_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram13_right : Option (Grid 12) := box19941_16_gram13_rightRows.map Grid.ofRows
private theorem box19941_16_gram13_right_eq : splitChild? row19941Orientation.signs box19941_16_gram13_run0 0 0 4 11 (45318166141760) true = box19941_16_gram13_right := by decide +kernel

private theorem box19941_16_gram14_run : box19941_16_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram13_left

private def box19941_16_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram13_left 0 0 3 11 (-149210258988271) false).map Grid.toRows)
private def box19941_16_gram14_left : Option (Grid 12) := box19941_16_gram14_leftRows.map Grid.ofRows
private theorem box19941_16_gram14_left_eq : splitChild? row19941Orientation.signs box19941_16_gram13_left 0 0 3 11 (-149210258988271) false = box19941_16_gram14_left := by decide +kernel

private def box19941_16_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram13_left 0 0 3 11 (-149210258988271) true).map Grid.toRows)
private def box19941_16_gram14_right : Option (Grid 12) := box19941_16_gram14_rightRows.map Grid.ofRows
private theorem box19941_16_gram14_right_eq : splitChild? row19941Orientation.signs box19941_16_gram13_left 0 0 3 11 (-149210258988271) true = box19941_16_gram14_right := by decide +kernel

private def box19941_16_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram14_left.bind (run row19941Orientation.signs 3 0x8173b07387b3))).map Grid.toRows)
private def box19941_16_gram15_run0 : Option (Grid 12) := box19941_16_gram15_run0Rows.map Grid.ofRows
private theorem box19941_16_gram15_run0_eq : (box19941_16_gram14_left.bind (run row19941Orientation.signs 3 0x8173b07387b3)) = box19941_16_gram15_run0 := by decide +kernel

private theorem box19941_16_gram15_run : box19941_16_gram14_left.bind (run row19941Orientation.signs 3 0x8173b07387b3) = box19941_16_gram15_run0 :=
  box19941_16_gram15_run0_eq

private def box19941_16_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram15_run0 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram15_left : Option (Grid 12) := box19941_16_gram15_leftRows.map Grid.ofRows
private theorem box19941_16_gram15_left_eq : splitChild? row19941Orientation.signs box19941_16_gram15_run0 0 0 1 11 (33774600269926) false = box19941_16_gram15_left := by decide +kernel

private def box19941_16_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram15_run0 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram15_right : Option (Grid 12) := box19941_16_gram15_rightRows.map Grid.ofRows
private theorem box19941_16_gram15_right_eq : splitChild? row19941Orientation.signs box19941_16_gram15_run0 0 0 1 11 (33774600269926) true = box19941_16_gram15_right := by decide +kernel

private def box19941_16_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram15_left.bind (run row19941Orientation.signs 32 0x80949062605260b1502121303210215392435362423190312130321061b4918442532153653243b1b671803184b064b02130632061204310321093b860b481b3215354b153b140b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram16_run0 : Option (Grid 12) := box19941_16_gram16_run0Rows.map Grid.ofRows
private theorem box19941_16_gram16_run0_eq : (box19941_16_gram15_left.bind (run row19941Orientation.signs 32 0x80949062605260b1502121303210215392435362423190312130321061b4918442532153653243b1b671803184b064b02130632061204310321093b860b481b3215354b153b140b1b671b731b031)) = box19941_16_gram16_run0 := by decide +kernel

private def box19941_16_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram16_run0.bind (run row19941Orientation.signs 7 0x80949062605260b1502121303210))).map Grid.toRows)
private def box19941_16_gram16_run32 : Option (Grid 12) := box19941_16_gram16_run32Rows.map Grid.ofRows
private theorem box19941_16_gram16_run32_eq : (box19941_16_gram16_run0.bind (run row19941Orientation.signs 7 0x80949062605260b1502121303210)) = box19941_16_gram16_run32 := by decide +kernel

private theorem box19941_16_gram16_run : box19941_16_gram15_left.bind (run row19941Orientation.signs 39 0x80949062605260b1502121303210215392435362423190312130321061b4918442532153653243b1b671803184b064b02130632061204310321093b860b481b3215354b153b140b1b671b731b031) = box19941_16_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x80949062605260b1502121303210215392435362423190312130321061b4918442532153653243b1b671803184b064b02130632061204310321093b860b481b3215354b153b140b1b671b731b031 box19941_16_gram16_run0_eq (box19941_16_gram16_run32_eq)

def box19941_16_gram16 : Tree 12 := .close 39 0x80949062605260b1502121303210215392435362423190312130321061b4918442532153653243b1b671803184b064b02130632061204310321093b860b481b3215354b153b140b1b671b731b031
private theorem box19941_16_gram16_checked : box19941_16_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram16_run (by decide +kernel)

private def box19941_16_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram15_right.bind (run row19941Orientation.signs 32 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052653264b163b1b671b251b94184b021306120321061b460b471832153b652605264b140b1b671b2515031502121306120321081b3b073215353b170b1b731b031))).map Grid.toRows)
private def box19941_16_gram17_run0 : Option (Grid 12) := box19941_16_gram17_run0Rows.map Grid.ofRows
private theorem box19941_16_gram17_run0_eq : (box19941_16_gram15_right.bind (run row19941Orientation.signs 32 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052653264b163b1b671b251b94184b021306120321061b460b471832153b652605264b140b1b671b2515031502121306120321081b3b073215353b170b1b731b031)) = box19941_16_gram17_run0 := by decide +kernel

private def box19941_16_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram17_run0.bind (run row19941Orientation.signs 28 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052))).map Grid.toRows)
private def box19941_16_gram17_run32 : Option (Grid 12) := box19941_16_gram17_run32Rows.map Grid.ofRows
private theorem box19941_16_gram17_run32_eq : (box19941_16_gram17_run0.bind (run row19941Orientation.signs 28 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052)) = box19941_16_gram17_run32 := by decide +kernel

private theorem box19941_16_gram17_run : box19941_16_gram15_right.bind (run row19941Orientation.signs 60 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052653264b163b1b671b251b94184b021306120321061b460b471832153b652605264b140b1b671b2515031502121306120321081b3b073215353b170b1b731b031) = box19941_16_gram17_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052653264b163b1b671b251b94184b021306120321061b460b471832153b652605264b140b1b671b2515031502121306120321081b3b073215353b170b1b731b031 box19941_16_gram17_run0_eq (box19941_16_gram17_run32_eq)

def box19941_16_gram17 : Tree 12 := .close 60 0x80949062605260b1923190315021b6802130321093b861b486942153536264b1b961b6802130321061b48694918421535362b65261526052653264b163b1b671b251b94184b021306120321061b460b471832153b652605264b140b1b671b2515031502121306120321081b3b073215353b170b1b731b031
private theorem box19941_16_gram17_checked : box19941_16_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram17_run (by decide +kernel)

def box19941_16_gram15 : Tree 12 := .split 3 0x8173b07387b3 1 11 (33774600269926) box19941_16_gram16 box19941_16_gram17
private theorem box19941_16_gram15_checked : box19941_16_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram15_run box19941_16_gram15_left_eq box19941_16_gram15_right_eq box19941_16_gram16_checked box19941_16_gram17_checked

private def box19941_16_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram14_right.bind (run row19941Orientation.signs 4 0x431040b1b031b073))).map Grid.toRows)
private def box19941_16_gram18_run0 : Option (Grid 12) := box19941_16_gram18_run0Rows.map Grid.ofRows
private theorem box19941_16_gram18_run0_eq : (box19941_16_gram14_right.bind (run row19941Orientation.signs 4 0x431040b1b031b073)) = box19941_16_gram18_run0 := by decide +kernel

private theorem box19941_16_gram18_run : box19941_16_gram14_right.bind (run row19941Orientation.signs 4 0x431040b1b031b073) = box19941_16_gram18_run0 :=
  box19941_16_gram18_run0_eq

private def box19941_16_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram18_run0 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram18_left : Option (Grid 12) := box19941_16_gram18_leftRows.map Grid.ofRows
private theorem box19941_16_gram18_left_eq : splitChild? row19941Orientation.signs box19941_16_gram18_run0 0 0 1 11 (33774600269926) false = box19941_16_gram18_left := by decide +kernel

private def box19941_16_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram18_run0 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram18_right : Option (Grid 12) := box19941_16_gram18_rightRows.map Grid.ofRows
private theorem box19941_16_gram18_right_eq : splitChild? row19941Orientation.signs box19941_16_gram18_run0 0 0 1 11 (33774600269926) true = box19941_16_gram18_right := by decide +kernel

private def box19941_16_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram18_left.bind (run row19941Orientation.signs 28 0x8490843080949083906260b184b093b861b4b9439243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_16_gram19_run0 : Option (Grid 12) := box19941_16_gram19_run0Rows.map Grid.ofRows
private theorem box19941_16_gram19_run0_eq : (box19941_16_gram18_left.bind (run row19941Orientation.signs 28 0x8490843080949083906260b184b093b861b4b9439243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031)) = box19941_16_gram19_run0 := by decide +kernel

private theorem box19941_16_gram19_run : box19941_16_gram18_left.bind (run row19941Orientation.signs 28 0x8490843080949083906260b184b093b861b4b9439243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031) = box19941_16_gram19_run0 :=
  box19941_16_gram19_run0_eq

def box19941_16_gram19 : Tree 12 := .close 28 0x8490843080949083906260b184b093b861b4b9439243b671803164b061b093b881b34253b943b65254b143b142b140b1b671b251b731b031
private theorem box19941_16_gram19_checked : box19941_16_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram19_run (by decide +kernel)

private def box19941_16_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram18_right.bind (run row19941Orientation.signs 32 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b65260b16351b25164b061b0b68061b460b486942153b652b671b25184b064b0803161b081b36052b671534181b061b0652060b450b454b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram20_run0 : Option (Grid 12) := box19941_16_gram20_run0Rows.map Grid.ofRows
private theorem box19941_16_gram20_run0_eq : (box19941_16_gram18_right.bind (run row19941Orientation.signs 32 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b65260b16351b25164b061b0b68061b460b486942153b652b671b25184b064b0803161b081b36052b671534181b061b0652060b450b454b143b140b1b671b731b031)) = box19941_16_gram20_run0 := by decide +kernel

private def box19941_16_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram20_run0.bind (run row19941Orientation.signs 16 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b652))).map Grid.toRows)
private def box19941_16_gram20_run32 : Option (Grid 12) := box19941_16_gram20_run32Rows.map Grid.ofRows
private theorem box19941_16_gram20_run32_eq : (box19941_16_gram20_run0.bind (run row19941Orientation.signs 16 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b652)) = box19941_16_gram20_run32 := by decide +kernel

private theorem box19941_16_gram20_run : box19941_16_gram18_right.bind (run row19941Orientation.signs 48 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b65260b16351b25164b061b0b68061b460b486942153b652b671b25184b064b0803161b081b36052b671534181b061b0652060b450b454b143b140b1b671b731b031) = box19941_16_gram20_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b65260b16351b25164b061b0b68061b460b486942153b652b671b25184b064b0803161b081b36052b671534181b061b0652060b450b454b143b140b1b671b731b031 box19941_16_gram20_run0_eq (box19941_16_gram20_run32_eq)

def box19941_16_gram20 : Tree 12 := .close 48 0xb680b640b05450626052653264b160b150b1b05161b0b68061b486945062b65260b16351b25164b061b0b68061b460b486942153b652b671b25184b064b0803161b081b36052b671534181b061b0652060b450b454b143b140b1b671b731b031
private theorem box19941_16_gram20_checked : box19941_16_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram18_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram20_run (by decide +kernel)

def box19941_16_gram18 : Tree 12 := .split 4 0x431040b1b031b073 1 11 (33774600269926) box19941_16_gram19 box19941_16_gram20
private theorem box19941_16_gram18_checked : box19941_16_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram18_run box19941_16_gram18_left_eq box19941_16_gram18_right_eq box19941_16_gram19_checked box19941_16_gram20_checked

def box19941_16_gram14 : Tree 12 := .split 0 0x0 3 11 (-149210258988271) box19941_16_gram15 box19941_16_gram18
private theorem box19941_16_gram14_checked : box19941_16_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram14_run box19941_16_gram14_left_eq box19941_16_gram14_right_eq box19941_16_gram15_checked box19941_16_gram18_checked

private def box19941_16_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram13_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_16_gram21_run0 : Option (Grid 12) := box19941_16_gram21_run0Rows.map Grid.ofRows
private theorem box19941_16_gram21_run0_eq : (box19941_16_gram13_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_16_gram21_run0 := by decide +kernel

private theorem box19941_16_gram21_run : box19941_16_gram13_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_16_gram21_run0 :=
  box19941_16_gram21_run0_eq

private def box19941_16_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram21_run0 0 0 3 11 (-149210258988271) false).map Grid.toRows)
private def box19941_16_gram21_left : Option (Grid 12) := box19941_16_gram21_leftRows.map Grid.ofRows
private theorem box19941_16_gram21_left_eq : splitChild? row19941Orientation.signs box19941_16_gram21_run0 0 0 3 11 (-149210258988271) false = box19941_16_gram21_left := by decide +kernel

private def box19941_16_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram21_run0 0 0 3 11 (-149210258988271) true).map Grid.toRows)
private def box19941_16_gram21_right : Option (Grid 12) := box19941_16_gram21_rightRows.map Grid.ofRows
private theorem box19941_16_gram21_right_eq : splitChild? row19941Orientation.signs box19941_16_gram21_run0 0 0 3 11 (-149210258988271) true = box19941_16_gram21_right := by decide +kernel

private def box19941_16_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram21_left.bind (run row19941Orientation.signs 23 0xb1a7a1b4b1a471a4a174b17374b1b7a1b74174ba71bab7a474b1b74174ba71bab7a474b174bab7a474b174bab731))).map Grid.toRows)
private def box19941_16_gram22_run0 : Option (Grid 12) := box19941_16_gram22_run0Rows.map Grid.ofRows
private theorem box19941_16_gram22_run0_eq : (box19941_16_gram21_left.bind (run row19941Orientation.signs 23 0xb1a7a1b4b1a471a4a174b17374b1b7a1b74174ba71bab7a474b1b74174ba71bab7a474b174bab7a474b174bab731)) = box19941_16_gram22_run0 := by decide +kernel

private theorem box19941_16_gram22_run : box19941_16_gram21_left.bind (run row19941Orientation.signs 23 0xb1a7a1b4b1a471a4a174b17374b1b7a1b74174ba71bab7a474b1b74174ba71bab7a474b174bab7a474b174bab731) = box19941_16_gram22_run0 :=
  box19941_16_gram22_run0_eq

def box19941_16_gram22 : Tree 12 := .close 23 0xb1a7a1b4b1a471a4a174b17374b1b7a1b74174ba71bab7a474b1b74174ba71bab7a474b174bab7a474b174bab731
private theorem box19941_16_gram22_checked : box19941_16_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram22_run (by decide +kernel)

private def box19941_16_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram21_right.bind (run row19941Orientation.signs 3 0xb03181b3b073))).map Grid.toRows)
private def box19941_16_gram23_run0 : Option (Grid 12) := box19941_16_gram23_run0Rows.map Grid.ofRows
private theorem box19941_16_gram23_run0_eq : (box19941_16_gram21_right.bind (run row19941Orientation.signs 3 0xb03181b3b073)) = box19941_16_gram23_run0 := by decide +kernel

private theorem box19941_16_gram23_run : box19941_16_gram21_right.bind (run row19941Orientation.signs 3 0xb03181b3b073) = box19941_16_gram23_run0 :=
  box19941_16_gram23_run0_eq

private def box19941_16_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram23_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram23_left : Option (Grid 12) := box19941_16_gram23_leftRows.map Grid.ofRows
private theorem box19941_16_gram23_left_eq : splitChild? row19941Orientation.signs box19941_16_gram23_run0 0 0 4 11 (56861732013594) false = box19941_16_gram23_left := by decide +kernel

private def box19941_16_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram23_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram23_right : Option (Grid 12) := box19941_16_gram23_rightRows.map Grid.ofRows
private theorem box19941_16_gram23_right_eq : splitChild? row19941Orientation.signs box19941_16_gram23_run0 0 0 4 11 (56861732013594) true = box19941_16_gram23_right := by decide +kernel

private def box19941_16_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram23_left.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b38173b0736052653263b143b1b7a1b671657161b075ba43b750b4b67487b371b3b07374b170b1b7a164b0b7a474b1b67171baa5b4a1b4b7a474b154b142b140b1))).map Grid.toRows)
private def box19941_16_gram24_run0 : Option (Grid 12) := box19941_16_gram24_run0Rows.map Grid.ofRows
private theorem box19941_16_gram24_run0_eq : (box19941_16_gram23_left.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b38173b0736052653263b143b1b7a1b671657161b075ba43b750b4b67487b371b3b07374b170b1b7a164b0b7a474b1b67171baa5b4a1b4b7a474b154b142b140b1)) = box19941_16_gram24_run0 := by decide +kernel

private def box19941_16_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram24_run0.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b3))).map Grid.toRows)
private def box19941_16_gram24_run32 : Option (Grid 12) := box19941_16_gram24_run32Rows.map Grid.ofRows
private theorem box19941_16_gram24_run32_eq : (box19941_16_gram24_run0.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b3)) = box19941_16_gram24_run32 := by decide +kernel

private def box19941_16_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram24_run32.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b064988675))).map Grid.toRows)
private def box19941_16_gram24_run64 : Option (Grid 12) := box19941_16_gram24_run64Rows.map Grid.ofRows
private theorem box19941_16_gram24_run64_eq : (box19941_16_gram24_run32.bind (run row19941Orientation.signs 32 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b064988675)) = box19941_16_gram24_run64 := by decide +kernel

private def box19941_16_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram24_run64.bind (run row19941Orientation.signs 3 0x605260426541))).map Grid.toRows)
private def box19941_16_gram24_run96 : Option (Grid 12) := box19941_16_gram24_run96Rows.map Grid.ofRows
private theorem box19941_16_gram24_run96_eq : (box19941_16_gram24_run64.bind (run row19941Orientation.signs 3 0x605260426541)) = box19941_16_gram24_run96 := by decide +kernel

private theorem box19941_16_gram24_run : box19941_16_gram23_left.bind (run row19941Orientation.signs 99 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b38173b0736052653263b143b1b7a1b671657161b075ba43b750b4b67487b371b3b07374b170b1b7a164b0b7a474b1b67171baa5b4a1b4b7a474b154b142b140b1) = box19941_16_gram24_run96 :=
  run_from_eq row19941Orientation.signs 32 67 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b38173b0736052653263b143b1b7a1b671657161b075ba43b750b4b67487b371b3b07374b170b1b7a164b0b7a474b1b67171baa5b4a1b4b7a474b154b142b140b1 box19941_16_gram24_run0_eq (run_from_eq row19941Orientation.signs 32 35 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b3 box19941_16_gram24_run32_eq (run_from_eq row19941Orientation.signs 32 3 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b064988675 box19941_16_gram24_run64_eq (box19941_16_gram24_run96_eq)))

def box19941_16_gram24 : Tree 12 := .close 99 0x60526042654154316031634043b8649884964276867561b460b486946152653264b1b67184b075ba64988675637561b4869472536152653285b1b671803184b064b0649886756375869487b3817361526052653285b1b7a1b671803184b064b061b075ba637550b487b371b38173b07360526532b7a1b671803161b075ba637550b487b371b38173b0736052653263b143b1b7a1b671657161b075ba43b750b4b67487b371b3b07374b170b1b7a164b0b7a474b1b67171baa5b4a1b4b7a474b154b142b140b1
private theorem box19941_16_gram24_checked : box19941_16_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram24_run (by decide +kernel)

private def box19941_16_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_16_gram25_run0 : Option (Grid 12) := box19941_16_gram25_run0Rows.map Grid.ofRows
private theorem box19941_16_gram25_run0_eq : (box19941_16_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4)) = box19941_16_gram25_run0 := by decide +kernel

private theorem box19941_16_gram25_run : box19941_16_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4) = box19941_16_gram25_run0 :=
  box19941_16_gram25_run0_eq

def box19941_16_gram25 : Tree 12 := .close 6 0xb174b17374b1b7a174baa1b4
private theorem box19941_16_gram25_checked : box19941_16_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram25_run (by decide +kernel)

def box19941_16_gram23 : Tree 12 := .split 3 0xb03181b3b073 4 11 (56861732013594) box19941_16_gram24 box19941_16_gram25
private theorem box19941_16_gram23_checked : box19941_16_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram23_run box19941_16_gram23_left_eq box19941_16_gram23_right_eq box19941_16_gram24_checked box19941_16_gram25_checked

def box19941_16_gram21 : Tree 12 := .split 2 0x74baa1b4 3 11 (-149210258988271) box19941_16_gram22 box19941_16_gram23
private theorem box19941_16_gram21_checked : box19941_16_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram21_run box19941_16_gram21_left_eq box19941_16_gram21_right_eq box19941_16_gram22_checked box19941_16_gram23_checked

def box19941_16_gram13 : Tree 12 := .split 3 0xb652b251b731 4 11 (45318166141760) box19941_16_gram14 box19941_16_gram21
private theorem box19941_16_gram13_checked : box19941_16_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram13_run box19941_16_gram13_left_eq box19941_16_gram13_right_eq box19941_16_gram14_checked box19941_16_gram21_checked

private def box19941_16_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731))).map Grid.toRows)
private def box19941_16_gram26_run0 : Option (Grid 12) := box19941_16_gram26_run0Rows.map Grid.ofRows
private theorem box19941_16_gram26_run0_eq : (box19941_16_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731)) = box19941_16_gram26_run0 := by decide +kernel

private theorem box19941_16_gram26_run : box19941_16_gram12_right.bind (run row19941Orientation.signs 6 0xb073708181b3b652b251b731) = box19941_16_gram26_run0 :=
  box19941_16_gram26_run0_eq

private def box19941_16_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram26_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram26_left : Option (Grid 12) := box19941_16_gram26_leftRows.map Grid.ofRows
private theorem box19941_16_gram26_left_eq : splitChild? row19941Orientation.signs box19941_16_gram26_run0 0 0 4 11 (45318166141760) false = box19941_16_gram26_left := by decide +kernel

private def box19941_16_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram26_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram26_right : Option (Grid 12) := box19941_16_gram26_rightRows.map Grid.ofRows
private theorem box19941_16_gram26_right_eq : splitChild? row19941Orientation.signs box19941_16_gram26_run0 0 0 4 11 (45318166141760) true = box19941_16_gram26_right := by decide +kernel

private theorem box19941_16_gram27_run : box19941_16_gram26_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram26_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram26_left

private def box19941_16_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram26_left 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram27_left : Option (Grid 12) := box19941_16_gram27_leftRows.map Grid.ofRows
private theorem box19941_16_gram27_left_eq : splitChild? row19941Orientation.signs box19941_16_gram26_left 0 0 1 11 (56861732013594) false = box19941_16_gram27_left := by decide +kernel

private def box19941_16_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram26_left 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram27_right : Option (Grid 12) := box19941_16_gram27_rightRows.map Grid.ofRows
private theorem box19941_16_gram27_right_eq : splitChild? row19941Orientation.signs box19941_16_gram26_left 0 0 1 11 (56861732013594) true = box19941_16_gram27_right := by decide +kernel

private def box19941_16_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram27_left.bind (run row19941Orientation.signs 7 0x65b2b65240b1b671b251b731b031))).map Grid.toRows)
private def box19941_16_gram28_run0 : Option (Grid 12) := box19941_16_gram28_run0Rows.map Grid.ofRows
private theorem box19941_16_gram28_run0_eq : (box19941_16_gram27_left.bind (run row19941Orientation.signs 7 0x65b2b65240b1b671b251b731b031)) = box19941_16_gram28_run0 := by decide +kernel

private theorem box19941_16_gram28_run : box19941_16_gram27_left.bind (run row19941Orientation.signs 7 0x65b2b65240b1b671b251b731b031) = box19941_16_gram28_run0 :=
  box19941_16_gram28_run0_eq

private def box19941_16_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram28_run0 0 0 3 11 (-149210258988271) false).map Grid.toRows)
private def box19941_16_gram28_left : Option (Grid 12) := box19941_16_gram28_leftRows.map Grid.ofRows
private theorem box19941_16_gram28_left_eq : splitChild? row19941Orientation.signs box19941_16_gram28_run0 0 0 3 11 (-149210258988271) false = box19941_16_gram28_left := by decide +kernel

private def box19941_16_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram28_run0 0 0 3 11 (-149210258988271) true).map Grid.toRows)
private def box19941_16_gram28_right : Option (Grid 12) := box19941_16_gram28_rightRows.map Grid.ofRows
private theorem box19941_16_gram28_right_eq : splitChild? row19941Orientation.signs box19941_16_gram28_run0 0 0 3 11 (-149210258988271) true = box19941_16_gram28_right := by decide +kernel

private def box19941_16_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram28_left.bind (run row19941Orientation.signs 29 0x80949062605292319031803150212130321060b4918481732153536240b184b0321093b887b381b3b0732153653263b153b170b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram29_run0 : Option (Grid 12) := box19941_16_gram29_run0Rows.map Grid.ofRows
private theorem box19941_16_gram29_run0_eq : (box19941_16_gram28_left.bind (run row19941Orientation.signs 29 0x80949062605292319031803150212130321060b4918481732153536240b184b0321093b887b381b3b0732153653263b153b170b1b671b731b031)) = box19941_16_gram29_run0 := by decide +kernel

private theorem box19941_16_gram29_run : box19941_16_gram28_left.bind (run row19941Orientation.signs 29 0x80949062605292319031803150212130321060b4918481732153536240b184b0321093b887b381b3b0732153653263b153b170b1b671b731b031) = box19941_16_gram29_run0 :=
  box19941_16_gram29_run0_eq

def box19941_16_gram29 : Tree 12 := .close 29 0x80949062605292319031803150212130321060b4918481732153536240b184b0321093b887b381b3b0732153653263b153b170b1b671b731b031
private theorem box19941_16_gram29_checked : box19941_16_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram29_run (by decide +kernel)

private def box19941_16_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram28_right.bind (run row19941Orientation.signs 22 0xb671612061b460b464b1b671612060b46052653250b140b1632071838173b073605270b150b187b381b3b073))).map Grid.toRows)
private def box19941_16_gram30_run0 : Option (Grid 12) := box19941_16_gram30_run0Rows.map Grid.ofRows
private theorem box19941_16_gram30_run0_eq : (box19941_16_gram28_right.bind (run row19941Orientation.signs 22 0xb671612061b460b464b1b671612060b46052653250b140b1632071838173b073605270b150b187b381b3b073)) = box19941_16_gram30_run0 := by decide +kernel

private theorem box19941_16_gram30_run : box19941_16_gram28_right.bind (run row19941Orientation.signs 22 0xb671612061b460b464b1b671612060b46052653250b140b1632071838173b073605270b150b187b381b3b073) = box19941_16_gram30_run0 :=
  box19941_16_gram30_run0_eq

private def box19941_16_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram30_run0 0 0 4 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram30_left : Option (Grid 12) := box19941_16_gram30_leftRows.map Grid.ofRows
private theorem box19941_16_gram30_left_eq : splitChild? row19941Orientation.signs box19941_16_gram30_run0 0 0 4 11 (33774600269926) false = box19941_16_gram30_left := by decide +kernel

private def box19941_16_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram30_run0 0 0 4 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram30_right : Option (Grid 12) := box19941_16_gram30_rightRows.map Grid.ofRows
private theorem box19941_16_gram30_right_eq : splitChild? row19941Orientation.signs box19941_16_gram30_run0 0 0 4 11 (33774600269926) true = box19941_16_gram30_right := by decide +kernel

private def box19941_16_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram30_left.bind (run row19941Orientation.signs 32 0x80949062923184b093b8b94060b49184b05490625062923184b064b0b68060b486949184b054506284b0b68060b48694b05184b064b0b6805062b05160b48694506264b0b68060b4869464b0b680b671612060b4869454b184b064b0))).map Grid.toRows)
private def box19941_16_gram31_run0 : Option (Grid 12) := box19941_16_gram31_run0Rows.map Grid.ofRows
private theorem box19941_16_gram31_run0_eq : (box19941_16_gram30_left.bind (run row19941Orientation.signs 32 0x80949062923184b093b8b94060b49184b05490625062923184b064b0b68060b486949184b054506284b0b68060b48694b05184b064b0b6805062b05160b48694506264b0b68060b4869464b0b680b671612060b4869454b184b064b0)) = box19941_16_gram31_run0 := by decide +kernel

private def box19941_16_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram31_run0.bind (run row19941Orientation.signs 14 0x80949062923184b093b8b94060b49184b05490625062923184b064b0))).map Grid.toRows)
private def box19941_16_gram31_run32 : Option (Grid 12) := box19941_16_gram31_run32Rows.map Grid.ofRows
private theorem box19941_16_gram31_run32_eq : (box19941_16_gram31_run0.bind (run row19941Orientation.signs 14 0x80949062923184b093b8b94060b49184b05490625062923184b064b0)) = box19941_16_gram31_run32 := by decide +kernel

private theorem box19941_16_gram31_run : box19941_16_gram30_left.bind (run row19941Orientation.signs 46 0x80949062923184b093b8b94060b49184b05490625062923184b064b0b68060b486949184b054506284b0b68060b48694b05184b064b0b6805062b05160b48694506264b0b68060b4869464b0b680b671612060b4869454b184b064b0) = box19941_16_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x80949062923184b093b8b94060b49184b05490625062923184b064b0b68060b486949184b054506284b0b68060b48694b05184b064b0b6805062b05160b48694506264b0b68060b4869464b0b680b671612060b4869454b184b064b0 box19941_16_gram31_run0_eq (box19941_16_gram31_run32_eq)

def box19941_16_gram31 : Tree 12 := .close 46 0x80949062923184b093b8b94060b49184b05490625062923184b064b0b68060b486949184b054506284b0b68060b48694b05184b064b0b6805062b05160b48694506264b0b68060b4869464b0b680b671612060b4869454b184b064b0
private theorem box19941_16_gram31_checked : box19941_16_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram30_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram31_run (by decide +kernel)

private def box19941_16_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram30_right.bind (run row19941Orientation.signs 32 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b45062b051b68060b48694506264b19031b680612061b460b4869464b184b0b680612061b460b48694918464b154b140b184b0))).map Grid.toRows)
private def box19941_16_gram32_run0 : Option (Grid 12) := box19941_16_gram32_run0Rows.map Grid.ofRows
private theorem box19941_16_gram32_run0_eq : (box19941_16_gram30_right.bind (run row19941Orientation.signs 32 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b45062b051b68060b48694506264b19031b680612061b460b4869464b184b0b680612061b460b48694918464b154b140b184b0)) = box19941_16_gram32_run0 := by decide +kernel

private def box19941_16_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram32_run0.bind (run row19941Orientation.signs 32 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b486945062))).map Grid.toRows)
private def box19941_16_gram32_run32 : Option (Grid 12) := box19941_16_gram32_run32Rows.map Grid.ofRows
private theorem box19941_16_gram32_run32_eq : (box19941_16_gram32_run0.bind (run row19941Orientation.signs 32 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b486945062)) = box19941_16_gram32_run32 := by decide +kernel

private def box19941_16_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram32_run32.bind (run row19941Orientation.signs 8 0xb98191b0b980b94081308094918480b3))).map Grid.toRows)
private def box19941_16_gram32_run64 : Option (Grid 12) := box19941_16_gram32_run64Rows.map Grid.ofRows
private theorem box19941_16_gram32_run64_eq : (box19941_16_gram32_run32.bind (run row19941Orientation.signs 8 0xb98191b0b980b94081308094918480b3)) = box19941_16_gram32_run64 := by decide +kernel

private theorem box19941_16_gram32_run : box19941_16_gram30_right.bind (run row19941Orientation.signs 72 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b45062b051b68060b48694506264b19031b680612061b460b4869464b184b0b680612061b460b48694918464b154b140b184b0) = box19941_16_gram32_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b45062b051b68060b48694506264b19031b680612061b460b4869464b184b0b680612061b460b48694918464b154b140b184b0 box19941_16_gram32_run0_eq (run_from_eq row19941Orientation.signs 32 8 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b486945062 box19941_16_gram32_run32_eq (box19941_16_gram32_run64_eq))

def box19941_16_gram32 : Tree 12 := .close 72 0xb98191b0b980b94081308094918480b3906292b1b251b05184b0b9402130321021b5b26560b491849084b05490625062923184b0b680652060b48694918464b1b05184b0b680612061b460b48694506264b1b05184b0b680612061b460b45062b051b68060b48694506264b19031b680612061b460b4869464b184b0b680612061b460b48694918464b154b140b184b0
private theorem box19941_16_gram32_checked : box19941_16_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram30_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram32_run (by decide +kernel)

def box19941_16_gram30 : Tree 12 := .split 22 0xb671612061b460b464b1b671612060b46052653250b140b1632071838173b073605270b150b187b381b3b073 4 11 (33774600269926) box19941_16_gram31 box19941_16_gram32
private theorem box19941_16_gram30_checked : box19941_16_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram28_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram30_run box19941_16_gram30_left_eq box19941_16_gram30_right_eq box19941_16_gram31_checked box19941_16_gram32_checked

def box19941_16_gram28 : Tree 12 := .split 7 0x65b2b65240b1b671b251b731b031 3 11 (-149210258988271) box19941_16_gram29 box19941_16_gram30
private theorem box19941_16_gram28_checked : box19941_16_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram28_run box19941_16_gram28_left_eq box19941_16_gram28_right_eq box19941_16_gram29_checked box19941_16_gram30_checked

private def box19941_16_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram27_right.bind (run row19941Orientation.signs 10 0x40b1b073215365b253b170b1b671b341b731b031))).map Grid.toRows)
private def box19941_16_gram33_run0 : Option (Grid 12) := box19941_16_gram33_run0Rows.map Grid.ofRows
private theorem box19941_16_gram33_run0_eq : (box19941_16_gram27_right.bind (run row19941Orientation.signs 10 0x40b1b073215365b253b170b1b671b341b731b031)) = box19941_16_gram33_run0 := by decide +kernel

private theorem box19941_16_gram33_run : box19941_16_gram27_right.bind (run row19941Orientation.signs 10 0x40b1b073215365b253b170b1b671b341b731b031) = box19941_16_gram33_run0 :=
  box19941_16_gram33_run0_eq

private def box19941_16_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram33_run0 0 0 4 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram33_left : Option (Grid 12) := box19941_16_gram33_leftRows.map Grid.ofRows
private theorem box19941_16_gram33_left_eq : splitChild? row19941Orientation.signs box19941_16_gram33_run0 0 0 4 11 (33774600269926) false = box19941_16_gram33_left := by decide +kernel

private def box19941_16_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram33_run0 0 0 4 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram33_right : Option (Grid 12) := box19941_16_gram33_rightRows.map Grid.ofRows
private theorem box19941_16_gram33_right_eq : splitChild? row19941Orientation.signs box19941_16_gram33_run0 0 0 4 11 (33774600269926) true = box19941_16_gram33_right := by decide +kernel

private def box19941_16_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram33_left.bind (run row19941Orientation.signs 32 0x80949062605250b1923184b093b860b491848173b073b34184b064b0b9409062605250b140b1b671437192319031612074ba60b4918487b381b37183b073b652b251b34184b064b043b021303210))).map Grid.toRows)
private def box19941_16_gram34_run0 : Option (Grid 12) := box19941_16_gram34_run0Rows.map Grid.ofRows
private theorem box19941_16_gram34_run0_eq : (box19941_16_gram33_left.bind (run row19941Orientation.signs 32 0x80949062605250b1923184b093b860b491848173b073b34184b064b0b9409062605250b140b1b671437192319031612074ba60b4918487b381b37183b073b652b251b34184b064b043b021303210)) = box19941_16_gram34_run0 := by decide +kernel

private def box19941_16_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram34_run0.bind (run row19941Orientation.signs 7 0x80949062605250b1923184b093b8))).map Grid.toRows)
private def box19941_16_gram34_run32 : Option (Grid 12) := box19941_16_gram34_run32Rows.map Grid.ofRows
private theorem box19941_16_gram34_run32_eq : (box19941_16_gram34_run0.bind (run row19941Orientation.signs 7 0x80949062605250b1923184b093b8)) = box19941_16_gram34_run32 := by decide +kernel

private theorem box19941_16_gram34_run : box19941_16_gram33_left.bind (run row19941Orientation.signs 39 0x80949062605250b1923184b093b860b491848173b073b34184b064b0b9409062605250b140b1b671437192319031612074ba60b4918487b381b37183b073b652b251b34184b064b043b021303210) = box19941_16_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x80949062605250b1923184b093b860b491848173b073b34184b064b0b9409062605250b140b1b671437192319031612074ba60b4918487b381b37183b073b652b251b34184b064b043b021303210 box19941_16_gram34_run0_eq (box19941_16_gram34_run32_eq)

def box19941_16_gram34 : Tree 12 := .close 39 0x80949062605250b1923184b093b860b491848173b073b34184b064b0b9409062605250b140b1b671437192319031612074ba60b4918487b381b37183b073b652b251b34184b064b043b021303210
private theorem box19941_16_gram34_checked : box19941_16_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram34_run (by decide +kernel)

private def box19941_16_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram33_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b140b1b980b940b26560b4918490848173b07390626052653250b140b1b671b3419231903184b064b043b06320612060b4918487b381b3b07340b1b251b34184b064b043b021303210))).map Grid.toRows)
private def box19941_16_gram35_run0 : Option (Grid 12) := box19941_16_gram35_run0Rows.map Grid.ofRows
private theorem box19941_16_gram35_run0_eq : (box19941_16_gram33_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b140b1b980b940b26560b4918490848173b07390626052653250b140b1b671b3419231903184b064b043b06320612060b4918487b381b3b07340b1b251b34184b064b043b021303210)) = box19941_16_gram35_run0 := by decide +kernel

private def box19941_16_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram35_run0.bind (run row19941Orientation.signs 9 0x80949062605292b150b140b1b980b940b265))).map Grid.toRows)
private def box19941_16_gram35_run32 : Option (Grid 12) := box19941_16_gram35_run32Rows.map Grid.ofRows
private theorem box19941_16_gram35_run32_eq : (box19941_16_gram35_run0.bind (run row19941Orientation.signs 9 0x80949062605292b150b140b1b980b940b265)) = box19941_16_gram35_run32 := by decide +kernel

private theorem box19941_16_gram35_run : box19941_16_gram33_right.bind (run row19941Orientation.signs 41 0x80949062605292b150b140b1b980b940b26560b4918490848173b07390626052653250b140b1b671b3419231903184b064b043b06320612060b4918487b381b3b07340b1b251b34184b064b043b021303210) = box19941_16_gram35_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x80949062605292b150b140b1b980b940b26560b4918490848173b07390626052653250b140b1b671b3419231903184b064b043b06320612060b4918487b381b3b07340b1b251b34184b064b043b021303210 box19941_16_gram35_run0_eq (box19941_16_gram35_run32_eq)

def box19941_16_gram35 : Tree 12 := .close 41 0x80949062605292b150b140b1b980b940b26560b4918490848173b07390626052653250b140b1b671b3419231903184b064b043b06320612060b4918487b381b3b07340b1b251b34184b064b043b021303210
private theorem box19941_16_gram35_checked : box19941_16_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram35_run (by decide +kernel)

def box19941_16_gram33 : Tree 12 := .split 10 0x40b1b073215365b253b170b1b671b341b731b031 4 11 (33774600269926) box19941_16_gram34 box19941_16_gram35
private theorem box19941_16_gram33_checked : box19941_16_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram27_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram33_run box19941_16_gram33_left_eq box19941_16_gram33_right_eq box19941_16_gram34_checked box19941_16_gram35_checked

def box19941_16_gram27 : Tree 12 := .split 0 0x0 1 11 (56861732013594) box19941_16_gram28 box19941_16_gram33
private theorem box19941_16_gram27_checked : box19941_16_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram27_run box19941_16_gram27_left_eq box19941_16_gram27_right_eq box19941_16_gram28_checked box19941_16_gram33_checked

private def box19941_16_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram26_right.bind (run row19941Orientation.signs 7 0x61b464b1b6716571703171baa1b4))).map Grid.toRows)
private def box19941_16_gram36_run0 : Option (Grid 12) := box19941_16_gram36_run0Rows.map Grid.ofRows
private theorem box19941_16_gram36_run0_eq : (box19941_16_gram26_right.bind (run row19941Orientation.signs 7 0x61b464b1b6716571703171baa1b4)) = box19941_16_gram36_run0 := by decide +kernel

private theorem box19941_16_gram36_run : box19941_16_gram26_right.bind (run row19941Orientation.signs 7 0x61b464b1b6716571703171baa1b4) = box19941_16_gram36_run0 :=
  box19941_16_gram36_run0_eq

private def box19941_16_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram36_run0 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram36_left : Option (Grid 12) := box19941_16_gram36_leftRows.map Grid.ofRows
private theorem box19941_16_gram36_left_eq : splitChild? row19941Orientation.signs box19941_16_gram36_run0 0 0 1 11 (56861732013594) false = box19941_16_gram36_left := by decide +kernel

private def box19941_16_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram36_run0 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram36_right : Option (Grid 12) := box19941_16_gram36_rightRows.map Grid.ofRows
private theorem box19941_16_gram36_right_eq : splitChild? row19941Orientation.signs box19941_16_gram36_run0 0 0 1 11 (56861732013594) true = box19941_16_gram36_right := by decide +kernel

private def box19941_16_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram36_left.bind (run row19941Orientation.signs 24 0xb1a7a1b4b1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b74174ba71baa1b474b1b731))).map Grid.toRows)
private def box19941_16_gram37_run0 : Option (Grid 12) := box19941_16_gram37_run0Rows.map Grid.ofRows
private theorem box19941_16_gram37_run0_eq : (box19941_16_gram36_left.bind (run row19941Orientation.signs 24 0xb1a7a1b4b1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b74174ba71baa1b474b1b731)) = box19941_16_gram37_run0 := by decide +kernel

private theorem box19941_16_gram37_run : box19941_16_gram36_left.bind (run row19941Orientation.signs 24 0xb1a7a1b4b1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b74174ba71baa1b474b1b731) = box19941_16_gram37_run0 :=
  box19941_16_gram37_run0_eq

def box19941_16_gram37 : Tree 12 := .close 24 0xb1a7a1b4b1a7b7a474b1b74174ba71bab7a474b1b74174bab7a474b1b74174bab7a474b1b74174ba71baa1b474b1b731
private theorem box19941_16_gram37_checked : box19941_16_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram36_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram37_run (by decide +kernel)

private def box19941_16_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram36_right.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4a674b0732153605264b150b140b1b6714371b741b341703121306120321074ba71bab6a7a1b461b460b4b0732153a6b174b164b153b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram38_run0 : Option (Grid 12) := box19941_16_gram38_run0Rows.map Grid.ofRows
private theorem box19941_16_gram38_run0_eq : (box19941_16_gram36_right.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4a674b0732153605264b150b140b1b6714371b741b341703121306120321074ba71bab6a7a1b461b460b4b0732153a6b174b164b153b143b140b1b671b731b031)) = box19941_16_gram38_run0 := by decide +kernel

private def box19941_16_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram38_run0.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4))).map Grid.toRows)
private def box19941_16_gram38_run32 : Option (Grid 12) := box19941_16_gram38_run32Rows.map Grid.ofRows
private theorem box19941_16_gram38_run32_eq : (box19941_16_gram38_run0.bind (run row19941Orientation.signs 32 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4)) = box19941_16_gram38_run32 := by decide +kernel

private def box19941_16_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram38_run32.bind (run row19941Orientation.signs 22 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671))).map Grid.toRows)
private def box19941_16_gram38_run64 : Option (Grid 12) := box19941_16_gram38_run64Rows.map Grid.ofRows
private theorem box19941_16_gram38_run64_eq : (box19941_16_gram38_run32.bind (run row19941Orientation.signs 22 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671)) = box19941_16_gram38_run64 := by decide +kernel

private theorem box19941_16_gram38_run : box19941_16_gram36_right.bind (run row19941Orientation.signs 86 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4a674b0732153605264b150b140b1b6714371b741b341703121306120321074ba71bab6a7a1b461b460b4b0732153a6b174b164b153b143b140b1b671b731b031) = box19941_16_gram38_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4a674b0732153605264b150b140b1b6714371b741b341703121306120321074ba71bab6a7a1b461b460b4b0732153a6b174b164b153b143b140b1b671b731b031 box19941_16_gram38_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4 box19941_16_gram38_run32_eq (box19941_16_gram38_run64_eq))

def box19941_16_gram38 : Tree 12 := .close 86 0x80949062605250b140b192719761726184b02130321061b460b491749764b07321536152653264b140b1b671b741b34163702130321074bab6a761b460b49184a674b073215361526052653250b140b1b6714371b741b34184b064b06370723021306120321074bab6a760b4a674b0732153605264b150b140b1b6714371b741b341703121306120321074ba71bab6a7a1b461b460b4b0732153a6b174b164b153b143b140b1b671b731b031
private theorem box19941_16_gram38_checked : box19941_16_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram36_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram38_run (by decide +kernel)

def box19941_16_gram36 : Tree 12 := .split 7 0x61b464b1b6716571703171baa1b4 1 11 (56861732013594) box19941_16_gram37 box19941_16_gram38
private theorem box19941_16_gram36_checked : box19941_16_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram26_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram36_run box19941_16_gram36_left_eq box19941_16_gram36_right_eq box19941_16_gram37_checked box19941_16_gram38_checked

def box19941_16_gram26 : Tree 12 := .split 6 0xb073708181b3b652b251b731 4 11 (45318166141760) box19941_16_gram27 box19941_16_gram36
private theorem box19941_16_gram26_checked : box19941_16_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram12_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram26_run box19941_16_gram26_left_eq box19941_16_gram26_right_eq box19941_16_gram27_checked box19941_16_gram36_checked

def box19941_16_gram12 : Tree 12 := .split 4 0x7083817393b887b3 1 11 (45318166141760) box19941_16_gram13 box19941_16_gram26
theorem box19941_16_gram12_checked : box19941_16_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram11_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram12_run box19941_16_gram12_left_eq box19941_16_gram12_right_eq box19941_16_gram13_checked box19941_16_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
