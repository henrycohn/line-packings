module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731))).map Grid.toRows)
private def box19941_10_gram20_run0 : Option (Grid 12) := box19941_10_gram20_run0Rows.map Grid.ofRows
private theorem box19941_10_gram20_run0_eq : (box19941_10_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731)) = box19941_10_gram20_run0 := by decide +kernel

private theorem box19941_10_gram20_run : box19941_10_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731) = box19941_10_gram20_run0 :=
  box19941_10_gram20_run0_eq

private def box19941_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram20_run0 0 0 3 11 (-135756195730785) false).map Grid.toRows)
private def box19941_10_gram20_left : Option (Grid 12) := box19941_10_gram20_leftRows.map Grid.ofRows
private theorem box19941_10_gram20_left_eq : splitChild? row19941Orientation.signs box19941_10_gram20_run0 0 0 3 11 (-135756195730785) false = box19941_10_gram20_left := by decide +kernel

private def box19941_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram20_run0 0 0 3 11 (-135756195730785) true).map Grid.toRows)
private def box19941_10_gram20_right : Option (Grid 12) := box19941_10_gram20_rightRows.map Grid.ofRows
private theorem box19941_10_gram20_right_eq : splitChild? row19941Orientation.signs box19941_10_gram20_run0 0 0 3 11 (-135756195730785) true = box19941_10_gram20_right := by decide +kernel

private def box19941_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram20_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031))).map Grid.toRows)
private def box19941_10_gram21_run0 : Option (Grid 12) := box19941_10_gram21_run0Rows.map Grid.ofRows
private theorem box19941_10_gram21_run0_eq : (box19941_10_gram20_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031)) = box19941_10_gram21_run0 := by decide +kernel

private theorem box19941_10_gram21_run : box19941_10_gram20_left.bind (run row19941Orientation.signs 7 0x7083817393b887b3b671b731b031) = box19941_10_gram21_run0 :=
  box19941_10_gram21_run0_eq

private def box19941_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram21_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram21_left : Option (Grid 12) := box19941_10_gram21_leftRows.map Grid.ofRows
private theorem box19941_10_gram21_left_eq : splitChild? row19941Orientation.signs box19941_10_gram21_run0 0 0 4 11 (42338082536305) false = box19941_10_gram21_left := by decide +kernel

private def box19941_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram21_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram21_right : Option (Grid 12) := box19941_10_gram21_rightRows.map Grid.ofRows
private theorem box19941_10_gram21_right_eq : splitChild? row19941Orientation.signs box19941_10_gram21_run0 0 0 4 11 (42338082536305) true = box19941_10_gram21_right := by decide +kernel

private theorem box19941_10_gram22_run : box19941_10_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram21_left

private def box19941_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram21_left 0 0 1 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram22_left : Option (Grid 12) := box19941_10_gram22_leftRows.map Grid.ofRows
private theorem box19941_10_gram22_left_eq : splitChild? row19941Orientation.signs box19941_10_gram21_left 0 0 1 11 (30660818386995) false = box19941_10_gram22_left := by decide +kernel

private def box19941_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram21_left 0 0 1 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram22_right : Option (Grid 12) := box19941_10_gram22_rightRows.map Grid.ofRows
private theorem box19941_10_gram22_right_eq : splitChild? row19941Orientation.signs box19941_10_gram21_left 0 0 1 11 (30660818386995) true = box19941_10_gram22_right := by decide +kernel

private def box19941_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram22_left.bind (run row19941Orientation.signs 10 0xb67181b061b0431054b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_10_gram23_run0 : Option (Grid 12) := box19941_10_gram23_run0Rows.map Grid.ofRows
private theorem box19941_10_gram23_run0_eq : (box19941_10_gram22_left.bind (run row19941Orientation.signs 10 0xb67181b061b0431054b142b140b1b671b731b031)) = box19941_10_gram23_run0 := by decide +kernel

private theorem box19941_10_gram23_run : box19941_10_gram22_left.bind (run row19941Orientation.signs 10 0xb67181b061b0431054b142b140b1b671b731b031) = box19941_10_gram23_run0 :=
  box19941_10_gram23_run0_eq

private def box19941_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram23_run0 0 0 3 11 (-147433459880095) false).map Grid.toRows)
private def box19941_10_gram23_left : Option (Grid 12) := box19941_10_gram23_leftRows.map Grid.ofRows
private theorem box19941_10_gram23_left_eq : splitChild? row19941Orientation.signs box19941_10_gram23_run0 0 0 3 11 (-147433459880095) false = box19941_10_gram23_left := by decide +kernel

private def box19941_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram23_run0 0 0 3 11 (-147433459880095) true).map Grid.toRows)
private def box19941_10_gram23_right : Option (Grid 12) := box19941_10_gram23_rightRows.map Grid.ofRows
private theorem box19941_10_gram23_right_eq : splitChild? row19941Orientation.signs box19941_10_gram23_run0 0 0 3 11 (-147433459880095) true = box19941_10_gram23_right := by decide +kernel

private def box19941_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram23_left.bind (run row19941Orientation.signs 20 0x8094906260b1903184b061b491849243803184b064b061b093b881b3425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_10_gram24_run0 : Option (Grid 12) := box19941_10_gram24_run0Rows.map Grid.ofRows
private theorem box19941_10_gram24_run0_eq : (box19941_10_gram23_left.bind (run row19941Orientation.signs 20 0x8094906260b1903184b061b491849243803184b064b061b093b881b3425343b140b1b671b731b031)) = box19941_10_gram24_run0 := by decide +kernel

private theorem box19941_10_gram24_run : box19941_10_gram23_left.bind (run row19941Orientation.signs 20 0x8094906260b1903184b061b491849243803184b064b061b093b881b3425343b140b1b671b731b031) = box19941_10_gram24_run0 :=
  box19941_10_gram24_run0_eq

def box19941_10_gram24 : Tree 12 := .close 20 0x8094906260b1903184b061b491849243803184b064b061b093b881b3425343b140b1b671b731b031
private theorem box19941_10_gram24_checked : box19941_10_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram24_run (by decide +kernel)

private def box19941_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram23_right.bind (run row19941Orientation.signs 17 0x4093904390626032324093b8429663949083b943924364b093b84253b94343b1b031))).map Grid.toRows)
private def box19941_10_gram25_run0 : Option (Grid 12) := box19941_10_gram25_run0Rows.map Grid.ofRows
private theorem box19941_10_gram25_run0_eq : (box19941_10_gram23_right.bind (run row19941Orientation.signs 17 0x4093904390626032324093b8429663949083b943924364b093b84253b94343b1b031)) = box19941_10_gram25_run0 := by decide +kernel

private theorem box19941_10_gram25_run : box19941_10_gram23_right.bind (run row19941Orientation.signs 17 0x4093904390626032324093b8429663949083b943924364b093b84253b94343b1b031) = box19941_10_gram25_run0 :=
  box19941_10_gram25_run0_eq

def box19941_10_gram25 : Tree 12 := .close 17 0x4093904390626032324093b8429663949083b943924364b093b84253b94343b1b031
private theorem box19941_10_gram25_checked : box19941_10_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram25_run (by decide +kernel)

def box19941_10_gram23 : Tree 12 := .split 10 0xb67181b061b0431054b142b140b1b671b731b031 3 11 (-147433459880095) box19941_10_gram24 box19941_10_gram25
private theorem box19941_10_gram23_checked : box19941_10_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram23_run box19941_10_gram23_left_eq box19941_10_gram23_right_eq box19941_10_gram24_checked box19941_10_gram25_checked

private def box19941_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram22_right.bind (run row19941Orientation.signs 9 0x431040b1b07370b1b07370b1b07354b1b051))).map Grid.toRows)
private def box19941_10_gram26_run0 : Option (Grid 12) := box19941_10_gram26_run0Rows.map Grid.ofRows
private theorem box19941_10_gram26_run0_eq : (box19941_10_gram22_right.bind (run row19941Orientation.signs 9 0x431040b1b07370b1b07370b1b07354b1b051)) = box19941_10_gram26_run0 := by decide +kernel

private theorem box19941_10_gram26_run : box19941_10_gram22_right.bind (run row19941Orientation.signs 9 0x431040b1b07370b1b07370b1b07354b1b051) = box19941_10_gram26_run0 :=
  box19941_10_gram26_run0_eq

private def box19941_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram26_run0 0 0 3 11 (-147433459880095) false).map Grid.toRows)
private def box19941_10_gram26_left : Option (Grid 12) := box19941_10_gram26_leftRows.map Grid.ofRows
private theorem box19941_10_gram26_left_eq : splitChild? row19941Orientation.signs box19941_10_gram26_run0 0 0 3 11 (-147433459880095) false = box19941_10_gram26_left := by decide +kernel

private def box19941_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram26_run0 0 0 3 11 (-147433459880095) true).map Grid.toRows)
private def box19941_10_gram26_right : Option (Grid 12) := box19941_10_gram26_rightRows.map Grid.ofRows
private theorem box19941_10_gram26_right_eq : splitChild? row19941Orientation.signs box19941_10_gram26_run0 0 0 3 11 (-147433459880095) true = box19941_10_gram26_right := by decide +kernel

private def box19941_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram26_left.bind (run row19941Orientation.signs 13 0xb67190319184817340b184b093b887b381b3b07370b1b731b031))).map Grid.toRows)
private def box19941_10_gram27_run0 : Option (Grid 12) := box19941_10_gram27_run0Rows.map Grid.ofRows
private theorem box19941_10_gram27_run0_eq : (box19941_10_gram26_left.bind (run row19941Orientation.signs 13 0xb67190319184817340b184b093b887b381b3b07370b1b731b031)) = box19941_10_gram27_run0 := by decide +kernel

private theorem box19941_10_gram27_run : box19941_10_gram26_left.bind (run row19941Orientation.signs 13 0xb67190319184817340b184b093b887b381b3b07370b1b731b031) = box19941_10_gram27_run0 :=
  box19941_10_gram27_run0_eq

private def box19941_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram27_run0 0 0 4 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram27_left : Option (Grid 12) := box19941_10_gram27_leftRows.map Grid.ofRows
private theorem box19941_10_gram27_left_eq : splitChild? row19941Orientation.signs box19941_10_gram27_run0 0 0 4 11 (30660818386995) false = box19941_10_gram27_left := by decide +kernel

private def box19941_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram27_run0 0 0 4 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram27_right : Option (Grid 12) := box19941_10_gram27_rightRows.map Grid.ofRows
private theorem box19941_10_gram27_right_eq : splitChild? row19941Orientation.signs box19941_10_gram27_run0 0 0 4 11 (30660818386995) true = box19941_10_gram27_right := by decide +kernel

private def box19941_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram27_left.bind (run row19941Orientation.signs 14 0x93414390913093b890848490b94090849062923160b4918443b184b0))).map Grid.toRows)
private def box19941_10_gram28_run0 : Option (Grid 12) := box19941_10_gram28_run0Rows.map Grid.ofRows
private theorem box19941_10_gram28_run0_eq : (box19941_10_gram27_left.bind (run row19941Orientation.signs 14 0x93414390913093b890848490b94090849062923160b4918443b184b0)) = box19941_10_gram28_run0 := by decide +kernel

private theorem box19941_10_gram28_run : box19941_10_gram27_left.bind (run row19941Orientation.signs 14 0x93414390913093b890848490b94090849062923160b4918443b184b0) = box19941_10_gram28_run0 :=
  box19941_10_gram28_run0_eq

def box19941_10_gram28 : Tree 12 := .close 14 0x93414390913093b890848490b94090849062923160b4918443b184b0
private theorem box19941_10_gram28_checked : box19941_10_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram28_run (by decide +kernel)

private def box19941_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram27_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0))).map Grid.toRows)
private def box19941_10_gram29_run0 : Option (Grid 12) := box19941_10_gram29_run0Rows.map Grid.ofRows
private theorem box19941_10_gram29_run0_eq : (box19941_10_gram27_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0)) = box19941_10_gram29_run0 := by decide +kernel

private theorem box19941_10_gram29_run : box19941_10_gram27_right.bind (run row19941Orientation.signs 10 0x80949062923193b8b9409062923160b4918484b0) = box19941_10_gram29_run0 :=
  box19941_10_gram29_run0_eq

def box19941_10_gram29 : Tree 12 := .close 10 0x80949062923193b8b9409062923160b4918484b0
private theorem box19941_10_gram29_checked : box19941_10_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram29_run (by decide +kernel)

def box19941_10_gram27 : Tree 12 := .split 13 0xb67190319184817340b184b093b887b381b3b07370b1b731b031 4 11 (30660818386995) box19941_10_gram28 box19941_10_gram29
private theorem box19941_10_gram27_checked : box19941_10_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram27_run box19941_10_gram27_left_eq box19941_10_gram27_right_eq box19941_10_gram28_checked box19941_10_gram29_checked

private def box19941_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram26_right.bind (run row19941Orientation.signs 28 0x209660949243904390626052653263519231903164b061b093b891844253b9436052653250b184b0652093b850b481b3b94343b140b1b031))).map Grid.toRows)
private def box19941_10_gram30_run0 : Option (Grid 12) := box19941_10_gram30_run0Rows.map Grid.ofRows
private theorem box19941_10_gram30_run0_eq : (box19941_10_gram26_right.bind (run row19941Orientation.signs 28 0x209660949243904390626052653263519231903164b061b093b891844253b9436052653250b184b0652093b850b481b3b94343b140b1b031)) = box19941_10_gram30_run0 := by decide +kernel

private theorem box19941_10_gram30_run : box19941_10_gram26_right.bind (run row19941Orientation.signs 28 0x209660949243904390626052653263519231903164b061b093b891844253b9436052653250b184b0652093b850b481b3b94343b140b1b031) = box19941_10_gram30_run0 :=
  box19941_10_gram30_run0_eq

def box19941_10_gram30 : Tree 12 := .close 28 0x209660949243904390626052653263519231903164b061b093b891844253b9436052653250b184b0652093b850b481b3b94343b140b1b031
private theorem box19941_10_gram30_checked : box19941_10_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram30_run (by decide +kernel)

def box19941_10_gram26 : Tree 12 := .split 9 0x431040b1b07370b1b07370b1b07354b1b051 3 11 (-147433459880095) box19941_10_gram27 box19941_10_gram30
private theorem box19941_10_gram26_checked : box19941_10_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram26_run box19941_10_gram26_left_eq box19941_10_gram26_right_eq box19941_10_gram27_checked box19941_10_gram30_checked

def box19941_10_gram22 : Tree 12 := .split 0 0x0 1 11 (30660818386995) box19941_10_gram23 box19941_10_gram26
private theorem box19941_10_gram22_checked : box19941_10_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram22_run box19941_10_gram22_left_eq box19941_10_gram22_right_eq box19941_10_gram23_checked box19941_10_gram26_checked

private def box19941_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram21_right.bind (run row19941Orientation.signs 31 0x6152653263756153653263756532637565326375653285b163758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a474baa5b4a1b474b154b1))).map Grid.toRows)
private def box19941_10_gram31_run0 : Option (Grid 12) := box19941_10_gram31_run0Rows.map Grid.ofRows
private theorem box19941_10_gram31_run0_eq : (box19941_10_gram21_right.bind (run row19941Orientation.signs 31 0x6152653263756153653263756532637565326375653285b163758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a474baa5b4a1b474b154b1)) = box19941_10_gram31_run0 := by decide +kernel

private theorem box19941_10_gram31_run : box19941_10_gram21_right.bind (run row19941Orientation.signs 31 0x6152653263756153653263756532637565326375653285b163758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a474baa5b4a1b474b154b1) = box19941_10_gram31_run0 :=
  box19941_10_gram31_run0_eq

private def box19941_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram31_run0 0 0 4 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram31_left : Option (Grid 12) := box19941_10_gram31_leftRows.map Grid.ofRows
private theorem box19941_10_gram31_left_eq : splitChild? row19941Orientation.signs box19941_10_gram31_run0 0 0 4 11 (54015346685615) false = box19941_10_gram31_left := by decide +kernel

private def box19941_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram31_run0 0 0 4 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram31_right : Option (Grid 12) := box19941_10_gram31_rightRows.map Grid.ofRows
private theorem box19941_10_gram31_right_eq : splitChild? row19941Orientation.signs box19941_10_gram31_run0 0 0 4 11 (54015346685615) true = box19941_10_gram31_right := by decide +kernel

private def box19941_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram31_left.bind (run row19941Orientation.signs 25 0x649884968675869487b3653264b1b7a1b67184b075ba649885b7849686756375a1b471b4b7a4869474b164b140b1b67184b0))).map Grid.toRows)
private def box19941_10_gram32_run0 : Option (Grid 12) := box19941_10_gram32_run0Rows.map Grid.ofRows
private theorem box19941_10_gram32_run0_eq : (box19941_10_gram31_left.bind (run row19941Orientation.signs 25 0x649884968675869487b3653264b1b7a1b67184b075ba649885b7849686756375a1b471b4b7a4869474b164b140b1b67184b0)) = box19941_10_gram32_run0 := by decide +kernel

private theorem box19941_10_gram32_run : box19941_10_gram31_left.bind (run row19941Orientation.signs 25 0x649884968675869487b3653264b1b7a1b67184b075ba649885b7849686756375a1b471b4b7a4869474b164b140b1b67184b0) = box19941_10_gram32_run0 :=
  box19941_10_gram32_run0_eq

def box19941_10_gram32 : Tree 12 := .close 25 0x649884968675869487b3653264b1b7a1b67184b075ba649885b7849686756375a1b471b4b7a4869474b164b140b1b67184b0
private theorem box19941_10_gram32_checked : box19941_10_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram32_run (by decide +kernel)

private def box19941_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_10_gram33_run0 : Option (Grid 12) := box19941_10_gram33_run0Rows.map Grid.ofRows
private theorem box19941_10_gram33_run0_eq : (box19941_10_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4)) = box19941_10_gram33_run0 := by decide +kernel

private theorem box19941_10_gram33_run : box19941_10_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4) = box19941_10_gram33_run0 :=
  box19941_10_gram33_run0_eq

def box19941_10_gram33 : Tree 12 := .close 6 0xb174b17374b1b7a174baa1b4
private theorem box19941_10_gram33_checked : box19941_10_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram33_run (by decide +kernel)

def box19941_10_gram31 : Tree 12 := .split 31 0x6152653263756153653263756532637565326375653285b163758173653240b1657161b075ba87b3b07370b1b7a1b7a474b1b7a474baa5b4a1b474b154b1 4 11 (54015346685615) box19941_10_gram32 box19941_10_gram33
private theorem box19941_10_gram31_checked : box19941_10_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram31_run box19941_10_gram31_left_eq box19941_10_gram31_right_eq box19941_10_gram32_checked box19941_10_gram33_checked

def box19941_10_gram21 : Tree 12 := .split 7 0x7083817393b887b3b671b731b031 4 11 (42338082536305) box19941_10_gram22 box19941_10_gram31
private theorem box19941_10_gram21_checked : box19941_10_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram21_run box19941_10_gram21_left_eq box19941_10_gram21_right_eq box19941_10_gram22_checked box19941_10_gram31_checked

private def box19941_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram20_right.bind (run row19941Orientation.signs 5 0x81b0b052b21040b1b031))).map Grid.toRows)
private def box19941_10_gram34_run0 : Option (Grid 12) := box19941_10_gram34_run0Rows.map Grid.ofRows
private theorem box19941_10_gram34_run0_eq : (box19941_10_gram20_right.bind (run row19941Orientation.signs 5 0x81b0b052b21040b1b031)) = box19941_10_gram34_run0 := by decide +kernel

private theorem box19941_10_gram34_run : box19941_10_gram20_right.bind (run row19941Orientation.signs 5 0x81b0b052b21040b1b031) = box19941_10_gram34_run0 :=
  box19941_10_gram34_run0_eq

private def box19941_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram34_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram34_left : Option (Grid 12) := box19941_10_gram34_leftRows.map Grid.ofRows
private theorem box19941_10_gram34_left_eq : splitChild? row19941Orientation.signs box19941_10_gram34_run0 0 0 4 11 (42338082536305) false = box19941_10_gram34_left := by decide +kernel

private def box19941_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram34_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram34_right : Option (Grid 12) := box19941_10_gram34_rightRows.map Grid.ofRows
private theorem box19941_10_gram34_right_eq : splitChild? row19941Orientation.signs box19941_10_gram34_run0 0 0 4 11 (42338082536305) true = box19941_10_gram34_right := by decide +kernel

private def box19941_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram34_left.bind (run row19941Orientation.signs 3 0x543154b143b1))).map Grid.toRows)
private def box19941_10_gram35_run0 : Option (Grid 12) := box19941_10_gram35_run0Rows.map Grid.ofRows
private theorem box19941_10_gram35_run0_eq : (box19941_10_gram34_left.bind (run row19941Orientation.signs 3 0x543154b143b1)) = box19941_10_gram35_run0 := by decide +kernel

private theorem box19941_10_gram35_run : box19941_10_gram34_left.bind (run row19941Orientation.signs 3 0x543154b143b1) = box19941_10_gram35_run0 :=
  box19941_10_gram35_run0_eq

private def box19941_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram35_run0 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram35_left : Option (Grid 12) := box19941_10_gram35_leftRows.map Grid.ofRows
private theorem box19941_10_gram35_left_eq : splitChild? row19941Orientation.signs box19941_10_gram35_run0 0 0 3 11 (-124078931581475) false = box19941_10_gram35_left := by decide +kernel

private def box19941_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram35_run0 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram35_right : Option (Grid 12) := box19941_10_gram35_rightRows.map Grid.ofRows
private theorem box19941_10_gram35_right_eq : splitChild? row19941Orientation.signs box19941_10_gram35_run0 0 0 3 11 (-124078931581475) true = box19941_10_gram35_right := by decide +kernel

private def box19941_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram35_left.bind (run row19941Orientation.signs 32 0x904390626052502143902130321093b821b4609442939253b943954390439062953293b89083b9439543924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_10_gram36_run0 : Option (Grid 12) := box19941_10_gram36_run0Rows.map Grid.ofRows
private theorem box19941_10_gram36_run0_eq : (box19941_10_gram35_left.bind (run row19941Orientation.signs 32 0x904390626052502143902130321093b821b4609442939253b943954390439062953293b89083b9439543924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031)) = box19941_10_gram36_run0 := by decide +kernel

private def box19941_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram36_run0.bind (run row19941Orientation.signs 3 0x904390626052))).map Grid.toRows)
private def box19941_10_gram36_run32 : Option (Grid 12) := box19941_10_gram36_run32Rows.map Grid.ofRows
private theorem box19941_10_gram36_run32_eq : (box19941_10_gram36_run0.bind (run row19941Orientation.signs 3 0x904390626052)) = box19941_10_gram36_run32 := by decide +kernel

private theorem box19941_10_gram36_run : box19941_10_gram35_left.bind (run row19941Orientation.signs 35 0x904390626052502143902130321093b821b4609442939253b943954390439062953293b89083b9439543924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031) = box19941_10_gram36_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x904390626052502143902130321093b821b4609442939253b943954390439062953293b89083b9439543924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031 box19941_10_gram36_run0_eq (box19941_10_gram36_run32_eq)

def box19941_10_gram36 : Tree 12 := .close 35 0x904390626052502143902130321093b821b4609442939253b943954390439062953293b89083b9439543924393b8b94393b8b94342b164b093b8425343b140b1b671b731b031
private theorem box19941_10_gram36_checked : box19941_10_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram36_run (by decide +kernel)

private def box19941_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram35_right.bind (run row19941Orientation.signs 9 0x6320612050b2b052605250b4b253b210b031))).map Grid.toRows)
private def box19941_10_gram37_run0 : Option (Grid 12) := box19941_10_gram37_run0Rows.map Grid.ofRows
private theorem box19941_10_gram37_run0_eq : (box19941_10_gram35_right.bind (run row19941Orientation.signs 9 0x6320612050b2b052605250b4b253b210b031)) = box19941_10_gram37_run0 := by decide +kernel

private theorem box19941_10_gram37_run : box19941_10_gram35_right.bind (run row19941Orientation.signs 9 0x6320612050b2b052605250b4b253b210b031) = box19941_10_gram37_run0 :=
  box19941_10_gram37_run0_eq

private def box19941_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram37_run0 0 0 1 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram37_left : Option (Grid 12) := box19941_10_gram37_leftRows.map Grid.ofRows
private theorem box19941_10_gram37_left_eq : splitChild? row19941Orientation.signs box19941_10_gram37_run0 0 0 1 11 (30660818386995) false = box19941_10_gram37_left := by decide +kernel

private def box19941_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram37_run0 0 0 1 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram37_right : Option (Grid 12) := box19941_10_gram37_rightRows.map Grid.ofRows
private theorem box19941_10_gram37_right_eq : splitChild? row19941Orientation.signs box19941_10_gram37_run0 0 0 1 11 (30660818386995) true = box19941_10_gram37_right := by decide +kernel

private def box19941_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram37_left.bind (run row19941Orientation.signs 32 0x642064988496429686956085869485b395439243536286526052653285b163b1325195415431823180315321502164b042b061b021b0321093b884b381b3b2532153b943b6526052653254b153b143b140b1b671b731b03121b0))).map Grid.toRows)
private def box19941_10_gram38_run0 : Option (Grid 12) := box19941_10_gram38_run0Rows.map Grid.ofRows
private theorem box19941_10_gram38_run0_eq : (box19941_10_gram37_left.bind (run row19941Orientation.signs 32 0x642064988496429686956085869485b395439243536286526052653285b163b1325195415431823180315321502164b042b061b021b0321093b884b381b3b2532153b943b6526052653254b153b143b140b1b671b731b03121b0)) = box19941_10_gram38_run0 := by decide +kernel

private def box19941_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram38_run0.bind (run row19941Orientation.signs 13 0x642064988496429686956085869485b395439243536286526052))).map Grid.toRows)
private def box19941_10_gram38_run32 : Option (Grid 12) := box19941_10_gram38_run32Rows.map Grid.ofRows
private theorem box19941_10_gram38_run32_eq : (box19941_10_gram38_run0.bind (run row19941Orientation.signs 13 0x642064988496429686956085869485b395439243536286526052)) = box19941_10_gram38_run32 := by decide +kernel

private theorem box19941_10_gram38_run : box19941_10_gram37_left.bind (run row19941Orientation.signs 45 0x642064988496429686956085869485b395439243536286526052653285b163b1325195415431823180315321502164b042b061b021b0321093b884b381b3b2532153b943b6526052653254b153b143b140b1b671b731b03121b0) = box19941_10_gram38_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x642064988496429686956085869485b395439243536286526052653285b163b1325195415431823180315321502164b042b061b021b0321093b884b381b3b2532153b943b6526052653254b153b143b140b1b671b731b03121b0 box19941_10_gram38_run0_eq (box19941_10_gram38_run32_eq)

def box19941_10_gram38 : Tree 12 := .close 45 0x642064988496429686956085869485b395439243536286526052653285b163b1325195415431823180315321502164b042b061b021b0321093b884b381b3b2532153b943b6526052653254b153b143b140b1b671b731b03121b0
private theorem box19941_10_gram38_checked : box19941_10_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram38_run (by decide +kernel)

private def box19941_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram37_right.bind (run row19941Orientation.signs 3 0xb45354b153b1))).map Grid.toRows)
private def box19941_10_gram39_run0 : Option (Grid 12) := box19941_10_gram39_run0Rows.map Grid.ofRows
private theorem box19941_10_gram39_run0_eq : (box19941_10_gram37_right.bind (run row19941Orientation.signs 3 0xb45354b153b1)) = box19941_10_gram39_run0 := by decide +kernel

private theorem box19941_10_gram39_run : box19941_10_gram37_right.bind (run row19941Orientation.signs 3 0xb45354b153b1) = box19941_10_gram39_run0 :=
  box19941_10_gram39_run0_eq

def box19941_10_gram39 : Tree 12 := .close 3 0xb45354b153b1
private theorem box19941_10_gram39_checked : box19941_10_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram39_run (by decide +kernel)

def box19941_10_gram37 : Tree 12 := .split 9 0x6320612050b2b052605250b4b253b210b031 1 11 (30660818386995) box19941_10_gram38 box19941_10_gram39
private theorem box19941_10_gram37_checked : box19941_10_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram37_run box19941_10_gram37_left_eq box19941_10_gram37_right_eq box19941_10_gram38_checked box19941_10_gram39_checked

def box19941_10_gram35 : Tree 12 := .split 3 0x543154b143b1 3 11 (-124078931581475) box19941_10_gram36 box19941_10_gram37
private theorem box19941_10_gram35_checked : box19941_10_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram35_run box19941_10_gram35_left_eq box19941_10_gram35_right_eq box19941_10_gram36_checked box19941_10_gram37_checked

private theorem box19941_10_gram40_run : box19941_10_gram34_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram34_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram34_right

private def box19941_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram34_right 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram40_left : Option (Grid 12) := box19941_10_gram40_leftRows.map Grid.ofRows
private theorem box19941_10_gram40_left_eq : splitChild? row19941Orientation.signs box19941_10_gram34_right 0 0 3 11 (-124078931581475) false = box19941_10_gram40_left := by decide +kernel

private def box19941_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram34_right 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram40_right : Option (Grid 12) := box19941_10_gram40_rightRows.map Grid.ofRows
private theorem box19941_10_gram40_right_eq : splitChild? row19941Orientation.signs box19941_10_gram34_right 0 0 3 11 (-124078931581475) true = box19941_10_gram40_right := by decide +kernel

private def box19941_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram40_left.bind (run row19941Orientation.signs 12 0xb7a474b1b7a474b1b7a474b1b7a474ba81b374b1b73143b0))).map Grid.toRows)
private def box19941_10_gram41_run0 : Option (Grid 12) := box19941_10_gram41_run0Rows.map Grid.ofRows
private theorem box19941_10_gram41_run0_eq : (box19941_10_gram40_left.bind (run row19941Orientation.signs 12 0xb7a474b1b7a474b1b7a474b1b7a474ba81b374b1b73143b0)) = box19941_10_gram41_run0 := by decide +kernel

private theorem box19941_10_gram41_run : box19941_10_gram40_left.bind (run row19941Orientation.signs 12 0xb7a474b1b7a474b1b7a474b1b7a474ba81b374b1b73143b0) = box19941_10_gram41_run0 :=
  box19941_10_gram41_run0_eq

private def box19941_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram41_run0 0 0 4 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram41_left : Option (Grid 12) := box19941_10_gram41_leftRows.map Grid.ofRows
private theorem box19941_10_gram41_left_eq : splitChild? row19941Orientation.signs box19941_10_gram41_run0 0 0 4 11 (54015346685615) false = box19941_10_gram41_left := by decide +kernel

private def box19941_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram41_run0 0 0 4 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram41_right : Option (Grid 12) := box19941_10_gram41_rightRows.map Grid.ofRows
private theorem box19941_10_gram41_right_eq : splitChild? row19941Orientation.signs box19941_10_gram41_run0 0 0 4 11 (54015346685615) true = box19941_10_gram41_right := by decide +kernel

private def box19941_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram41_left.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653263756532637560526532637550b4b073653270b1b7a165716320612075baa5b471b36052b7a1a1b450b454b140b1))).map Grid.toRows)
private def box19941_10_gram42_run0 : Option (Grid 12) := box19941_10_gram42_run0Rows.map Grid.ofRows
private theorem box19941_10_gram42_run0_eq : (box19941_10_gram41_left.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653263756532637560526532637550b4b073653270b1b7a165716320612075baa5b471b36052b7a1a1b450b454b140b1)) = box19941_10_gram42_run0 := by decide +kernel

private def box19941_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram42_run0.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_10_gram42_run32 : Option (Grid 12) := box19941_10_gram42_run32Rows.map Grid.ofRows
private theorem box19941_10_gram42_run32_eq : (box19941_10_gram42_run0.bind (run row19941Orientation.signs 1 0x6375)) = box19941_10_gram42_run32 := by decide +kernel

private theorem box19941_10_gram42_run : box19941_10_gram41_left.bind (run row19941Orientation.signs 33 0x637565326375653263756532637565326375653263756532637560526532637550b4b073653270b1b7a165716320612075baa5b471b36052b7a1a1b450b454b140b1) = box19941_10_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x637565326375653263756532637565326375653263756532637560526532637550b4b073653270b1b7a165716320612075baa5b471b36052b7a1a1b450b454b140b1 box19941_10_gram42_run0_eq (box19941_10_gram42_run32_eq)

private def box19941_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram42_run32 0 0 1 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram42_left : Option (Grid 12) := box19941_10_gram42_leftRows.map Grid.ofRows
private theorem box19941_10_gram42_left_eq : splitChild? row19941Orientation.signs box19941_10_gram42_run32 0 0 1 11 (30660818386995) false = box19941_10_gram42_left := by decide +kernel

private def box19941_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram42_run32 0 0 1 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram42_right : Option (Grid 12) := box19941_10_gram42_rightRows.map Grid.ofRows
private theorem box19941_10_gram42_right_eq : splitChild? row19941Orientation.signs box19941_10_gram42_run32 0 0 1 11 (30660818386995) true = box19941_10_gram42_right := by decide +kernel

private def box19941_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram42_left.bind (run row19941Orientation.signs 32 0x80768765869487b36453604360b26052653263b170b1b7a1b671854153418031b64086403240b21064988675a1b450b4869487b384b381b371b364534253b6526152653285b154b143b140b1b731b031))).map Grid.toRows)
private def box19941_10_gram43_run0 : Option (Grid 12) := box19941_10_gram43_run0Rows.map Grid.ofRows
private theorem box19941_10_gram43_run0_eq : (box19941_10_gram42_left.bind (run row19941Orientation.signs 32 0x80768765869487b36453604360b26052653263b170b1b7a1b671854153418031b64086403240b21064988675a1b450b4869487b384b381b371b364534253b6526152653285b154b143b140b1b731b031)) = box19941_10_gram43_run0 := by decide +kernel

private def box19941_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram43_run0.bind (run row19941Orientation.signs 8 0x80768765869487b36453604360b26052))).map Grid.toRows)
private def box19941_10_gram43_run32 : Option (Grid 12) := box19941_10_gram43_run32Rows.map Grid.ofRows
private theorem box19941_10_gram43_run32_eq : (box19941_10_gram43_run0.bind (run row19941Orientation.signs 8 0x80768765869487b36453604360b26052)) = box19941_10_gram43_run32 := by decide +kernel

private theorem box19941_10_gram43_run : box19941_10_gram42_left.bind (run row19941Orientation.signs 40 0x80768765869487b36453604360b26052653263b170b1b7a1b671854153418031b64086403240b21064988675a1b450b4869487b384b381b371b364534253b6526152653285b154b143b140b1b731b031) = box19941_10_gram43_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x80768765869487b36453604360b26052653263b170b1b7a1b671854153418031b64086403240b21064988675a1b450b4869487b384b381b371b364534253b6526152653285b154b143b140b1b731b031 box19941_10_gram43_run0_eq (box19941_10_gram43_run32_eq)

def box19941_10_gram43 : Tree 12 := .close 40 0x80768765869487b36453604360b26052653263b170b1b7a1b671854153418031b64086403240b21064988675a1b450b4869487b384b381b371b364534253b6526152653285b154b143b140b1b731b031
private theorem box19941_10_gram43_checked : box19941_10_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram43_run (by decide +kernel)

private def box19941_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram42_right.bind (run row19941Orientation.signs 15 0x64988496867575b4869487b384b374b36453653285b174b154b143b1b7a1))).map Grid.toRows)
private def box19941_10_gram44_run0 : Option (Grid 12) := box19941_10_gram44_run0Rows.map Grid.ofRows
private theorem box19941_10_gram44_run0_eq : (box19941_10_gram42_right.bind (run row19941Orientation.signs 15 0x64988496867575b4869487b384b374b36453653285b174b154b143b1b7a1)) = box19941_10_gram44_run0 := by decide +kernel

private theorem box19941_10_gram44_run : box19941_10_gram42_right.bind (run row19941Orientation.signs 15 0x64988496867575b4869487b384b374b36453653285b174b154b143b1b7a1) = box19941_10_gram44_run0 :=
  box19941_10_gram44_run0_eq

def box19941_10_gram44 : Tree 12 := .close 15 0x64988496867575b4869487b384b374b36453653285b174b154b143b1b7a1
private theorem box19941_10_gram44_checked : box19941_10_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram44_run (by decide +kernel)

def box19941_10_gram42 : Tree 12 := .split 33 0x637565326375653263756532637565326375653263756532637560526532637550b4b073653270b1b7a165716320612075baa5b471b36052b7a1a1b450b454b140b1 1 11 (30660818386995) box19941_10_gram43 box19941_10_gram44
private theorem box19941_10_gram42_checked : box19941_10_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram42_run box19941_10_gram42_left_eq box19941_10_gram42_right_eq box19941_10_gram43_checked box19941_10_gram44_checked

private def box19941_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram41_right.bind (run row19941Orientation.signs 32 0x649884968675869464536532649884968675637586946453653264988675637565326375653275ba85b763756532b7a1657175ba87b371b3b7a1a5b4a1b484b354b143b1))).map Grid.toRows)
private def box19941_10_gram45_run0 : Option (Grid 12) := box19941_10_gram45_run0Rows.map Grid.ofRows
private theorem box19941_10_gram45_run0_eq : (box19941_10_gram41_right.bind (run row19941Orientation.signs 32 0x649884968675869464536532649884968675637586946453653264988675637565326375653275ba85b763756532b7a1657175ba87b371b3b7a1a5b4a1b484b354b143b1)) = box19941_10_gram45_run0 := by decide +kernel

private def box19941_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram45_run0.bind (run row19941Orientation.signs 2 0x64988496))).map Grid.toRows)
private def box19941_10_gram45_run32 : Option (Grid 12) := box19941_10_gram45_run32Rows.map Grid.ofRows
private theorem box19941_10_gram45_run32_eq : (box19941_10_gram45_run0.bind (run row19941Orientation.signs 2 0x64988496)) = box19941_10_gram45_run32 := by decide +kernel

private theorem box19941_10_gram45_run : box19941_10_gram41_right.bind (run row19941Orientation.signs 34 0x649884968675869464536532649884968675637586946453653264988675637565326375653275ba85b763756532b7a1657175ba87b371b3b7a1a5b4a1b484b354b143b1) = box19941_10_gram45_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x649884968675869464536532649884968675637586946453653264988675637565326375653275ba85b763756532b7a1657175ba87b371b3b7a1a5b4a1b484b354b143b1 box19941_10_gram45_run0_eq (box19941_10_gram45_run32_eq)

def box19941_10_gram45 : Tree 12 := .close 34 0x649884968675869464536532649884968675637586946453653264988675637565326375653275ba85b763756532b7a1657175ba87b371b3b7a1a5b4a1b484b354b143b1
private theorem box19941_10_gram45_checked : box19941_10_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram45_run (by decide +kernel)

def box19941_10_gram41 : Tree 12 := .split 12 0xb7a474b1b7a474b1b7a474b1b7a474ba81b374b1b73143b0 4 11 (54015346685615) box19941_10_gram42 box19941_10_gram45
private theorem box19941_10_gram41_checked : box19941_10_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram41_run box19941_10_gram41_left_eq box19941_10_gram41_right_eq box19941_10_gram42_checked box19941_10_gram45_checked

private def box19941_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram40_right.bind (run row19941Orientation.signs 3 0xb253b210b031))).map Grid.toRows)
private def box19941_10_gram46_run0 : Option (Grid 12) := box19941_10_gram46_run0Rows.map Grid.ofRows
private theorem box19941_10_gram46_run0_eq : (box19941_10_gram40_right.bind (run row19941Orientation.signs 3 0xb253b210b031)) = box19941_10_gram46_run0 := by decide +kernel

private theorem box19941_10_gram46_run : box19941_10_gram40_right.bind (run row19941Orientation.signs 3 0xb253b210b031) = box19941_10_gram46_run0 :=
  box19941_10_gram46_run0_eq

private def box19941_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram46_run0 0 0 4 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram46_left : Option (Grid 12) := box19941_10_gram46_leftRows.map Grid.ofRows
private theorem box19941_10_gram46_left_eq : splitChild? row19941Orientation.signs box19941_10_gram46_run0 0 0 4 11 (54015346685615) false = box19941_10_gram46_left := by decide +kernel

private def box19941_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram46_run0 0 0 4 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram46_right : Option (Grid 12) := box19941_10_gram46_rightRows.map Grid.ofRows
private theorem box19941_10_gram46_right_eq : splitChild? row19941Orientation.signs box19941_10_gram46_run0 0 0 4 11 (54015346685615) true = box19941_10_gram46_right := by decide +kernel

private def box19941_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram46_left.bind (run row19941Orientation.signs 32 0x5362534143909340324093b8639542939083b943954390629532653260326320321093b8b943954392436052653242b021b0632093b850b44253b943605240b150b4938484b354b3b043b05254b143b140b1))).map Grid.toRows)
private def box19941_10_gram47_run0 : Option (Grid 12) := box19941_10_gram47_run0Rows.map Grid.ofRows
private theorem box19941_10_gram47_run0_eq : (box19941_10_gram46_left.bind (run row19941Orientation.signs 32 0x5362534143909340324093b8639542939083b943954390629532653260326320321093b8b943954392436052653242b021b0632093b850b44253b943605240b150b4938484b354b3b043b05254b143b140b1)) = box19941_10_gram47_run0 := by decide +kernel

private def box19941_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram47_run0.bind (run row19941Orientation.signs 9 0x5362534143909340324093b8639542939083))).map Grid.toRows)
private def box19941_10_gram47_run32 : Option (Grid 12) := box19941_10_gram47_run32Rows.map Grid.ofRows
private theorem box19941_10_gram47_run32_eq : (box19941_10_gram47_run0.bind (run row19941Orientation.signs 9 0x5362534143909340324093b8639542939083)) = box19941_10_gram47_run32 := by decide +kernel

private theorem box19941_10_gram47_run : box19941_10_gram46_left.bind (run row19941Orientation.signs 41 0x5362534143909340324093b8639542939083b943954390629532653260326320321093b8b943954392436052653242b021b0632093b850b44253b943605240b150b4938484b354b3b043b05254b143b140b1) = box19941_10_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x5362534143909340324093b8639542939083b943954390629532653260326320321093b8b943954392436052653242b021b0632093b850b44253b943605240b150b4938484b354b3b043b05254b143b140b1 box19941_10_gram47_run0_eq (box19941_10_gram47_run32_eq)

def box19941_10_gram47 : Tree 12 := .close 41 0x5362534143909340324093b8639542939083b943954390629532653260326320321093b8b943954392436052653242b021b0632093b850b44253b943605240b150b4938484b354b3b043b05254b143b140b1
private theorem box19941_10_gram47_checked : box19941_10_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram47_run (by decide +kernel)

private def box19941_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram46_right.bind (run row19941Orientation.signs 12 0x50b2b073b253b7a1321021b071b3b07370b1b7a1a1b4b052))).map Grid.toRows)
private def box19941_10_gram48_run0 : Option (Grid 12) := box19941_10_gram48_run0Rows.map Grid.ofRows
private theorem box19941_10_gram48_run0_eq : (box19941_10_gram46_right.bind (run row19941Orientation.signs 12 0x50b2b073b253b7a1321021b071b3b07370b1b7a1a1b4b052)) = box19941_10_gram48_run0 := by decide +kernel

private theorem box19941_10_gram48_run : box19941_10_gram46_right.bind (run row19941Orientation.signs 12 0x50b2b073b253b7a1321021b071b3b07370b1b7a1a1b4b052) = box19941_10_gram48_run0 :=
  box19941_10_gram48_run0_eq

private def box19941_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram48_run0 0 0 1 11 (30660818386995) false).map Grid.toRows)
private def box19941_10_gram48_left : Option (Grid 12) := box19941_10_gram48_leftRows.map Grid.ofRows
private theorem box19941_10_gram48_left_eq : splitChild? row19941Orientation.signs box19941_10_gram48_run0 0 0 1 11 (30660818386995) false = box19941_10_gram48_left := by decide +kernel

private def box19941_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram48_run0 0 0 1 11 (30660818386995) true).map Grid.toRows)
private def box19941_10_gram48_right : Option (Grid 12) := box19941_10_gram48_rightRows.map Grid.ofRows
private theorem box19941_10_gram48_right_eq : splitChild? row19941Orientation.signs box19941_10_gram48_run0 0 0 1 11 (30660818386995) true = box19941_10_gram48_right := by decide +kernel

private def box19941_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram48_left.bind (run row19941Orientation.signs 25 0x9276978587b385b39543924353627532653272b1b7a132518541532142b021b0a1b4938484b381b3956254b143b142b1b031))).map Grid.toRows)
private def box19941_10_gram49_run0 : Option (Grid 12) := box19941_10_gram49_run0Rows.map Grid.ofRows
private theorem box19941_10_gram49_run0_eq : (box19941_10_gram48_left.bind (run row19941Orientation.signs 25 0x9276978587b385b39543924353627532653272b1b7a132518541532142b021b0a1b4938484b381b3956254b143b142b1b031)) = box19941_10_gram49_run0 := by decide +kernel

private theorem box19941_10_gram49_run : box19941_10_gram48_left.bind (run row19941Orientation.signs 25 0x9276978587b385b39543924353627532653272b1b7a132518541532142b021b0a1b4938484b381b3956254b143b142b1b031) = box19941_10_gram49_run0 :=
  box19941_10_gram49_run0_eq

def box19941_10_gram49 : Tree 12 := .close 25 0x9276978587b385b39543924353627532653272b1b7a132518541532142b021b0a1b4938484b381b3956254b143b142b1b031
private theorem box19941_10_gram49_checked : box19941_10_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram49_run (by decide +kernel)

private def box19941_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram48_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051))).map Grid.toRows)
private def box19941_10_gram50_run0 : Option (Grid 12) := box19941_10_gram50_run0Rows.map Grid.ofRows
private theorem box19941_10_gram50_run0_eq : (box19941_10_gram48_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051)) = box19941_10_gram50_run0 := by decide +kernel

private theorem box19941_10_gram50_run : box19941_10_gram48_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051) = box19941_10_gram50_run0 :=
  box19941_10_gram50_run0_eq

def box19941_10_gram50 : Tree 12 := .close 4 0x105353b150b1b051
private theorem box19941_10_gram50_checked : box19941_10_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram50_run (by decide +kernel)

def box19941_10_gram48 : Tree 12 := .split 12 0x50b2b073b253b7a1321021b071b3b07370b1b7a1a1b4b052 1 11 (30660818386995) box19941_10_gram49 box19941_10_gram50
private theorem box19941_10_gram48_checked : box19941_10_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram48_run box19941_10_gram48_left_eq box19941_10_gram48_right_eq box19941_10_gram49_checked box19941_10_gram50_checked

def box19941_10_gram46 : Tree 12 := .split 3 0xb253b210b031 4 11 (54015346685615) box19941_10_gram47 box19941_10_gram48
private theorem box19941_10_gram46_checked : box19941_10_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram46_run box19941_10_gram46_left_eq box19941_10_gram46_right_eq box19941_10_gram47_checked box19941_10_gram48_checked

def box19941_10_gram40 : Tree 12 := .split 0 0x0 3 11 (-124078931581475) box19941_10_gram41 box19941_10_gram46
private theorem box19941_10_gram40_checked : box19941_10_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram40_run box19941_10_gram40_left_eq box19941_10_gram40_right_eq box19941_10_gram41_checked box19941_10_gram46_checked

def box19941_10_gram34 : Tree 12 := .split 5 0x81b0b052b21040b1b031 4 11 (42338082536305) box19941_10_gram35 box19941_10_gram40
private theorem box19941_10_gram34_checked : box19941_10_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram34_run box19941_10_gram34_left_eq box19941_10_gram34_right_eq box19941_10_gram35_checked box19941_10_gram40_checked

def box19941_10_gram20 : Tree 12 := .split 6 0x4371b652b05274b1b251b731 3 11 (-135756195730785) box19941_10_gram21 box19941_10_gram34
theorem box19941_10_gram20_checked : box19941_10_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram20_run box19941_10_gram20_left_eq box19941_10_gram20_right_eq box19941_10_gram21_checked box19941_10_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
