module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731))).map Grid.toRows)
private def box19941_9_gram20_run0 : Option (Grid 12) := box19941_9_gram20_run0Rows.map Grid.ofRows
private theorem box19941_9_gram20_run0_eq : (box19941_9_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731)) = box19941_9_gram20_run0 := by decide +kernel

private theorem box19941_9_gram20_run : box19941_9_gram19_left.bind (run row19941Orientation.signs 6 0x4371b652b05274b1b251b731) = box19941_9_gram20_run0 :=
  box19941_9_gram20_run0_eq

private def box19941_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram20_run0 0 0 3 11 (-135438415910918) false).map Grid.toRows)
private def box19941_9_gram20_left : Option (Grid 12) := box19941_9_gram20_leftRows.map Grid.ofRows
private theorem box19941_9_gram20_left_eq : splitChild? row19941Orientation.signs box19941_9_gram20_run0 0 0 3 11 (-135438415910918) false = box19941_9_gram20_left := by decide +kernel

private def box19941_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram20_run0 0 0 3 11 (-135438415910918) true).map Grid.toRows)
private def box19941_9_gram20_right : Option (Grid 12) := box19941_9_gram20_rightRows.map Grid.ofRows
private theorem box19941_9_gram20_right_eq : splitChild? row19941Orientation.signs box19941_9_gram20_run0 0 0 3 11 (-135438415910918) true = box19941_9_gram20_right := by decide +kernel

private def box19941_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram20_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031))).map Grid.toRows)
private def box19941_9_gram21_run0 : Option (Grid 12) := box19941_9_gram21_run0Rows.map Grid.ofRows
private theorem box19941_9_gram21_run0_eq : (box19941_9_gram20_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031)) = box19941_9_gram21_run0 := by decide +kernel

private theorem box19941_9_gram21_run : box19941_9_gram20_left.bind (run row19941Orientation.signs 6 0x708393b887b3b671b731b031) = box19941_9_gram21_run0 :=
  box19941_9_gram21_run0_eq

private def box19941_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram21_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram21_left : Option (Grid 12) := box19941_9_gram21_leftRows.map Grid.ofRows
private theorem box19941_9_gram21_left_eq : splitChild? row19941Orientation.signs box19941_9_gram21_run0 0 0 4 11 (41842886894570) false = box19941_9_gram21_left := by decide +kernel

private def box19941_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram21_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram21_right : Option (Grid 12) := box19941_9_gram21_rightRows.map Grid.ofRows
private theorem box19941_9_gram21_right_eq : splitChild? row19941Orientation.signs box19941_9_gram21_run0 0 0 4 11 (41842886894570) true = box19941_9_gram21_right := by decide +kernel

private theorem box19941_9_gram22_run : box19941_9_gram21_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram21_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram21_left

private def box19941_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram21_left 0 0 1 11 (30143445767527) false).map Grid.toRows)
private def box19941_9_gram22_left : Option (Grid 12) := box19941_9_gram22_leftRows.map Grid.ofRows
private theorem box19941_9_gram22_left_eq : splitChild? row19941Orientation.signs box19941_9_gram21_left 0 0 1 11 (30143445767527) false = box19941_9_gram22_left := by decide +kernel

private def box19941_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram21_left 0 0 1 11 (30143445767527) true).map Grid.toRows)
private def box19941_9_gram22_right : Option (Grid 12) := box19941_9_gram22_rightRows.map Grid.ofRows
private theorem box19941_9_gram22_right_eq : splitChild? row19941Orientation.signs box19941_9_gram21_left 0 0 1 11 (30143445767527) true = box19941_9_gram22_right := by decide +kernel

private def box19941_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram22_left.bind (run row19941Orientation.signs 8 0x425343b181b0431054b142b140b1b031))).map Grid.toRows)
private def box19941_9_gram23_run0 : Option (Grid 12) := box19941_9_gram23_run0Rows.map Grid.ofRows
private theorem box19941_9_gram23_run0_eq : (box19941_9_gram22_left.bind (run row19941Orientation.signs 8 0x425343b181b0431054b142b140b1b031)) = box19941_9_gram23_run0 := by decide +kernel

private theorem box19941_9_gram23_run : box19941_9_gram22_left.bind (run row19941Orientation.signs 8 0x425343b181b0431054b142b140b1b031) = box19941_9_gram23_run0 :=
  box19941_9_gram23_run0_eq

private def box19941_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram23_run0 0 0 3 11 (-147137857037961) false).map Grid.toRows)
private def box19941_9_gram23_left : Option (Grid 12) := box19941_9_gram23_leftRows.map Grid.ofRows
private theorem box19941_9_gram23_left_eq : splitChild? row19941Orientation.signs box19941_9_gram23_run0 0 0 3 11 (-147137857037961) false = box19941_9_gram23_left := by decide +kernel

private def box19941_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram23_run0 0 0 3 11 (-147137857037961) true).map Grid.toRows)
private def box19941_9_gram23_right : Option (Grid 12) := box19941_9_gram23_rightRows.map Grid.ofRows
private theorem box19941_9_gram23_right_eq : splitChild? row19941Orientation.signs box19941_9_gram23_run0 0 0 3 11 (-147137857037961) true = box19941_9_gram23_right := by decide +kernel

private def box19941_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram23_left.bind (run row19941Orientation.signs 18 0x813080949083906260b1803184b093b861b481b3b943924364b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_9_gram24_run0 : Option (Grid 12) := box19941_9_gram24_run0Rows.map Grid.ofRows
private theorem box19941_9_gram24_run0_eq : (box19941_9_gram23_left.bind (run row19941Orientation.signs 18 0x813080949083906260b1803184b093b861b481b3b943924364b143b140b1b671b731b031)) = box19941_9_gram24_run0 := by decide +kernel

private theorem box19941_9_gram24_run : box19941_9_gram23_left.bind (run row19941Orientation.signs 18 0x813080949083906260b1803184b093b861b481b3b943924364b143b140b1b671b731b031) = box19941_9_gram24_run0 :=
  box19941_9_gram24_run0_eq

def box19941_9_gram24 : Tree 12 := .close 18 0x813080949083906260b1803184b093b861b481b3b943924364b143b140b1b671b731b031
private theorem box19941_9_gram24_checked : box19941_9_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram24_run (by decide +kernel)

private def box19941_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram23_right.bind (run row19941Orientation.signs 15 0x4093904390626032324093b8429663949083b943924364b093b8b94343b1))).map Grid.toRows)
private def box19941_9_gram25_run0 : Option (Grid 12) := box19941_9_gram25_run0Rows.map Grid.ofRows
private theorem box19941_9_gram25_run0_eq : (box19941_9_gram23_right.bind (run row19941Orientation.signs 15 0x4093904390626032324093b8429663949083b943924364b093b8b94343b1)) = box19941_9_gram25_run0 := by decide +kernel

private theorem box19941_9_gram25_run : box19941_9_gram23_right.bind (run row19941Orientation.signs 15 0x4093904390626032324093b8429663949083b943924364b093b8b94343b1) = box19941_9_gram25_run0 :=
  box19941_9_gram25_run0_eq

def box19941_9_gram25 : Tree 12 := .close 15 0x4093904390626032324093b8429663949083b943924364b093b8b94343b1
private theorem box19941_9_gram25_checked : box19941_9_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram25_run (by decide +kernel)

def box19941_9_gram23 : Tree 12 := .split 8 0x425343b181b0431054b142b140b1b031 3 11 (-147137857037961) box19941_9_gram24 box19941_9_gram25
private theorem box19941_9_gram23_checked : box19941_9_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram23_run box19941_9_gram23_left_eq box19941_9_gram23_right_eq box19941_9_gram24_checked box19941_9_gram25_checked

private def box19941_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram22_right.bind (run row19941Orientation.signs 16 0xa8b484b04310b07370b140b1b07370b14351b073b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_9_gram26_run0 : Option (Grid 12) := box19941_9_gram26_run0Rows.map Grid.ofRows
private theorem box19941_9_gram26_run0_eq : (box19941_9_gram22_right.bind (run row19941Orientation.signs 16 0xa8b484b04310b07370b140b1b07370b14351b073b65254b1b671b251b051b731)) = box19941_9_gram26_run0 := by decide +kernel

private theorem box19941_9_gram26_run : box19941_9_gram22_right.bind (run row19941Orientation.signs 16 0xa8b484b04310b07370b140b1b07370b14351b073b65254b1b671b251b051b731) = box19941_9_gram26_run0 :=
  box19941_9_gram26_run0_eq

private def box19941_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram26_run0 0 0 3 11 (-147137857037961) false).map Grid.toRows)
private def box19941_9_gram26_left : Option (Grid 12) := box19941_9_gram26_leftRows.map Grid.ofRows
private theorem box19941_9_gram26_left_eq : splitChild? row19941Orientation.signs box19941_9_gram26_run0 0 0 3 11 (-147137857037961) false = box19941_9_gram26_left := by decide +kernel

private def box19941_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram26_run0 0 0 3 11 (-147137857037961) true).map Grid.toRows)
private def box19941_9_gram26_right : Option (Grid 12) := box19941_9_gram26_rightRows.map Grid.ofRows
private theorem box19941_9_gram26_right_eq : splitChild? row19941Orientation.signs box19941_9_gram26_run0 0 0 3 11 (-147137857037961) true = box19941_9_gram26_right := by decide +kernel

private def box19941_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram26_left.bind (run row19941Orientation.signs 23 0xb67190416120a08760b491847183817340b1b671b03184b0612093b8a0b460b487b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_9_gram27_run0 : Option (Grid 12) := box19941_9_gram27_run0Rows.map Grid.ofRows
private theorem box19941_9_gram27_run0_eq : (box19941_9_gram26_left.bind (run row19941Orientation.signs 23 0xb67190416120a08760b491847183817340b1b671b03184b0612093b8a0b460b487b381b3b07370b1b671b731b031)) = box19941_9_gram27_run0 := by decide +kernel

private theorem box19941_9_gram27_run : box19941_9_gram26_left.bind (run row19941Orientation.signs 23 0xb67190416120a08760b491847183817340b1b671b03184b0612093b8a0b460b487b381b3b07370b1b671b731b031) = box19941_9_gram27_run0 :=
  box19941_9_gram27_run0_eq

private def box19941_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram27_run0 0 0 4 11 (30143445767527) false).map Grid.toRows)
private def box19941_9_gram27_left : Option (Grid 12) := box19941_9_gram27_leftRows.map Grid.ofRows
private theorem box19941_9_gram27_left_eq : splitChild? row19941Orientation.signs box19941_9_gram27_run0 0 0 4 11 (30143445767527) false = box19941_9_gram27_left := by decide +kernel

private def box19941_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram27_run0 0 0 4 11 (30143445767527) true).map Grid.toRows)
private def box19941_9_gram27_right : Option (Grid 12) := box19941_9_gram27_rightRows.map Grid.ofRows
private theorem box19941_9_gram27_right_eq : splitChild? row19941Orientation.signs box19941_9_gram27_run0 0 0 4 11 (30143445767527) true = box19941_9_gram27_right := by decide +kernel

private def box19941_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram27_left.bind (run row19941Orientation.signs 24 0x80949062923184b0849093b8809460949184908490626052b961923184b0612061b460b450b4918454b140b184b064b0))).map Grid.toRows)
private def box19941_9_gram28_run0 : Option (Grid 12) := box19941_9_gram28_run0Rows.map Grid.ofRows
private theorem box19941_9_gram28_run0_eq : (box19941_9_gram27_left.bind (run row19941Orientation.signs 24 0x80949062923184b0849093b8809460949184908490626052b961923184b0612061b460b450b4918454b140b184b064b0)) = box19941_9_gram28_run0 := by decide +kernel

private theorem box19941_9_gram28_run : box19941_9_gram27_left.bind (run row19941Orientation.signs 24 0x80949062923184b0849093b8809460949184908490626052b961923184b0612061b460b450b4918454b140b184b064b0) = box19941_9_gram28_run0 :=
  box19941_9_gram28_run0_eq

def box19941_9_gram28 : Tree 12 := .close 24 0x80949062923184b0849093b8809460949184908490626052b961923184b0612061b460b450b4918454b140b184b064b0
private theorem box19941_9_gram28_checked : box19941_9_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram28_run (by decide +kernel)

private def box19941_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram27_right.bind (run row19941Orientation.signs 28 0x81308094906292a18490a940a0b46094918490849062605264b1a0b1a041923184b093b8a2b5a5b4a1b460b450b4918454b140b1b94184b0))).map Grid.toRows)
private def box19941_9_gram29_run0 : Option (Grid 12) := box19941_9_gram29_run0Rows.map Grid.ofRows
private theorem box19941_9_gram29_run0_eq : (box19941_9_gram27_right.bind (run row19941Orientation.signs 28 0x81308094906292a18490a940a0b46094918490849062605264b1a0b1a041923184b093b8a2b5a5b4a1b460b450b4918454b140b1b94184b0)) = box19941_9_gram29_run0 := by decide +kernel

private theorem box19941_9_gram29_run : box19941_9_gram27_right.bind (run row19941Orientation.signs 28 0x81308094906292a18490a940a0b46094918490849062605264b1a0b1a041923184b093b8a2b5a5b4a1b460b450b4918454b140b1b94184b0) = box19941_9_gram29_run0 :=
  box19941_9_gram29_run0_eq

def box19941_9_gram29 : Tree 12 := .close 28 0x81308094906292a18490a940a0b46094918490849062605264b1a0b1a041923184b093b8a2b5a5b4a1b460b450b4918454b140b1b94184b0
private theorem box19941_9_gram29_checked : box19941_9_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram29_run (by decide +kernel)

def box19941_9_gram27 : Tree 12 := .split 23 0xb67190416120a08760b491847183817340b1b671b03184b0612093b8a0b460b487b381b3b07370b1b671b731b031 4 11 (30143445767527) box19941_9_gram28 box19941_9_gram29
private theorem box19941_9_gram27_checked : box19941_9_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram27_run box19941_9_gram27_left_eq box19941_9_gram27_right_eq box19941_9_gram28_checked box19941_9_gram29_checked

private def box19941_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram26_right.bind (run row19941Orientation.signs 28 0x936263b161b0b6403240642093b8429660b44253b94392436052653250b1b6716351534164b061b093b860b450b44253b94343b140b1b031))).map Grid.toRows)
private def box19941_9_gram30_run0 : Option (Grid 12) := box19941_9_gram30_run0Rows.map Grid.ofRows
private theorem box19941_9_gram30_run0_eq : (box19941_9_gram26_right.bind (run row19941Orientation.signs 28 0x936263b161b0b6403240642093b8429660b44253b94392436052653250b1b6716351534164b061b093b860b450b44253b94343b140b1b031)) = box19941_9_gram30_run0 := by decide +kernel

private theorem box19941_9_gram30_run : box19941_9_gram26_right.bind (run row19941Orientation.signs 28 0x936263b161b0b6403240642093b8429660b44253b94392436052653250b1b6716351534164b061b093b860b450b44253b94343b140b1b031) = box19941_9_gram30_run0 :=
  box19941_9_gram30_run0_eq

def box19941_9_gram30 : Tree 12 := .close 28 0x936263b161b0b6403240642093b8429660b44253b94392436052653250b1b6716351534164b061b093b860b450b44253b94343b140b1b031
private theorem box19941_9_gram30_checked : box19941_9_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram30_run (by decide +kernel)

def box19941_9_gram26 : Tree 12 := .split 16 0xa8b484b04310b07370b140b1b07370b14351b073b65254b1b671b251b051b731 3 11 (-147137857037961) box19941_9_gram27 box19941_9_gram30
private theorem box19941_9_gram26_checked : box19941_9_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram26_run box19941_9_gram26_left_eq box19941_9_gram26_right_eq box19941_9_gram27_checked box19941_9_gram30_checked

def box19941_9_gram22 : Tree 12 := .split 0 0x0 1 11 (30143445767527) box19941_9_gram23 box19941_9_gram26
private theorem box19941_9_gram22_checked : box19941_9_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram22_run box19941_9_gram22_left_eq box19941_9_gram22_right_eq box19941_9_gram23_checked box19941_9_gram26_checked

private def box19941_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram21_right.bind (run row19941Orientation.signs 32 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b671849686756375869461536152653264b1b6716375615361526532637565326375653284b085b76375653285b140b1657161b075ba81b787b3b07370b1b7a1b7a4b07374b1b7a4a5b174baa1b474b1))).map Grid.toRows)
private def box19941_9_gram31_run0 : Option (Grid 12) := box19941_9_gram31_run0Rows.map Grid.ofRows
private theorem box19941_9_gram31_run0_eq : (box19941_9_gram21_right.bind (run row19941Orientation.signs 32 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b671849686756375869461536152653264b1b6716375615361526532637565326375653284b085b76375653285b140b1657161b075ba81b787b3b07370b1b7a1b7a4b07374b1b7a4a5b174baa1b474b1)) = box19941_9_gram31_run0 := by decide +kernel

private def box19941_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram31_run0.bind (run row19941Orientation.signs 28 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b6718496867563758694615361526532))).map Grid.toRows)
private def box19941_9_gram31_run32 : Option (Grid 12) := box19941_9_gram31_run32Rows.map Grid.ofRows
private theorem box19941_9_gram31_run32_eq : (box19941_9_gram31_run0.bind (run row19941Orientation.signs 28 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b6718496867563758694615361526532)) = box19941_9_gram31_run32 := by decide +kernel

private theorem box19941_9_gram31_run : box19941_9_gram21_right.bind (run row19941Orientation.signs 60 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b671849686756375869461536152653264b1b6716375615361526532637565326375653284b085b76375653285b140b1657161b075ba81b787b3b07370b1b7a1b7a4b07374b1b7a4a5b174baa1b474b1) = box19941_9_gram31_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b671849686756375869461536152653264b1b6716375615361526532637565326375653284b085b76375653285b140b1657161b075ba81b787b3b07370b1b7a1b7a4b07374b1b7a4a5b174baa1b474b1 box19941_9_gram31_run0_eq (box19941_9_gram31_run32_eq)

private def box19941_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram31_run32 0 0 4 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram31_left : Option (Grid 12) := box19941_9_gram31_leftRows.map Grid.ofRows
private theorem box19941_9_gram31_left_eq : splitChild? row19941Orientation.signs box19941_9_gram31_run32 0 0 4 11 (53542328021613) false = box19941_9_gram31_left := by decide +kernel

private def box19941_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram31_run32 0 0 4 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram31_right : Option (Grid 12) := box19941_9_gram31_rightRows.map Grid.ofRows
private theorem box19941_9_gram31_right_eq : splitChild? row19941Orientation.signs box19941_9_gram31_run32 0 0 4 11 (53542328021613) true = box19941_9_gram31_right := by decide +kernel

private def box19941_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram31_left.bind (run row19941Orientation.signs 9 0x43b843b78496b7a4869474b164b143b184b0))).map Grid.toRows)
private def box19941_9_gram32_run0 : Option (Grid 12) := box19941_9_gram32_run0Rows.map Grid.ofRows
private theorem box19941_9_gram32_run0_eq : (box19941_9_gram31_left.bind (run row19941Orientation.signs 9 0x43b843b78496b7a4869474b164b143b184b0)) = box19941_9_gram32_run0 := by decide +kernel

private theorem box19941_9_gram32_run : box19941_9_gram31_left.bind (run row19941Orientation.signs 9 0x43b843b78496b7a4869474b164b143b184b0) = box19941_9_gram32_run0 :=
  box19941_9_gram32_run0_eq

def box19941_9_gram32 : Tree 12 := .close 9 0x43b843b78496b7a4869474b164b143b184b0
private theorem box19941_9_gram32_checked : box19941_9_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram32_run (by decide +kernel)

private def box19941_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_9_gram33_run0 : Option (Grid 12) := box19941_9_gram33_run0Rows.map Grid.ofRows
private theorem box19941_9_gram33_run0_eq : (box19941_9_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4)) = box19941_9_gram33_run0 := by decide +kernel

private theorem box19941_9_gram33_run : box19941_9_gram31_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4) = box19941_9_gram33_run0 :=
  box19941_9_gram33_run0_eq

def box19941_9_gram33 : Tree 12 := .close 6 0xb174b17374b1b7a174baa1b4
private theorem box19941_9_gram33_checked : box19941_9_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram33_run (by decide +kernel)

def box19941_9_gram31 : Tree 12 := .split 60 0x64988496869464b164988496867586946152653264b1b671849686756375869461536152653264b1b671849686756375869461536152653264b1b6716375615361526532637565326375653284b085b76375653285b140b1657161b075ba81b787b3b07370b1b7a1b7a4b07374b1b7a4a5b174baa1b474b1 4 11 (53542328021613) box19941_9_gram32 box19941_9_gram33
private theorem box19941_9_gram31_checked : box19941_9_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram31_run box19941_9_gram31_left_eq box19941_9_gram31_right_eq box19941_9_gram32_checked box19941_9_gram33_checked

def box19941_9_gram21 : Tree 12 := .split 6 0x708393b887b3b671b731b031 4 11 (41842886894570) box19941_9_gram22 box19941_9_gram31
private theorem box19941_9_gram21_checked : box19941_9_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram21_run box19941_9_gram21_left_eq box19941_9_gram21_right_eq box19941_9_gram22_checked box19941_9_gram31_checked

private def box19941_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram20_right.bind (run row19941Orientation.signs 5 0x81b0817387b340b1b031))).map Grid.toRows)
private def box19941_9_gram34_run0 : Option (Grid 12) := box19941_9_gram34_run0Rows.map Grid.ofRows
private theorem box19941_9_gram34_run0_eq : (box19941_9_gram20_right.bind (run row19941Orientation.signs 5 0x81b0817387b340b1b031)) = box19941_9_gram34_run0 := by decide +kernel

private theorem box19941_9_gram34_run : box19941_9_gram20_right.bind (run row19941Orientation.signs 5 0x81b0817387b340b1b031) = box19941_9_gram34_run0 :=
  box19941_9_gram34_run0_eq

private def box19941_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram34_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram34_left : Option (Grid 12) := box19941_9_gram34_leftRows.map Grid.ofRows
private theorem box19941_9_gram34_left_eq : splitChild? row19941Orientation.signs box19941_9_gram34_run0 0 0 4 11 (41842886894570) false = box19941_9_gram34_left := by decide +kernel

private def box19941_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram34_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram34_right : Option (Grid 12) := box19941_9_gram34_rightRows.map Grid.ofRows
private theorem box19941_9_gram34_right_eq : splitChild? row19941Orientation.signs box19941_9_gram34_run0 0 0 4 11 (41842886894570) true = box19941_9_gram34_right := by decide +kernel

private def box19941_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram34_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_9_gram35_run0 : Option (Grid 12) := box19941_9_gram35_run0Rows.map Grid.ofRows
private theorem box19941_9_gram35_run0_eq : (box19941_9_gram34_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_9_gram35_run0 := by decide +kernel

private theorem box19941_9_gram35_run : box19941_9_gram34_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_9_gram35_run0 :=
  box19941_9_gram35_run0_eq

private def box19941_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram35_run0 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram35_left : Option (Grid 12) := box19941_9_gram35_leftRows.map Grid.ofRows
private theorem box19941_9_gram35_left_eq : splitChild? row19941Orientation.signs box19941_9_gram35_run0 0 0 3 11 (-123738974783875) false = box19941_9_gram35_left := by decide +kernel

private def box19941_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram35_run0 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram35_right : Option (Grid 12) := box19941_9_gram35_rightRows.map Grid.ofRows
private theorem box19941_9_gram35_right_eq : splitChild? row19941Orientation.signs box19941_9_gram35_run0 0 0 3 11 (-123738974783875) true = box19941_9_gram35_right := by decide +kernel

private def box19941_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram35_left.bind (run row19941Orientation.signs 31 0x9062605250212130321021b460944293925390439062953293b89083b9439543924395b893b8b94393b8b94342b164b093b8425343b140b1b671b731b031))).map Grid.toRows)
private def box19941_9_gram36_run0 : Option (Grid 12) := box19941_9_gram36_run0Rows.map Grid.ofRows
private theorem box19941_9_gram36_run0_eq : (box19941_9_gram35_left.bind (run row19941Orientation.signs 31 0x9062605250212130321021b460944293925390439062953293b89083b9439543924395b893b8b94393b8b94342b164b093b8425343b140b1b671b731b031)) = box19941_9_gram36_run0 := by decide +kernel

private theorem box19941_9_gram36_run : box19941_9_gram35_left.bind (run row19941Orientation.signs 31 0x9062605250212130321021b460944293925390439062953293b89083b9439543924395b893b8b94393b8b94342b164b093b8425343b140b1b671b731b031) = box19941_9_gram36_run0 :=
  box19941_9_gram36_run0_eq

def box19941_9_gram36 : Tree 12 := .close 31 0x9062605250212130321021b460944293925390439062953293b89083b9439543924395b893b8b94393b8b94342b164b093b8425343b140b1b671b731b031
private theorem box19941_9_gram36_checked : box19941_9_gram36.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram36_run (by decide +kernel)

private def box19941_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram35_right.bind (run row19941Orientation.signs 4 0x50b2b253b210b031))).map Grid.toRows)
private def box19941_9_gram37_run0 : Option (Grid 12) := box19941_9_gram37_run0Rows.map Grid.ofRows
private theorem box19941_9_gram37_run0_eq : (box19941_9_gram35_right.bind (run row19941Orientation.signs 4 0x50b2b253b210b031)) = box19941_9_gram37_run0 := by decide +kernel

private theorem box19941_9_gram37_run : box19941_9_gram35_right.bind (run row19941Orientation.signs 4 0x50b2b253b210b031) = box19941_9_gram37_run0 :=
  box19941_9_gram37_run0_eq

private def box19941_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram37_run0 0 0 1 11 (30143445767527) false).map Grid.toRows)
private def box19941_9_gram37_left : Option (Grid 12) := box19941_9_gram37_leftRows.map Grid.ofRows
private theorem box19941_9_gram37_left_eq : splitChild? row19941Orientation.signs box19941_9_gram37_run0 0 0 1 11 (30143445767527) false = box19941_9_gram37_left := by decide +kernel

private def box19941_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram37_run0 0 0 1 11 (30143445767527) true).map Grid.toRows)
private def box19941_9_gram37_right : Option (Grid 12) := box19941_9_gram37_rightRows.map Grid.ofRows
private theorem box19941_9_gram37_right_eq : splitChild? row19941Orientation.signs box19941_9_gram37_run0 0 0 1 11 (30143445767527) true = box19941_9_gram37_right := by decide +kernel

private def box19941_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram37_left.bind (run row19941Orientation.signs 8 0x52b3b25353626532325121b0b052b031))).map Grid.toRows)
private def box19941_9_gram38_run0 : Option (Grid 12) := box19941_9_gram38_run0Rows.map Grid.ofRows
private theorem box19941_9_gram38_run0_eq : (box19941_9_gram37_left.bind (run row19941Orientation.signs 8 0x52b3b25353626532325121b0b052b031)) = box19941_9_gram38_run0 := by decide +kernel

private theorem box19941_9_gram38_run : box19941_9_gram37_left.bind (run row19941Orientation.signs 8 0x52b3b25353626532325121b0b052b031) = box19941_9_gram38_run0 :=
  box19941_9_gram38_run0_eq

def box19941_9_gram38 : Tree 12 := .close 8 0x52b3b25353626532325121b0b052b031
private theorem box19941_9_gram38_checked : box19941_9_gram38.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram38_run (by decide +kernel)

private def box19941_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram37_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051))).map Grid.toRows)
private def box19941_9_gram39_run0 : Option (Grid 12) := box19941_9_gram39_run0Rows.map Grid.ofRows
private theorem box19941_9_gram39_run0_eq : (box19941_9_gram37_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051)) = box19941_9_gram39_run0 := by decide +kernel

private theorem box19941_9_gram39_run : box19941_9_gram37_right.bind (run row19941Orientation.signs 4 0x105353b150b1b051) = box19941_9_gram39_run0 :=
  box19941_9_gram39_run0_eq

def box19941_9_gram39 : Tree 12 := .close 4 0x105353b150b1b051
private theorem box19941_9_gram39_checked : box19941_9_gram39.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram39_run (by decide +kernel)

def box19941_9_gram37 : Tree 12 := .split 4 0x50b2b253b210b031 1 11 (30143445767527) box19941_9_gram38 box19941_9_gram39
private theorem box19941_9_gram37_checked : box19941_9_gram37.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram37_run box19941_9_gram37_left_eq box19941_9_gram37_right_eq box19941_9_gram38_checked box19941_9_gram39_checked

def box19941_9_gram35 : Tree 12 := .split 1 0x54b1 3 11 (-123738974783875) box19941_9_gram36 box19941_9_gram37
private theorem box19941_9_gram35_checked : box19941_9_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram35_run box19941_9_gram35_left_eq box19941_9_gram35_right_eq box19941_9_gram36_checked box19941_9_gram37_checked

private def box19941_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram34_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_9_gram40_run0 : Option (Grid 12) := box19941_9_gram40_run0Rows.map Grid.ofRows
private theorem box19941_9_gram40_run0_eq : (box19941_9_gram34_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_9_gram40_run0 := by decide +kernel

private theorem box19941_9_gram40_run : box19941_9_gram34_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_9_gram40_run0 :=
  box19941_9_gram40_run0_eq

private def box19941_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram40_run0 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram40_left : Option (Grid 12) := box19941_9_gram40_leftRows.map Grid.ofRows
private theorem box19941_9_gram40_left_eq : splitChild? row19941Orientation.signs box19941_9_gram40_run0 0 0 3 11 (-123738974783875) false = box19941_9_gram40_left := by decide +kernel

private def box19941_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram40_run0 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram40_right : Option (Grid 12) := box19941_9_gram40_rightRows.map Grid.ofRows
private theorem box19941_9_gram40_right_eq : splitChild? row19941Orientation.signs box19941_9_gram40_run0 0 0 3 11 (-123738974783875) true = box19941_9_gram40_right := by decide +kernel

private def box19941_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram40_left.bind (run row19941Orientation.signs 18 0xb07370b1b7a1b7a474b1b7a474b1b7a474b1b7a485b174ba81b374b140b1b731b03143b0))).map Grid.toRows)
private def box19941_9_gram41_run0 : Option (Grid 12) := box19941_9_gram41_run0Rows.map Grid.ofRows
private theorem box19941_9_gram41_run0_eq : (box19941_9_gram40_left.bind (run row19941Orientation.signs 18 0xb07370b1b7a1b7a474b1b7a474b1b7a474b1b7a485b174ba81b374b140b1b731b03143b0)) = box19941_9_gram41_run0 := by decide +kernel

private theorem box19941_9_gram41_run : box19941_9_gram40_left.bind (run row19941Orientation.signs 18 0xb07370b1b7a1b7a474b1b7a474b1b7a474b1b7a485b174ba81b374b140b1b731b03143b0) = box19941_9_gram41_run0 :=
  box19941_9_gram41_run0_eq

private def box19941_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram41_run0 0 0 4 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram41_left : Option (Grid 12) := box19941_9_gram41_leftRows.map Grid.ofRows
private theorem box19941_9_gram41_left_eq : splitChild? row19941Orientation.signs box19941_9_gram41_run0 0 0 4 11 (53542328021613) false = box19941_9_gram41_left := by decide +kernel

private def box19941_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram41_run0 0 0 4 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram41_right : Option (Grid 12) := box19941_9_gram41_rightRows.map Grid.ofRows
private theorem box19941_9_gram41_right_eq : splitChild? row19941Orientation.signs box19941_9_gram41_run0 0 0 4 11 (53542328021613) true = box19941_9_gram41_right := by decide +kernel

private def box19941_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram41_left.bind (run row19941Orientation.signs 32 0x649886756375869464536532649886756375869464536532649886756375869464536532637560526532637565326375653263756532637550b487b365326375b0736532632075baa5b46052b7a15431a1b450b484b354b143b140b1))).map Grid.toRows)
private def box19941_9_gram42_run0 : Option (Grid 12) := box19941_9_gram42_run0Rows.map Grid.ofRows
private theorem box19941_9_gram42_run0_eq : (box19941_9_gram41_left.bind (run row19941Orientation.signs 32 0x649886756375869464536532649886756375869464536532649886756375869464536532637560526532637565326375653263756532637550b487b365326375b0736532632075baa5b46052b7a15431a1b450b484b354b143b140b1)) = box19941_9_gram42_run0 := by decide +kernel

private def box19941_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram42_run0.bind (run row19941Orientation.signs 14 0x64988675637586946453653264988675637586946453653264988675))).map Grid.toRows)
private def box19941_9_gram42_run32 : Option (Grid 12) := box19941_9_gram42_run32Rows.map Grid.ofRows
private theorem box19941_9_gram42_run32_eq : (box19941_9_gram42_run0.bind (run row19941Orientation.signs 14 0x64988675637586946453653264988675637586946453653264988675)) = box19941_9_gram42_run32 := by decide +kernel

private theorem box19941_9_gram42_run : box19941_9_gram41_left.bind (run row19941Orientation.signs 46 0x649886756375869464536532649886756375869464536532649886756375869464536532637560526532637565326375653263756532637550b487b365326375b0736532632075baa5b46052b7a15431a1b450b484b354b143b140b1) = box19941_9_gram42_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x649886756375869464536532649886756375869464536532649886756375869464536532637560526532637565326375653263756532637550b487b365326375b0736532632075baa5b46052b7a15431a1b450b484b354b143b140b1 box19941_9_gram42_run0_eq (box19941_9_gram42_run32_eq)

private def box19941_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram42_run32 0 0 1 11 (30143445767527) false).map Grid.toRows)
private def box19941_9_gram42_left : Option (Grid 12) := box19941_9_gram42_leftRows.map Grid.ofRows
private theorem box19941_9_gram42_left_eq : splitChild? row19941Orientation.signs box19941_9_gram42_run32 0 0 1 11 (30143445767527) false = box19941_9_gram42_left := by decide +kernel

private def box19941_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram42_run32 0 0 1 11 (30143445767527) true).map Grid.toRows)
private def box19941_9_gram42_right : Option (Grid 12) := box19941_9_gram42_rightRows.map Grid.ofRows
private theorem box19941_9_gram42_right_eq : splitChild? row19941Orientation.signs box19941_9_gram42_run32 0 0 1 11 (30143445767527) true = box19941_9_gram42_right := by decide +kernel

private def box19941_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram42_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b36453653285b154b143b140b1b731b031))).map Grid.toRows)
private def box19941_9_gram43_run0 : Option (Grid 12) := box19941_9_gram43_run0Rows.map Grid.ofRows
private theorem box19941_9_gram43_run0_eq : (box19941_9_gram42_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b36453653285b154b143b140b1b731b031)) = box19941_9_gram43_run0 := by decide +kernel

private theorem box19941_9_gram43_run : box19941_9_gram42_left.bind (run row19941Orientation.signs 15 0x6340649884968675869487b384b36453653285b154b143b140b1b731b031) = box19941_9_gram43_run0 :=
  box19941_9_gram43_run0_eq

def box19941_9_gram43 : Tree 12 := .close 15 0x6340649884968675869487b384b36453653285b154b143b140b1b731b031
private theorem box19941_9_gram43_checked : box19941_9_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram43_run (by decide +kernel)

private def box19941_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram42_right.bind (run row19941Orientation.signs 12 0x8496867575b4869487b384b374b3645385b154b143b1b7a1))).map Grid.toRows)
private def box19941_9_gram44_run0 : Option (Grid 12) := box19941_9_gram44_run0Rows.map Grid.ofRows
private theorem box19941_9_gram44_run0_eq : (box19941_9_gram42_right.bind (run row19941Orientation.signs 12 0x8496867575b4869487b384b374b3645385b154b143b1b7a1)) = box19941_9_gram44_run0 := by decide +kernel

private theorem box19941_9_gram44_run : box19941_9_gram42_right.bind (run row19941Orientation.signs 12 0x8496867575b4869487b384b374b3645385b154b143b1b7a1) = box19941_9_gram44_run0 :=
  box19941_9_gram44_run0_eq

def box19941_9_gram44 : Tree 12 := .close 12 0x8496867575b4869487b384b374b3645385b154b143b1b7a1
private theorem box19941_9_gram44_checked : box19941_9_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram44_run (by decide +kernel)

def box19941_9_gram42 : Tree 12 := .split 46 0x649886756375869464536532649886756375869464536532649886756375869464536532637560526532637565326375653263756532637550b487b365326375b0736532632075baa5b46052b7a15431a1b450b484b354b143b140b1 1 11 (30143445767527) box19941_9_gram43 box19941_9_gram44
private theorem box19941_9_gram42_checked : box19941_9_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram42_run box19941_9_gram42_left_eq box19941_9_gram42_right_eq box19941_9_gram43_checked box19941_9_gram44_checked

private def box19941_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram41_right.bind (run row19941Orientation.signs 32 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b76375b0526052653240b1b7a1b21075ba637550b487b371b3b073b0526532b7a1657170316320b21075ba71b3b0736052a5b170b1b7a1a1b450b484b354b143b1))).map Grid.toRows)
private def box19941_9_gram45_run0 : Option (Grid 12) := box19941_9_gram45_run0Rows.map Grid.ofRows
private theorem box19941_9_gram45_run0_eq : (box19941_9_gram41_right.bind (run row19941Orientation.signs 32 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b76375b0526052653240b1b7a1b21075ba637550b487b371b3b073b0526532b7a1657170316320b21075ba71b3b0736052a5b170b1b7a1a1b450b484b354b143b1)) = box19941_9_gram45_run0 := by decide +kernel

private def box19941_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram45_run0.bind (run row19941Orientation.signs 25 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b7))).map Grid.toRows)
private def box19941_9_gram45_run32 : Option (Grid 12) := box19941_9_gram45_run32Rows.map Grid.ofRows
private theorem box19941_9_gram45_run32_eq : (box19941_9_gram45_run0.bind (run row19941Orientation.signs 25 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b7)) = box19941_9_gram45_run32 := by decide +kernel

private theorem box19941_9_gram45_run : box19941_9_gram41_right.bind (run row19941Orientation.signs 57 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b76375b0526052653240b1b7a1b21075ba637550b487b371b3b073b0526532b7a1657170316320b21075ba71b3b0736052a5b170b1b7a1a1b450b484b354b143b1) = box19941_9_gram45_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b76375b0526052653240b1b7a1b21075ba637550b487b371b3b073b0526532b7a1657170316320b21075ba71b3b0736052a5b170b1b7a1a1b450b484b354b143b1 box19941_9_gram45_run0_eq (box19941_9_gram45_run32_eq)

def box19941_9_gram45 : Tree 12 := .close 57 0x643043b864988496867563758694645360436052653264988675637550b4869487b3b073b052653240b16430b21075ba85b76375b0526052653240b1b7a1b21075ba637550b487b371b3b073b0526532b7a1657170316320b21075ba71b3b0736052a5b170b1b7a1a1b450b484b354b143b1
private theorem box19941_9_gram45_checked : box19941_9_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram45_run (by decide +kernel)

def box19941_9_gram41 : Tree 12 := .split 18 0xb07370b1b7a1b7a474b1b7a474b1b7a474b1b7a485b174ba81b374b140b1b731b03143b0 4 11 (53542328021613) box19941_9_gram42 box19941_9_gram45
private theorem box19941_9_gram41_checked : box19941_9_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram41_run box19941_9_gram41_left_eq box19941_9_gram41_right_eq box19941_9_gram42_checked box19941_9_gram45_checked

private def box19941_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram40_right.bind (run row19941Orientation.signs 17 0xb052b25332102153321040b121b0b05285b3b2538541b21084b354b381b343b1b031))).map Grid.toRows)
private def box19941_9_gram46_run0 : Option (Grid 12) := box19941_9_gram46_run0Rows.map Grid.ofRows
private theorem box19941_9_gram46_run0_eq : (box19941_9_gram40_right.bind (run row19941Orientation.signs 17 0xb052b25332102153321040b121b0b05285b3b2538541b21084b354b381b343b1b031)) = box19941_9_gram46_run0 := by decide +kernel

private theorem box19941_9_gram46_run : box19941_9_gram40_right.bind (run row19941Orientation.signs 17 0xb052b25332102153321040b121b0b05285b3b2538541b21084b354b381b343b1b031) = box19941_9_gram46_run0 :=
  box19941_9_gram46_run0_eq

private def box19941_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram46_run0 0 0 4 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram46_left : Option (Grid 12) := box19941_9_gram46_leftRows.map Grid.ofRows
private theorem box19941_9_gram46_left_eq : splitChild? row19941Orientation.signs box19941_9_gram46_run0 0 0 4 11 (53542328021613) false = box19941_9_gram46_left := by decide +kernel

private def box19941_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram46_run0 0 0 4 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram46_right : Option (Grid 12) := box19941_9_gram46_rightRows.map Grid.ofRows
private theorem box19941_9_gram46_right_eq : splitChild? row19941Orientation.signs box19941_9_gram46_run0 0 0 4 11 (53542328021613) true = box19941_9_gram46_right := by decide +kernel

private def box19941_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram46_left.bind (run row19941Orientation.signs 32 0x90868695809460949543904390628652953265329032603264306320321093b882b3b2532153b94395439243605265326320321093b842532153b943823142b021b0938484b354b34253b04350b254b143b140b184b0))).map Grid.toRows)
private def box19941_9_gram47_run0 : Option (Grid 12) := box19941_9_gram47_run0Rows.map Grid.ofRows
private theorem box19941_9_gram47_run0_eq : (box19941_9_gram46_left.bind (run row19941Orientation.signs 32 0x90868695809460949543904390628652953265329032603264306320321093b882b3b2532153b94395439243605265326320321093b842532153b943823142b021b0938484b354b34253b04350b254b143b140b184b0)) = box19941_9_gram47_run0 := by decide +kernel

private def box19941_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram47_run0.bind (run row19941Orientation.signs 11 0x90868695809460949543904390628652953265329032))).map Grid.toRows)
private def box19941_9_gram47_run32 : Option (Grid 12) := box19941_9_gram47_run32Rows.map Grid.ofRows
private theorem box19941_9_gram47_run32_eq : (box19941_9_gram47_run0.bind (run row19941Orientation.signs 11 0x90868695809460949543904390628652953265329032)) = box19941_9_gram47_run32 := by decide +kernel

private theorem box19941_9_gram47_run : box19941_9_gram46_left.bind (run row19941Orientation.signs 43 0x90868695809460949543904390628652953265329032603264306320321093b882b3b2532153b94395439243605265326320321093b842532153b943823142b021b0938484b354b34253b04350b254b143b140b184b0) = box19941_9_gram47_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x90868695809460949543904390628652953265329032603264306320321093b882b3b2532153b94395439243605265326320321093b842532153b943823142b021b0938484b354b34253b04350b254b143b140b184b0 box19941_9_gram47_run0_eq (box19941_9_gram47_run32_eq)

def box19941_9_gram47 : Tree 12 := .close 43 0x90868695809460949543904390628652953265329032603264306320321093b882b3b2532153b94395439243605265326320321093b842532153b943823142b021b0938484b354b34253b04350b254b143b140b184b0
private theorem box19941_9_gram47_checked : box19941_9_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram46_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram47_run (by decide +kernel)

private def box19941_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram46_right.bind (run row19941Orientation.signs 32 0xb932b980b940324093b890b842969276978587b39083b943954392439062643075ba93b8b9439243603263b172b1b7a1b941954142b061b093b8b94391436052653263b1a5b4a1b4938484b354b3425350b2b65243b1b671))).map Grid.toRows)
private def box19941_9_gram48_run0 : Option (Grid 12) := box19941_9_gram48_run0Rows.map Grid.ofRows
private theorem box19941_9_gram48_run0_eq : (box19941_9_gram46_right.bind (run row19941Orientation.signs 32 0xb932b980b940324093b890b842969276978587b39083b943954392439062643075ba93b8b9439243603263b172b1b7a1b941954142b061b093b8b94391436052653263b1a5b4a1b4938484b354b3425350b2b65243b1b671)) = box19941_9_gram48_run0 := by decide +kernel

private def box19941_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram48_run0.bind (run row19941Orientation.signs 12 0xb932b980b940324093b890b842969276978587b39083b943))).map Grid.toRows)
private def box19941_9_gram48_run32 : Option (Grid 12) := box19941_9_gram48_run32Rows.map Grid.ofRows
private theorem box19941_9_gram48_run32_eq : (box19941_9_gram48_run0.bind (run row19941Orientation.signs 12 0xb932b980b940324093b890b842969276978587b39083b943)) = box19941_9_gram48_run32 := by decide +kernel

private theorem box19941_9_gram48_run : box19941_9_gram46_right.bind (run row19941Orientation.signs 44 0xb932b980b940324093b890b842969276978587b39083b943954392439062643075ba93b8b9439243603263b172b1b7a1b941954142b061b093b8b94391436052653263b1a5b4a1b4938484b354b3425350b2b65243b1b671) = box19941_9_gram48_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb932b980b940324093b890b842969276978587b39083b943954392439062643075ba93b8b9439243603263b172b1b7a1b941954142b061b093b8b94391436052653263b1a5b4a1b4938484b354b3425350b2b65243b1b671 box19941_9_gram48_run0_eq (box19941_9_gram48_run32_eq)

def box19941_9_gram48 : Tree 12 := .close 44 0xb932b980b940324093b890b842969276978587b39083b943954392439062643075ba93b8b9439243603263b172b1b7a1b941954142b061b093b8b94391436052653263b1a5b4a1b4938484b354b3425350b2b65243b1b671
private theorem box19941_9_gram48_checked : box19941_9_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram48_run (by decide +kernel)

def box19941_9_gram46 : Tree 12 := .split 17 0xb052b25332102153321040b121b0b05285b3b2538541b21084b354b381b343b1b031 4 11 (53542328021613) box19941_9_gram47 box19941_9_gram48
private theorem box19941_9_gram46_checked : box19941_9_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram46_run box19941_9_gram46_left_eq box19941_9_gram46_right_eq box19941_9_gram47_checked box19941_9_gram48_checked

def box19941_9_gram40 : Tree 12 := .split 2 0xa1b454b1 3 11 (-123738974783875) box19941_9_gram41 box19941_9_gram46
private theorem box19941_9_gram40_checked : box19941_9_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram34_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram40_run box19941_9_gram40_left_eq box19941_9_gram40_right_eq box19941_9_gram41_checked box19941_9_gram46_checked

def box19941_9_gram34 : Tree 12 := .split 5 0x81b0817387b340b1b031 4 11 (41842886894570) box19941_9_gram35 box19941_9_gram40
private theorem box19941_9_gram34_checked : box19941_9_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram34_run box19941_9_gram34_left_eq box19941_9_gram34_right_eq box19941_9_gram35_checked box19941_9_gram40_checked

def box19941_9_gram20 : Tree 12 := .split 6 0x4371b652b05274b1b251b731 3 11 (-135438415910918) box19941_9_gram21 box19941_9_gram34
theorem box19941_9_gram20_checked : box19941_9_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram20_run box19941_9_gram20_left_eq box19941_9_gram20_right_eq box19941_9_gram21_checked box19941_9_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
