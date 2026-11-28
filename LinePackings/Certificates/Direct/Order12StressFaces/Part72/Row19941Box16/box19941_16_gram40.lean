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
private def box19941_16_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram39_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
private def box19941_16_gram40_run0 : Option (Grid 12) := box19941_16_gram40_run0Rows.map Grid.ofRows
private theorem box19941_16_gram40_run0_eq : (box19941_16_gram39_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_16_gram40_run0 := by decide +kernel

private theorem box19941_16_gram40_run : box19941_16_gram39_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_16_gram40_run0 :=
  box19941_16_gram40_run0_eq

private def box19941_16_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram40_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram40_left : Option (Grid 12) := box19941_16_gram40_leftRows.map Grid.ofRows
private theorem box19941_16_gram40_left_eq : splitChild? row19941Orientation.signs box19941_16_gram40_run0 0 0 4 11 (45318166141760) false = box19941_16_gram40_left := by decide +kernel

private def box19941_16_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram40_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram40_right : Option (Grid 12) := box19941_16_gram40_rightRows.map Grid.ofRows
private theorem box19941_16_gram40_right_eq : splitChild? row19941Orientation.signs box19941_16_gram40_run0 0 0 4 11 (45318166141760) true = box19941_16_gram40_right := by decide +kernel

private theorem box19941_16_gram41_run : box19941_16_gram40_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram40_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram40_left

private def box19941_16_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram40_left 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram41_left : Option (Grid 12) := box19941_16_gram41_leftRows.map Grid.ofRows
private theorem box19941_16_gram41_left_eq : splitChild? row19941Orientation.signs box19941_16_gram40_left 0 0 3 11 (-126123127244602) false = box19941_16_gram41_left := by decide +kernel

private def box19941_16_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram40_left 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram41_right : Option (Grid 12) := box19941_16_gram41_rightRows.map Grid.ofRows
private theorem box19941_16_gram41_right_eq : splitChild? row19941Orientation.signs box19941_16_gram40_left 0 0 3 11 (-126123127244602) true = box19941_16_gram41_right := by decide +kernel

private def box19941_16_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram41_left.bind (run row19941Orientation.signs 4 0x43b081b093b8b031))).map Grid.toRows)
private def box19941_16_gram42_run0 : Option (Grid 12) := box19941_16_gram42_run0Rows.map Grid.ofRows
private theorem box19941_16_gram42_run0_eq : (box19941_16_gram41_left.bind (run row19941Orientation.signs 4 0x43b081b093b8b031)) = box19941_16_gram42_run0 := by decide +kernel

private theorem box19941_16_gram42_run : box19941_16_gram41_left.bind (run row19941Orientation.signs 4 0x43b081b093b8b031) = box19941_16_gram42_run0 :=
  box19941_16_gram42_run0_eq

private def box19941_16_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram42_run0 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram42_left : Option (Grid 12) := box19941_16_gram42_leftRows.map Grid.ofRows
private theorem box19941_16_gram42_left_eq : splitChild? row19941Orientation.signs box19941_16_gram42_run0 0 0 1 11 (33774600269926) false = box19941_16_gram42_left := by decide +kernel

private def box19941_16_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram42_run0 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram42_right : Option (Grid 12) := box19941_16_gram42_rightRows.map Grid.ofRows
private theorem box19941_16_gram42_right_eq : splitChild? row19941Orientation.signs box19941_16_gram42_run0 0 0 1 11 (33774600269926) true = box19941_16_gram42_right := by decide +kernel

private def box19941_16_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram42_left.bind (run row19941Orientation.signs 25 0x4093904390626032324093b863944293b943924393b8b943605264b093b850b44253b94354b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram43_run0 : Option (Grid 12) := box19941_16_gram43_run0Rows.map Grid.ofRows
private theorem box19941_16_gram43_run0_eq : (box19941_16_gram42_left.bind (run row19941Orientation.signs 25 0x4093904390626032324093b863944293b943924393b8b943605264b093b850b44253b94354b143b142b140b1b671b731b031)) = box19941_16_gram43_run0 := by decide +kernel

private theorem box19941_16_gram43_run : box19941_16_gram42_left.bind (run row19941Orientation.signs 25 0x4093904390626032324093b863944293b943924393b8b943605264b093b850b44253b94354b143b142b140b1b671b731b031) = box19941_16_gram43_run0 :=
  box19941_16_gram43_run0_eq

def box19941_16_gram43 : Tree 12 := .close 25 0x4093904390626032324093b863944293b943924393b8b943605264b093b850b44253b94354b143b142b140b1b671b731b031
private theorem box19941_16_gram43_checked : box19941_16_gram43.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram42_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram43_run (by decide +kernel)

private def box19941_16_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram42_right.bind (run row19941Orientation.signs 23 0xb680b640869460526532b671635184b064b061b06052653250b1b6718031652050b481b354b140b1b051b731b031))).map Grid.toRows)
private def box19941_16_gram44_run0 : Option (Grid 12) := box19941_16_gram44_run0Rows.map Grid.ofRows
private theorem box19941_16_gram44_run0_eq : (box19941_16_gram42_right.bind (run row19941Orientation.signs 23 0xb680b640869460526532b671635184b064b061b06052653250b1b6718031652050b481b354b140b1b051b731b031)) = box19941_16_gram44_run0 := by decide +kernel

private theorem box19941_16_gram44_run : box19941_16_gram42_right.bind (run row19941Orientation.signs 23 0xb680b640869460526532b671635184b064b061b06052653250b1b6718031652050b481b354b140b1b051b731b031) = box19941_16_gram44_run0 :=
  box19941_16_gram44_run0_eq

def box19941_16_gram44 : Tree 12 := .close 23 0xb680b640869460526532b671635184b064b061b06052653250b1b6718031652050b481b354b140b1b051b731b031
private theorem box19941_16_gram44_checked : box19941_16_gram44.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram42_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram44_run (by decide +kernel)

def box19941_16_gram42 : Tree 12 := .split 4 0x43b081b093b8b031 1 11 (33774600269926) box19941_16_gram43 box19941_16_gram44
private theorem box19941_16_gram42_checked : box19941_16_gram42.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram41_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram42_run box19941_16_gram42_left_eq box19941_16_gram42_right_eq box19941_16_gram43_checked box19941_16_gram44_checked

private theorem box19941_16_gram45_run : box19941_16_gram41_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram41_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram41_right

private def box19941_16_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram41_right 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram45_left : Option (Grid 12) := box19941_16_gram45_leftRows.map Grid.ofRows
private theorem box19941_16_gram45_left_eq : splitChild? row19941Orientation.signs box19941_16_gram41_right 0 0 1 11 (33774600269926) false = box19941_16_gram45_left := by decide +kernel

private def box19941_16_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram41_right 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram45_right : Option (Grid 12) := box19941_16_gram45_rightRows.map Grid.ofRows
private theorem box19941_16_gram45_right_eq : splitChild? row19941Orientation.signs box19941_16_gram41_right 0 0 1 11 (33774600269926) true = box19941_16_gram45_right := by decide +kernel

private def box19941_16_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram45_left.bind (run row19941Orientation.signs 32 0x904390626052603240b1502121b043909340321093b890b89083b2532153b94392439062b05260526532603242b140b1b941502121b06320321093b8b25342532153b9439243b052605242b153415431502121b0b21093b84253b94354b143b1b031))).map Grid.toRows)
private def box19941_16_gram46_run0 : Option (Grid 12) := box19941_16_gram46_run0Rows.map Grid.ofRows
private theorem box19941_16_gram46_run0_eq : (box19941_16_gram45_left.bind (run row19941Orientation.signs 32 0x904390626052603240b1502121b043909340321093b890b89083b2532153b94392439062b05260526532603242b140b1b941502121b06320321093b8b25342532153b9439243b052605242b153415431502121b0b21093b84253b94354b143b1b031)) = box19941_16_gram46_run0 := by decide +kernel

private def box19941_16_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram46_run0.bind (run row19941Orientation.signs 17 0x904390626052603240b1502121b043909340321093b890b89083b2532153b9439243))).map Grid.toRows)
private def box19941_16_gram46_run32 : Option (Grid 12) := box19941_16_gram46_run32Rows.map Grid.ofRows
private theorem box19941_16_gram46_run32_eq : (box19941_16_gram46_run0.bind (run row19941Orientation.signs 17 0x904390626052603240b1502121b043909340321093b890b89083b2532153b9439243)) = box19941_16_gram46_run32 := by decide +kernel

private theorem box19941_16_gram46_run : box19941_16_gram45_left.bind (run row19941Orientation.signs 49 0x904390626052603240b1502121b043909340321093b890b89083b2532153b94392439062b05260526532603242b140b1b941502121b06320321093b8b25342532153b9439243b052605242b153415431502121b0b21093b84253b94354b143b1b031) = box19941_16_gram46_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x904390626052603240b1502121b043909340321093b890b89083b2532153b94392439062b05260526532603242b140b1b941502121b06320321093b8b25342532153b9439243b052605242b153415431502121b0b21093b84253b94354b143b1b031 box19941_16_gram46_run0_eq (box19941_16_gram46_run32_eq)

def box19941_16_gram46 : Tree 12 := .close 49 0x904390626052603240b1502121b043909340321093b890b89083b2532153b94392439062b05260526532603242b140b1b941502121b06320321093b8b25342532153b9439243b052605242b153415431502121b0b21093b84253b94354b143b1b031
private theorem box19941_16_gram46_checked : box19941_16_gram46.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram45_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram46_run (by decide +kernel)

private def box19941_16_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram45_right.bind (run row19941Orientation.signs 13 0xb45353b1b451435153415431b34043b554b143b140b1b051b031))).map Grid.toRows)
private def box19941_16_gram47_run0 : Option (Grid 12) := box19941_16_gram47_run0Rows.map Grid.ofRows
private theorem box19941_16_gram47_run0_eq : (box19941_16_gram45_right.bind (run row19941Orientation.signs 13 0xb45353b1b451435153415431b34043b554b143b140b1b051b031)) = box19941_16_gram47_run0 := by decide +kernel

private theorem box19941_16_gram47_run : box19941_16_gram45_right.bind (run row19941Orientation.signs 13 0xb45353b1b451435153415431b34043b554b143b140b1b051b031) = box19941_16_gram47_run0 :=
  box19941_16_gram47_run0_eq

def box19941_16_gram47 : Tree 12 := .close 13 0xb45353b1b451435153415431b34043b554b143b140b1b051b031
private theorem box19941_16_gram47_checked : box19941_16_gram47.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram45_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram47_run (by decide +kernel)

def box19941_16_gram45 : Tree 12 := .split 0 0x0 1 11 (33774600269926) box19941_16_gram46 box19941_16_gram47
private theorem box19941_16_gram45_checked : box19941_16_gram45.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram41_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram45_run box19941_16_gram45_left_eq box19941_16_gram45_right_eq box19941_16_gram46_checked box19941_16_gram47_checked

def box19941_16_gram41 : Tree 12 := .split 0 0x0 3 11 (-126123127244602) box19941_16_gram42 box19941_16_gram45
private theorem box19941_16_gram41_checked : box19941_16_gram41.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram40_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram41_run box19941_16_gram41_left_eq box19941_16_gram41_right_eq box19941_16_gram42_checked box19941_16_gram45_checked

private def box19941_16_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram40_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_16_gram48_run0 : Option (Grid 12) := box19941_16_gram48_run0Rows.map Grid.ofRows
private theorem box19941_16_gram48_run0_eq : (box19941_16_gram40_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_16_gram48_run0 := by decide +kernel

private theorem box19941_16_gram48_run : box19941_16_gram40_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_16_gram48_run0 :=
  box19941_16_gram48_run0_eq

private def box19941_16_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram48_run0 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram48_left : Option (Grid 12) := box19941_16_gram48_leftRows.map Grid.ofRows
private theorem box19941_16_gram48_left_eq : splitChild? row19941Orientation.signs box19941_16_gram48_run0 0 0 3 11 (-126123127244602) false = box19941_16_gram48_left := by decide +kernel

private def box19941_16_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram48_run0 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram48_right : Option (Grid 12) := box19941_16_gram48_rightRows.map Grid.ofRows
private theorem box19941_16_gram48_right_eq : splitChild? row19941Orientation.signs box19941_16_gram48_run0 0 0 3 11 (-126123127244602) true = box19941_16_gram48_right := by decide +kernel

private def box19941_16_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram48_left.bind (run row19941Orientation.signs 8 0x85b143b081b093b881b340b1b731b031))).map Grid.toRows)
private def box19941_16_gram49_run0 : Option (Grid 12) := box19941_16_gram49_run0Rows.map Grid.ofRows
private theorem box19941_16_gram49_run0_eq : (box19941_16_gram48_left.bind (run row19941Orientation.signs 8 0x85b143b081b093b881b340b1b731b031)) = box19941_16_gram49_run0 := by decide +kernel

private theorem box19941_16_gram49_run : box19941_16_gram48_left.bind (run row19941Orientation.signs 8 0x85b143b081b093b881b340b1b731b031) = box19941_16_gram49_run0 :=
  box19941_16_gram49_run0_eq

private def box19941_16_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram49_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram49_left : Option (Grid 12) := box19941_16_gram49_leftRows.map Grid.ofRows
private theorem box19941_16_gram49_left_eq : splitChild? row19941Orientation.signs box19941_16_gram49_run0 0 0 4 11 (56861732013594) false = box19941_16_gram49_left := by decide +kernel

private def box19941_16_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram49_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram49_right : Option (Grid 12) := box19941_16_gram49_rightRows.map Grid.ofRows
private theorem box19941_16_gram49_right_eq : splitChild? row19941Orientation.signs box19941_16_gram49_run0 0 0 4 11 (56861732013594) true = box19941_16_gram49_right := by decide +kernel

private theorem box19941_16_gram50_run : box19941_16_gram49_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram49_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram49_left

private def box19941_16_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram49_left 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram50_left : Option (Grid 12) := box19941_16_gram50_leftRows.map Grid.ofRows
private theorem box19941_16_gram50_left_eq : splitChild? row19941Orientation.signs box19941_16_gram49_left 0 0 1 11 (33774600269926) false = box19941_16_gram50_left := by decide +kernel

private def box19941_16_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram49_left 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram50_right : Option (Grid 12) := box19941_16_gram50_rightRows.map Grid.ofRows
private theorem box19941_16_gram50_right_eq : splitChild? row19941Orientation.signs box19941_16_gram49_left 0 0 1 11 (33774600269926) true = box19941_16_gram50_right := by decide +kernel

private def box19941_16_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram50_left.bind (run row19941Orientation.signs 32 0x906292769785609487b39543924390439062603272b142b1b7a1903164b0b240324075ba93b891b471b3b94392436052a5b185b1b7a16571954161b093b8a1b450b4918484b381b34253b94354b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_16_gram51_run0 : Option (Grid 12) := box19941_16_gram51_run0Rows.map Grid.ofRows
private theorem box19941_16_gram51_run0_eq : (box19941_16_gram50_left.bind (run row19941Orientation.signs 32 0x906292769785609487b39543924390439062603272b142b1b7a1903164b0b240324075ba93b891b471b3b94392436052a5b185b1b7a16571954161b093b8a1b450b4918484b381b34253b94354b143b142b140b1b671b731b031)) = box19941_16_gram51_run0 := by decide +kernel

private def box19941_16_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram51_run0.bind (run row19941Orientation.signs 13 0x906292769785609487b39543924390439062603272b142b1b7a1))).map Grid.toRows)
private def box19941_16_gram51_run32 : Option (Grid 12) := box19941_16_gram51_run32Rows.map Grid.ofRows
private theorem box19941_16_gram51_run32_eq : (box19941_16_gram51_run0.bind (run row19941Orientation.signs 13 0x906292769785609487b39543924390439062603272b142b1b7a1)) = box19941_16_gram51_run32 := by decide +kernel

private theorem box19941_16_gram51_run : box19941_16_gram50_left.bind (run row19941Orientation.signs 45 0x906292769785609487b39543924390439062603272b142b1b7a1903164b0b240324075ba93b891b471b3b94392436052a5b185b1b7a16571954161b093b8a1b450b4918484b381b34253b94354b143b142b140b1b671b731b031) = box19941_16_gram51_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x906292769785609487b39543924390439062603272b142b1b7a1903164b0b240324075ba93b891b471b3b94392436052a5b185b1b7a16571954161b093b8a1b450b4918484b381b34253b94354b143b142b140b1b671b731b031 box19941_16_gram51_run0_eq (box19941_16_gram51_run32_eq)

def box19941_16_gram51 : Tree 12 := .close 45 0x906292769785609487b39543924390439062603272b142b1b7a1903164b0b240324075ba93b891b471b3b94392436052a5b185b1b7a16571954161b093b8a1b450b4918484b381b34253b94354b143b142b140b1b671b731b031
private theorem box19941_16_gram51_checked : box19941_16_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram51_run (by decide +kernel)

private def box19941_16_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram50_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b640b6526052653250b1b67163515341803164b061b06520b21050b481b354b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_16_gram52_run0 : Option (Grid 12) := box19941_16_gram52_run0Rows.map Grid.ofRows
private theorem box19941_16_gram52_run0_eq : (box19941_16_gram50_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b640b6526052653250b1b67163515341803164b061b06520b21050b481b354b143b140b1b671b051b731b031)) = box19941_16_gram52_run0 := by decide +kernel

private theorem box19941_16_gram52_run : box19941_16_gram50_right.bind (run row19941Orientation.signs 30 0x849686946453653263b186b084b061b0b640b6526052653250b1b67163515341803164b061b06520b21050b481b354b143b140b1b671b051b731b031) = box19941_16_gram52_run0 :=
  box19941_16_gram52_run0_eq

def box19941_16_gram52 : Tree 12 := .close 30 0x849686946453653263b186b084b061b0b640b6526052653250b1b67163515341803164b061b06520b21050b481b354b143b140b1b671b051b731b031
private theorem box19941_16_gram52_checked : box19941_16_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram52_run (by decide +kernel)

def box19941_16_gram50 : Tree 12 := .split 0 0x0 1 11 (33774600269926) box19941_16_gram51 box19941_16_gram52
private theorem box19941_16_gram50_checked : box19941_16_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram50_run box19941_16_gram50_left_eq box19941_16_gram50_right_eq box19941_16_gram51_checked box19941_16_gram52_checked

private def box19941_16_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram49_right.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375817365326375653285b76375653263756532632075ba87b371b3b0736052b7a1657150b471b3b073a5b170b1b7a1a1b454b1))).map Grid.toRows)
private def box19941_16_gram53_run0 : Option (Grid 12) := box19941_16_gram53_run0Rows.map Grid.ofRows
private theorem box19941_16_gram53_run0_eq : (box19941_16_gram49_right.bind (run row19941Orientation.signs 32 0x63756153615265326375653263756532637565326375817365326375653285b76375653263756532632075ba87b371b3b0736052b7a1657150b471b3b073a5b170b1b7a1a1b454b1)) = box19941_16_gram53_run0 := by decide +kernel

private def box19941_16_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram53_run0.bind (run row19941Orientation.signs 4 0x6375615361526532))).map Grid.toRows)
private def box19941_16_gram53_run32 : Option (Grid 12) := box19941_16_gram53_run32Rows.map Grid.ofRows
private theorem box19941_16_gram53_run32_eq : (box19941_16_gram53_run0.bind (run row19941Orientation.signs 4 0x6375615361526532)) = box19941_16_gram53_run32 := by decide +kernel

private theorem box19941_16_gram53_run : box19941_16_gram49_right.bind (run row19941Orientation.signs 36 0x63756153615265326375653263756532637565326375817365326375653285b76375653263756532632075ba87b371b3b0736052b7a1657150b471b3b073a5b170b1b7a1a1b454b1) = box19941_16_gram53_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x63756153615265326375653263756532637565326375817365326375653285b76375653263756532632075ba87b371b3b0736052b7a1657150b471b3b073a5b170b1b7a1a1b454b1 box19941_16_gram53_run0_eq (box19941_16_gram53_run32_eq)

private def box19941_16_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram53_run32 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram53_left : Option (Grid 12) := box19941_16_gram53_leftRows.map Grid.ofRows
private theorem box19941_16_gram53_left_eq : splitChild? row19941Orientation.signs box19941_16_gram53_run32 0 0 1 11 (33774600269926) false = box19941_16_gram53_left := by decide +kernel

private def box19941_16_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram53_run32 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram53_right : Option (Grid 12) := box19941_16_gram53_rightRows.map Grid.ofRows
private theorem box19941_16_gram53_right_eq : splitChild? row19941Orientation.signs box19941_16_gram53_run32 0 0 1 11 (33774600269926) true = box19941_16_gram53_right := by decide +kernel

private def box19941_16_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram53_left.bind (run row19941Orientation.signs 32 0x649884968675869487b3653264b1b7a1b6718541324075ba649886756375a1b4869487b384b381b371b3425361536152653285b164b154b143b142b140b1b671b731b031b210))).map Grid.toRows)
private def box19941_16_gram54_run0 : Option (Grid 12) := box19941_16_gram54_run0Rows.map Grid.ofRows
private theorem box19941_16_gram54_run0_eq : (box19941_16_gram53_left.bind (run row19941Orientation.signs 32 0x649884968675869487b3653264b1b7a1b6718541324075ba649886756375a1b4869487b384b381b371b3425361536152653285b164b154b143b142b140b1b671b731b031b210)) = box19941_16_gram54_run0 := by decide +kernel

private def box19941_16_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram54_run0.bind (run row19941Orientation.signs 3 0x649884968675))).map Grid.toRows)
private def box19941_16_gram54_run32 : Option (Grid 12) := box19941_16_gram54_run32Rows.map Grid.ofRows
private theorem box19941_16_gram54_run32_eq : (box19941_16_gram54_run0.bind (run row19941Orientation.signs 3 0x649884968675)) = box19941_16_gram54_run32 := by decide +kernel

private theorem box19941_16_gram54_run : box19941_16_gram53_left.bind (run row19941Orientation.signs 35 0x649884968675869487b3653264b1b7a1b6718541324075ba649886756375a1b4869487b384b381b371b3425361536152653285b164b154b143b142b140b1b671b731b031b210) = box19941_16_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x649884968675869487b3653264b1b7a1b6718541324075ba649886756375a1b4869487b384b381b371b3425361536152653285b164b154b143b142b140b1b671b731b031b210 box19941_16_gram54_run0_eq (box19941_16_gram54_run32_eq)

def box19941_16_gram54 : Tree 12 := .close 35 0x649884968675869487b3653264b1b7a1b6718541324075ba649886756375a1b4869487b384b381b371b3425361536152653285b164b154b143b142b140b1b671b731b031b210
private theorem box19941_16_gram54_checked : box19941_16_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram54_run (by decide +kernel)

private def box19941_16_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram53_right.bind (run row19941Orientation.signs 12 0x64988496867575b4869487b384b3645374b154b143b1b7a1))).map Grid.toRows)
private def box19941_16_gram55_run0 : Option (Grid 12) := box19941_16_gram55_run0Rows.map Grid.ofRows
private theorem box19941_16_gram55_run0_eq : (box19941_16_gram53_right.bind (run row19941Orientation.signs 12 0x64988496867575b4869487b384b3645374b154b143b1b7a1)) = box19941_16_gram55_run0 := by decide +kernel

private theorem box19941_16_gram55_run : box19941_16_gram53_right.bind (run row19941Orientation.signs 12 0x64988496867575b4869487b384b3645374b154b143b1b7a1) = box19941_16_gram55_run0 :=
  box19941_16_gram55_run0_eq

def box19941_16_gram55 : Tree 12 := .close 12 0x64988496867575b4869487b384b3645374b154b143b1b7a1
private theorem box19941_16_gram55_checked : box19941_16_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram55_run (by decide +kernel)

def box19941_16_gram53 : Tree 12 := .split 36 0x63756153615265326375653263756532637565326375817365326375653285b76375653263756532632075ba87b371b3b0736052b7a1657150b471b3b073a5b170b1b7a1a1b454b1 1 11 (33774600269926) box19941_16_gram54 box19941_16_gram55
private theorem box19941_16_gram53_checked : box19941_16_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram53_run box19941_16_gram53_left_eq box19941_16_gram53_right_eq box19941_16_gram54_checked box19941_16_gram55_checked

def box19941_16_gram49 : Tree 12 := .split 8 0x85b143b081b093b881b340b1b731b031 4 11 (56861732013594) box19941_16_gram50 box19941_16_gram53
private theorem box19941_16_gram49_checked : box19941_16_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram48_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram49_run box19941_16_gram49_left_eq box19941_16_gram49_right_eq box19941_16_gram50_checked box19941_16_gram53_checked

private def box19941_16_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram48_right.bind (run row19941Orientation.signs 3 0x814384b343b1))).map Grid.toRows)
private def box19941_16_gram56_run0 : Option (Grid 12) := box19941_16_gram56_run0Rows.map Grid.ofRows
private theorem box19941_16_gram56_run0_eq : (box19941_16_gram48_right.bind (run row19941Orientation.signs 3 0x814384b343b1)) = box19941_16_gram56_run0 := by decide +kernel

private theorem box19941_16_gram56_run : box19941_16_gram48_right.bind (run row19941Orientation.signs 3 0x814384b343b1) = box19941_16_gram56_run0 :=
  box19941_16_gram56_run0_eq

private def box19941_16_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram56_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram56_left : Option (Grid 12) := box19941_16_gram56_leftRows.map Grid.ofRows
private theorem box19941_16_gram56_left_eq : splitChild? row19941Orientation.signs box19941_16_gram56_run0 0 0 4 11 (56861732013594) false = box19941_16_gram56_left := by decide +kernel

private def box19941_16_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram56_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram56_right : Option (Grid 12) := box19941_16_gram56_rightRows.map Grid.ofRows
private theorem box19941_16_gram56_right_eq : splitChild? row19941Orientation.signs box19941_16_gram56_run0 0 0 4 11 (56861732013594) true = box19941_16_gram56_right := by decide +kernel

private def box19941_16_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram56_left.bind (run row19941Orientation.signs 1 0x6571))).map Grid.toRows)
private def box19941_16_gram57_run0 : Option (Grid 12) := box19941_16_gram57_run0Rows.map Grid.ofRows
private theorem box19941_16_gram57_run0_eq : (box19941_16_gram56_left.bind (run row19941Orientation.signs 1 0x6571)) = box19941_16_gram57_run0 := by decide +kernel

private theorem box19941_16_gram57_run : box19941_16_gram56_left.bind (run row19941Orientation.signs 1 0x6571) = box19941_16_gram57_run0 :=
  box19941_16_gram57_run0_eq

private def box19941_16_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram57_run0 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram57_left : Option (Grid 12) := box19941_16_gram57_leftRows.map Grid.ofRows
private theorem box19941_16_gram57_left_eq : splitChild? row19941Orientation.signs box19941_16_gram57_run0 0 0 1 11 (33774600269926) false = box19941_16_gram57_left := by decide +kernel

private def box19941_16_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram57_run0 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram57_right : Option (Grid 12) := box19941_16_gram57_rightRows.map Grid.ofRows
private theorem box19941_16_gram57_right_eq : splitChild? row19941Orientation.signs box19941_16_gram57_run0 0 0 1 11 (33774600269926) true = box19941_16_gram57_right := by decide +kernel

private def box19941_16_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram57_left.bind (run row19941Orientation.signs 32 0x209692769785609487b39543924390439062953272b140b1903121b06430632075ba93b8b94395439243b05260526532b7a185415341504154316320b210a1b450b49384918484b381b342536052a5b154b143b150b140b1b731b031))).map Grid.toRows)
private def box19941_16_gram58_run0 : Option (Grid 12) := box19941_16_gram58_run0Rows.map Grid.ofRows
private theorem box19941_16_gram58_run0_eq : (box19941_16_gram57_left.bind (run row19941Orientation.signs 32 0x209692769785609487b39543924390439062953272b140b1903121b06430632075ba93b8b94395439243b05260526532b7a185415341504154316320b210a1b450b49384918484b381b342536052a5b154b143b150b140b1b731b031)) = box19941_16_gram58_run0 := by decide +kernel

private def box19941_16_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram58_run0.bind (run row19941Orientation.signs 14 0x209692769785609487b39543924390439062953272b140b1903121b0))).map Grid.toRows)
private def box19941_16_gram58_run32 : Option (Grid 12) := box19941_16_gram58_run32Rows.map Grid.ofRows
private theorem box19941_16_gram58_run32_eq : (box19941_16_gram58_run0.bind (run row19941Orientation.signs 14 0x209692769785609487b39543924390439062953272b140b1903121b0)) = box19941_16_gram58_run32 := by decide +kernel

private theorem box19941_16_gram58_run : box19941_16_gram57_left.bind (run row19941Orientation.signs 46 0x209692769785609487b39543924390439062953272b140b1903121b06430632075ba93b8b94395439243b05260526532b7a185415341504154316320b210a1b450b49384918484b381b342536052a5b154b143b150b140b1b731b031) = box19941_16_gram58_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0x209692769785609487b39543924390439062953272b140b1903121b06430632075ba93b8b94395439243b05260526532b7a185415341504154316320b210a1b450b49384918484b381b342536052a5b154b143b150b140b1b731b031 box19941_16_gram58_run0_eq (box19941_16_gram58_run32_eq)

def box19941_16_gram58 : Tree 12 := .close 46 0x209692769785609487b39543924390439062953272b140b1903121b06430632075ba93b8b94395439243b05260526532b7a185415341504154316320b210a1b450b49384918484b381b342536052a5b154b143b150b140b1b731b031
private theorem box19941_16_gram58_checked : box19941_16_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram58_run (by decide +kernel)

private def box19941_16_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram57_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031))).map Grid.toRows)
private def box19941_16_gram59_run0 : Option (Grid 12) := box19941_16_gram59_run0Rows.map Grid.ofRows
private theorem box19941_16_gram59_run0_eq : (box19941_16_gram57_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031)) = box19941_16_gram59_run0 := by decide +kernel

private theorem box19941_16_gram59_run : box19941_16_gram57_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031) = box19941_16_gram59_run0 :=
  box19941_16_gram59_run0_eq

def box19941_16_gram59 : Tree 12 := .close 7 0x403143b043b554b140b1b051b031
private theorem box19941_16_gram59_checked : box19941_16_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram59_run (by decide +kernel)

def box19941_16_gram57 : Tree 12 := .split 1 0x6571 1 11 (33774600269926) box19941_16_gram58 box19941_16_gram59
private theorem box19941_16_gram57_checked : box19941_16_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram57_run box19941_16_gram57_left_eq box19941_16_gram57_right_eq box19941_16_gram58_checked box19941_16_gram59_checked

private theorem box19941_16_gram60_run : box19941_16_gram56_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram56_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram56_right

private def box19941_16_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram56_right 0 0 1 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram60_left : Option (Grid 12) := box19941_16_gram60_leftRows.map Grid.ofRows
private theorem box19941_16_gram60_left_eq : splitChild? row19941Orientation.signs box19941_16_gram56_right 0 0 1 11 (33774600269926) false = box19941_16_gram60_left := by decide +kernel

private def box19941_16_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram56_right 0 0 1 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram60_right : Option (Grid 12) := box19941_16_gram60_rightRows.map Grid.ofRows
private theorem box19941_16_gram60_right_eq : splitChild? row19941Orientation.signs box19941_16_gram56_right 0 0 1 11 (33774600269926) true = box19941_16_gram60_right := by decide +kernel

private def box19941_16_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram60_left.bind (run row19941Orientation.signs 32 0x21b721a772969276978587b395439243a2b172b142b1b7a121b0321075ba93b871b3b2534253b943b052a5b1b7a1954185415341543121b0b210a1b4938484b381b3914354b143b1b731b031))).map Grid.toRows)
private def box19941_16_gram61_run0 : Option (Grid 12) := box19941_16_gram61_run0Rows.map Grid.ofRows
private theorem box19941_16_gram61_run0_eq : (box19941_16_gram60_left.bind (run row19941Orientation.signs 32 0x21b721a772969276978587b395439243a2b172b142b1b7a121b0321075ba93b871b3b2534253b943b052a5b1b7a1954185415341543121b0b210a1b4938484b381b3914354b143b1b731b031)) = box19941_16_gram61_run0 := by decide +kernel

private def box19941_16_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram61_run0.bind (run row19941Orientation.signs 6 0x21b721a772969276978587b3))).map Grid.toRows)
private def box19941_16_gram61_run32 : Option (Grid 12) := box19941_16_gram61_run32Rows.map Grid.ofRows
private theorem box19941_16_gram61_run32_eq : (box19941_16_gram61_run0.bind (run row19941Orientation.signs 6 0x21b721a772969276978587b3)) = box19941_16_gram61_run32 := by decide +kernel

private theorem box19941_16_gram61_run : box19941_16_gram60_left.bind (run row19941Orientation.signs 38 0x21b721a772969276978587b395439243a2b172b142b1b7a121b0321075ba93b871b3b2534253b943b052a5b1b7a1954185415341543121b0b210a1b4938484b381b3914354b143b1b731b031) = box19941_16_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x21b721a772969276978587b395439243a2b172b142b1b7a121b0321075ba93b871b3b2534253b943b052a5b1b7a1954185415341543121b0b210a1b4938484b381b3914354b143b1b731b031 box19941_16_gram61_run0_eq (box19941_16_gram61_run32_eq)

def box19941_16_gram61 : Tree 12 := .close 38 0x21b721a772969276978587b395439243a2b172b142b1b7a121b0321075ba93b871b3b2534253b943b052a5b1b7a1954185415341543121b0b210a1b4938484b381b3914354b143b1b731b031
private theorem box19941_16_gram61_checked : box19941_16_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram61_run (by decide +kernel)

private def box19941_16_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram60_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031))).map Grid.toRows)
private def box19941_16_gram62_run0 : Option (Grid 12) := box19941_16_gram62_run0Rows.map Grid.ofRows
private theorem box19941_16_gram62_run0_eq : (box19941_16_gram60_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031)) = box19941_16_gram62_run0 := by decide +kernel

private theorem box19941_16_gram62_run : box19941_16_gram60_right.bind (run row19941Orientation.signs 7 0x403143b043b554b140b1b051b031) = box19941_16_gram62_run0 :=
  box19941_16_gram62_run0_eq

def box19941_16_gram62 : Tree 12 := .close 7 0x403143b043b554b140b1b051b031
private theorem box19941_16_gram62_checked : box19941_16_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram62_run (by decide +kernel)

def box19941_16_gram60 : Tree 12 := .split 0 0x0 1 11 (33774600269926) box19941_16_gram61 box19941_16_gram62
private theorem box19941_16_gram60_checked : box19941_16_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram56_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram60_run box19941_16_gram60_left_eq box19941_16_gram60_right_eq box19941_16_gram61_checked box19941_16_gram62_checked

def box19941_16_gram56 : Tree 12 := .split 3 0x814384b343b1 4 11 (56861732013594) box19941_16_gram57 box19941_16_gram60
private theorem box19941_16_gram56_checked : box19941_16_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram48_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram56_run box19941_16_gram56_left_eq box19941_16_gram56_right_eq box19941_16_gram57_checked box19941_16_gram60_checked

def box19941_16_gram48 : Tree 12 := .split 2 0x437174b1 3 11 (-126123127244602) box19941_16_gram49 box19941_16_gram56
private theorem box19941_16_gram48_checked : box19941_16_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram40_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram48_run box19941_16_gram48_left_eq box19941_16_gram48_right_eq box19941_16_gram49_checked box19941_16_gram56_checked

def box19941_16_gram40 : Tree 12 := .split 3 0xb652b052b251 4 11 (45318166141760) box19941_16_gram41 box19941_16_gram48
theorem box19941_16_gram40_checked : box19941_16_gram40.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram39_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram40_run box19941_16_gram40_left_eq box19941_16_gram40_right_eq box19941_16_gram41_checked box19941_16_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
