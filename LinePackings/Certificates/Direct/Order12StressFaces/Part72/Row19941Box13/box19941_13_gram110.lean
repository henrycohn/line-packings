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
private theorem box19941_13_gram110_run : box19941_13_gram109_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram109_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram109_left

private def box19941_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram109_left 0 0 3 11 (-126112259280631) false).map Grid.toRows)
private def box19941_13_gram110_left : Option (Grid 12) := box19941_13_gram110_leftRows.map Grid.ofRows
private theorem box19941_13_gram110_left_eq : splitChild? row19941Orientation.signs box19941_13_gram109_left 0 0 3 11 (-126112259280631) false = box19941_13_gram110_left := by decide +kernel

private def box19941_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram109_left 0 0 3 11 (-126112259280631) true).map Grid.toRows)
private def box19941_13_gram110_right : Option (Grid 12) := box19941_13_gram110_rightRows.map Grid.ofRows
private theorem box19941_13_gram110_right_eq : splitChild? row19941Orientation.signs box19941_13_gram109_left 0 0 3 11 (-126112259280631) true = box19941_13_gram110_right := by decide +kernel

private def box19941_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram110_left.bind (run row19941Orientation.signs 12 0x65326520605250b184b071838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_13_gram111_run0 : Option (Grid 12) := box19941_13_gram111_run0Rows.map Grid.ofRows
private theorem box19941_13_gram111_run0_eq : (box19941_13_gram110_left.bind (run row19941Orientation.signs 12 0x65326520605250b184b071838173b073708193b887b381b3)) = box19941_13_gram111_run0 := by decide +kernel

private theorem box19941_13_gram111_run : box19941_13_gram110_left.bind (run row19941Orientation.signs 12 0x65326520605250b184b071838173b073708193b887b381b3) = box19941_13_gram111_run0 :=
  box19941_13_gram111_run0_eq

private def box19941_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram111_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram111_left : Option (Grid 12) := box19941_13_gram111_leftRows.map Grid.ofRows
private theorem box19941_13_gram111_left_eq : splitChild? row19941Orientation.signs box19941_13_gram111_run0 0 0 1 11 (78657869258930) false = box19941_13_gram111_left := by decide +kernel

private def box19941_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram111_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram111_right : Option (Grid 12) := box19941_13_gram111_rightRows.map Grid.ofRows
private theorem box19941_13_gram111_right_eq : splitChild? row19941Orientation.signs box19941_13_gram111_run0 0 0 1 11 (78657869258930) true = box19941_13_gram111_right := by decide +kernel

private def box19941_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram111_left.bind (run row19941Orientation.signs 32 0xb051506260b464b0b6a7a671612060b4b6a7b6546532a67164b06320612060b4b6a7a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_13_gram112_run0 : Option (Grid 12) := box19941_13_gram112_run0Rows.map Grid.ofRows
private theorem box19941_13_gram112_run0_eq : (box19941_13_gram111_left.bind (run row19941Orientation.signs 32 0xb051506260b464b0b6a7a671612060b4b6a7b6546532a67164b06320612060b4b6a7a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731)) = box19941_13_gram112_run0 := by decide +kernel

private def box19941_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram112_run0.bind (run row19941Orientation.signs 9 0xb051506260b464b0b6a7a671612060b4b6a7))).map Grid.toRows)
private def box19941_13_gram112_run32 : Option (Grid 12) := box19941_13_gram112_run32Rows.map Grid.ofRows
private theorem box19941_13_gram112_run32_eq : (box19941_13_gram112_run0.bind (run row19941Orientation.signs 9 0xb051506260b464b0b6a7a671612060b4b6a7)) = box19941_13_gram112_run32 := by decide +kernel

private theorem box19941_13_gram112_run : box19941_13_gram111_left.bind (run row19941Orientation.signs 41 0xb051506260b464b0b6a7a671612060b4b6a7b6546532a67164b06320612060b4b6a7a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731) = box19941_13_gram112_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb051506260b464b0b6a7a671612060b4b6a7b6546532a67164b06320612060b4b6a7a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731 box19941_13_gram112_run0_eq (box19941_13_gram112_run32_eq)

private def box19941_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram112_run32 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram112_left : Option (Grid 12) := box19941_13_gram112_leftRows.map Grid.ofRows
private theorem box19941_13_gram112_left_eq : splitChild? row19941Orientation.signs box19941_13_gram112_run32 0 0 4 11 (32215663721435) false = box19941_13_gram112_left := by decide +kernel

private def box19941_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram112_run32 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram112_right : Option (Grid 12) := box19941_13_gram112_rightRows.map Grid.ofRows
private theorem box19941_13_gram112_right_eq : splitChild? row19941Orientation.signs box19941_13_gram112_run32 0 0 4 11 (32215663721435) true = box19941_13_gram112_right := by decide +kernel

private def box19941_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram112_left.bind (run row19941Orientation.signs 32 0x908480a39062605292b1a051403184b08490b980b94043ba60b49084a8b390625062a0b1a051a34192319031403143bab265a5b4a3b4a1b460b49184b65484b0))).map Grid.toRows)
private def box19941_13_gram113_run0 : Option (Grid 12) := box19941_13_gram113_run0Rows.map Grid.ofRows
private theorem box19941_13_gram113_run0_eq : (box19941_13_gram112_left.bind (run row19941Orientation.signs 32 0x908480a39062605292b1a051403184b08490b980b94043ba60b49084a8b390625062a0b1a051a34192319031403143bab265a5b4a3b4a1b460b49184b65484b0)) = box19941_13_gram113_run0 := by decide +kernel

private theorem box19941_13_gram113_run : box19941_13_gram112_left.bind (run row19941Orientation.signs 32 0x908480a39062605292b1a051403184b08490b980b94043ba60b49084a8b390625062a0b1a051a34192319031403143bab265a5b4a3b4a1b460b49184b65484b0) = box19941_13_gram113_run0 :=
  box19941_13_gram113_run0_eq

def box19941_13_gram113 : Tree 12 := .close 32 0x908480a39062605292b1a051403184b08490b980b94043ba60b49084a8b390625062a0b1a051a34192319031403143bab265a5b4a3b4a1b460b49184b65484b0
private theorem box19941_13_gram113_checked : box19941_13_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram113_run (by decide +kernel)

private def box19941_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram112_right.bind (run row19941Orientation.signs 32 0x908480b39062605292b1b05184b08490b980b9406520b26560b491849084b654b05480a3906250626052a0b1a051a3419231903184b06520a5b4a1b460b49184b65454b140b184b064b0))).map Grid.toRows)
private def box19941_13_gram114_run0 : Option (Grid 12) := box19941_13_gram114_run0Rows.map Grid.ofRows
private theorem box19941_13_gram114_run0_eq : (box19941_13_gram112_right.bind (run row19941Orientation.signs 32 0x908480b39062605292b1b05184b08490b980b9406520b26560b491849084b654b05480a3906250626052a0b1a051a3419231903184b06520a5b4a1b460b49184b65454b140b184b064b0)) = box19941_13_gram114_run0 := by decide +kernel

private def box19941_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram114_run0.bind (run row19941Orientation.signs 5 0x908480b39062605292b1))).map Grid.toRows)
private def box19941_13_gram114_run32 : Option (Grid 12) := box19941_13_gram114_run32Rows.map Grid.ofRows
private theorem box19941_13_gram114_run32_eq : (box19941_13_gram114_run0.bind (run row19941Orientation.signs 5 0x908480b39062605292b1)) = box19941_13_gram114_run32 := by decide +kernel

private theorem box19941_13_gram114_run : box19941_13_gram112_right.bind (run row19941Orientation.signs 37 0x908480b39062605292b1b05184b08490b980b9406520b26560b491849084b654b05480a3906250626052a0b1a051a3419231903184b06520a5b4a1b460b49184b65454b140b184b064b0) = box19941_13_gram114_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x908480b39062605292b1b05184b08490b980b9406520b26560b491849084b654b05480a3906250626052a0b1a051a3419231903184b06520a5b4a1b460b49184b65454b140b184b064b0 box19941_13_gram114_run0_eq (box19941_13_gram114_run32_eq)

def box19941_13_gram114 : Tree 12 := .close 37 0x908480b39062605292b1b05184b08490b980b9406520b26560b491849084b654b05480a3906250626052a0b1a051a3419231903184b06520a5b4a1b460b49184b65454b140b184b064b0
private theorem box19941_13_gram114_checked : box19941_13_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram114_run (by decide +kernel)

def box19941_13_gram112 : Tree 12 := .split 41 0xb051506260b464b0b6a7a671612060b4b6a7b6546532a67164b06320612060b4b6a7a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731 4 11 (32215663721435) box19941_13_gram113 box19941_13_gram114
private theorem box19941_13_gram112_checked : box19941_13_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram112_run box19941_13_gram112_left_eq box19941_13_gram112_right_eq box19941_13_gram113_checked box19941_13_gram114_checked

private def box19941_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram111_right.bind (run row19941Orientation.signs 25 0x809480739062605292b150b1b9816081b97186718731b231903184b0918481b371b380b370b3b073615353b1b251b731b031))).map Grid.toRows)
private def box19941_13_gram115_run0 : Option (Grid 12) := box19941_13_gram115_run0Rows.map Grid.ofRows
private theorem box19941_13_gram115_run0_eq : (box19941_13_gram111_right.bind (run row19941Orientation.signs 25 0x809480739062605292b150b1b9816081b97186718731b231903184b0918481b371b380b370b3b073615353b1b251b731b031)) = box19941_13_gram115_run0 := by decide +kernel

private theorem box19941_13_gram115_run : box19941_13_gram111_right.bind (run row19941Orientation.signs 25 0x809480739062605292b150b1b9816081b97186718731b231903184b0918481b371b380b370b3b073615353b1b251b731b031) = box19941_13_gram115_run0 :=
  box19941_13_gram115_run0_eq

def box19941_13_gram115 : Tree 12 := .close 25 0x809480739062605292b150b1b9816081b97186718731b231903184b0918481b371b380b370b3b073615353b1b251b731b031
private theorem box19941_13_gram115_checked : box19941_13_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram115_run (by decide +kernel)

def box19941_13_gram111 : Tree 12 := .split 12 0x65326520605250b184b071838173b073708193b887b381b3 1 11 (78657869258930) box19941_13_gram112 box19941_13_gram115
private theorem box19941_13_gram111_checked : box19941_13_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram111_run box19941_13_gram111_left_eq box19941_13_gram111_right_eq box19941_13_gram112_checked box19941_13_gram115_checked

private def box19941_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram110_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3))).map Grid.toRows)
private def box19941_13_gram116_run0 : Option (Grid 12) := box19941_13_gram116_run0Rows.map Grid.ofRows
private theorem box19941_13_gram116_run0_eq : (box19941_13_gram110_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3)) = box19941_13_gram116_run0 := by decide +kernel

private theorem box19941_13_gram116_run : box19941_13_gram110_right.bind (run row19941Orientation.signs 5 0x8173b073708187b381b3) = box19941_13_gram116_run0 :=
  box19941_13_gram116_run0_eq

private def box19941_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram116_run0 0 0 1 11 (78657869258930) false).map Grid.toRows)
private def box19941_13_gram116_left : Option (Grid 12) := box19941_13_gram116_leftRows.map Grid.ofRows
private theorem box19941_13_gram116_left_eq : splitChild? row19941Orientation.signs box19941_13_gram116_run0 0 0 1 11 (78657869258930) false = box19941_13_gram116_left := by decide +kernel

private def box19941_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram116_run0 0 0 1 11 (78657869258930) true).map Grid.toRows)
private def box19941_13_gram116_right : Option (Grid 12) := box19941_13_gram116_rightRows.map Grid.ofRows
private theorem box19941_13_gram116_right_eq : splitChild? row19941Orientation.signs box19941_13_gram116_run0 0 0 1 11 (78657869258930) true = box19941_13_gram116_right := by decide +kernel

private def box19941_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram116_left.bind (run row19941Orientation.signs 32 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0b7306320b6a740b1b671a671612060b4b0736052653250b140b1b671435164b0b73063206120a1b470b3b073b652605254b170b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_13_gram117_run0 : Option (Grid 12) := box19941_13_gram117_run0Rows.map Grid.ofRows
private theorem box19941_13_gram117_run0_eq : (box19941_13_gram116_left.bind (run row19941Orientation.signs 32 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0b7306320b6a740b1b671a671612060b4b0736052653250b140b1b671435164b0b73063206120a1b470b3b073b652605254b170b150b140b1b671b251b051b731)) = box19941_13_gram117_run0 := by decide +kernel

private def box19941_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram117_run0.bind (run row19941Orientation.signs 32 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0))).map Grid.toRows)
private def box19941_13_gram117_run32 : Option (Grid 12) := box19941_13_gram117_run32Rows.map Grid.ofRows
private theorem box19941_13_gram117_run32_eq : (box19941_13_gram117_run0.bind (run row19941Orientation.signs 32 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0)) = box19941_13_gram117_run32 := by decide +kernel

private def box19941_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram117_run32.bind (run row19941Orientation.signs 10 0xb68060b4869464b0b6a7b671a671612060b464b0))).map Grid.toRows)
private def box19941_13_gram117_run64 : Option (Grid 12) := box19941_13_gram117_run64Rows.map Grid.ofRows
private theorem box19941_13_gram117_run64_eq : (box19941_13_gram117_run32.bind (run row19941Orientation.signs 10 0xb68060b4869464b0b6a7b671a671612060b464b0)) = box19941_13_gram117_run64 := by decide +kernel

private theorem box19941_13_gram117_run : box19941_13_gram116_left.bind (run row19941Orientation.signs 74 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0b7306320b6a740b1b671a671612060b4b0736052653250b140b1b671435164b0b73063206120a1b470b3b073b652605254b170b150b140b1b671b251b051b731) = box19941_13_gram117_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0b7306320b6a740b1b671a671612060b4b0736052653250b140b1b671435164b0b73063206120a1b470b3b073b652605254b170b150b140b1b671b251b051b731 box19941_13_gram117_run0_eq (run_from_eq row19941Orientation.signs 32 10 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0 box19941_13_gram117_run32_eq (box19941_13_gram117_run64_eq))

private def box19941_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram117_run64 0 0 4 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram117_left : Option (Grid 12) := box19941_13_gram117_leftRows.map Grid.ofRows
private theorem box19941_13_gram117_left_eq : splitChild? row19941Orientation.signs box19941_13_gram117_run64 0 0 4 11 (32215663721435) false = box19941_13_gram117_left := by decide +kernel

private def box19941_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram117_run64 0 0 4 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram117_right : Option (Grid 12) := box19941_13_gram117_rightRows.map Grid.ofRows
private theorem box19941_13_gram117_right_eq : splitChild? row19941Orientation.signs box19941_13_gram117_run64 0 0 4 11 (32215663721435) true = box19941_13_gram117_right := by decide +kernel

private def box19941_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram117_left.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0a630743021306320321043bab6a79384b654a8b3a0b3b7a32153a0b1a6714351a051a34153414031612074ba43baa2b5a5b4a3b4a1b460b4918454b184b064b0))).map Grid.toRows)
private def box19941_13_gram118_run0 : Option (Grid 12) := box19941_13_gram118_run0Rows.map Grid.ofRows
private theorem box19941_13_gram118_run0_eq : (box19941_13_gram117_left.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0a630743021306320321043bab6a79384b654a8b3a0b3b7a32153a0b1a6714351a051a34153414031612074ba43baa2b5a5b4a3b4a1b460b4918454b184b064b0)) = box19941_13_gram118_run0 := by decide +kernel

private def box19941_13_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram118_run0.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0))).map Grid.toRows)
private def box19941_13_gram118_run32 : Option (Grid 12) := box19941_13_gram118_run32Rows.map Grid.ofRows
private theorem box19941_13_gram118_run32_eq : (box19941_13_gram118_run0.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0)) = box19941_13_gram118_run32 := by decide +kernel

private def box19941_13_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram118_run32.bind (run row19941Orientation.signs 5 0x908480a3a06390626052))).map Grid.toRows)
private def box19941_13_gram118_run64 : Option (Grid 12) := box19941_13_gram118_run64Rows.map Grid.ofRows
private theorem box19941_13_gram118_run64_eq : (box19941_13_gram118_run32.bind (run row19941Orientation.signs 5 0x908480a3a06390626052)) = box19941_13_gram118_run64 := by decide +kernel

private theorem box19941_13_gram118_run : box19941_13_gram117_left.bind (run row19941Orientation.signs 69 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0a630743021306320321043bab6a79384b654a8b3a0b3b7a32153a0b1a6714351a051a34153414031612074ba43baa2b5a5b4a3b4a1b460b4918454b184b064b0) = box19941_13_gram118_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0a630743021306320321043bab6a79384b654a8b3a0b3b7a32153a0b1a6714351a051a34153414031612074ba43baa2b5a5b4a3b4a1b460b4918454b184b064b0 box19941_13_gram118_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0 box19941_13_gram118_run32_eq (box19941_13_gram118_run64_eq))

def box19941_13_gram118 : Tree 12 := .close 69 0x908480a3a06390626052653292b150b184b063b0b980b680b940b240b6a7429692869076b26560b48694918490849764b654a8b3b7a382a380a3b073a2536532a3419031403184b064b0a630743021306320321043bab6a79384b654a8b3a0b3b7a32153a0b1a6714351a051a34153414031612074ba43baa2b5a5b4a3b4a1b460b4918454b184b064b0
private theorem box19941_13_gram118_checked : box19941_13_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram118_run (by decide +kernel)

private def box19941_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram117_right.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b063b043b061b097a661b460b4a964b654a654b0545062653264b063b0b630b6a7637560b464b0a630b6a7a653a051a34175baa5b4a1b49184b65454b140b184b0))).map Grid.toRows)
private def box19941_13_gram119_run0 : Option (Grid 12) := box19941_13_gram119_run0Rows.map Grid.ofRows
private theorem box19941_13_gram119_run0_eq : (box19941_13_gram117_right.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b063b043b061b097a661b460b4a964b654a654b0545062653264b063b0b630b6a7637560b464b0a630b6a7a653a051a34175baa5b4a1b49184b65454b140b184b0)) = box19941_13_gram119_run0 := by decide +kernel

private def box19941_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram119_run0.bind (run row19941Orientation.signs 15 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b0))).map Grid.toRows)
private def box19941_13_gram119_run32 : Option (Grid 12) := box19941_13_gram119_run32Rows.map Grid.ofRows
private theorem box19941_13_gram119_run32_eq : (box19941_13_gram119_run0.bind (run row19941Orientation.signs 15 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b0)) = box19941_13_gram119_run32 := by decide +kernel

private theorem box19941_13_gram119_run : box19941_13_gram117_right.bind (run row19941Orientation.signs 47 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b063b043b061b097a661b460b4a964b654a654b0545062653264b063b0b630b6a7637560b464b0a630b6a7a653a051a34175baa5b4a1b49184b65454b140b184b0) = box19941_13_gram119_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b063b043b061b097a661b460b4a964b654a654b0545062653264b063b0b630b6a7637560b464b0a630b6a7a653a051a34175baa5b4a1b49184b65454b140b184b0 box19941_13_gram119_run0_eq (box19941_13_gram119_run32_eq)

def box19941_13_gram119 : Tree 12 := .close 47 0x908480a3a06390626052653240b1927197617261b051a051a341a8b084b063b043b061b097a661b460b4a964b654a654b0545062653264b063b0b630b6a7637560b464b0a630b6a7a653a051a34175baa5b4a1b49184b65454b140b184b0
private theorem box19941_13_gram119_checked : box19941_13_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram119_run (by decide +kernel)

def box19941_13_gram117 : Tree 12 := .split 74 0xb68060b4869464b0b6a7b671a671612060b464b0b6a7b0736052653250b140b1b671a67184b0b7306320612060b4b0736052653250b140b1b67164b0b7306320b6a7a671612060b4b0736052653250b1b67164b0b7306320b6a740b1b671a671612060b4b0736052653250b140b1b671435164b0b73063206120a1b470b3b073b652605254b170b150b140b1b671b251b051b731 4 11 (32215663721435) box19941_13_gram118 box19941_13_gram119
private theorem box19941_13_gram117_checked : box19941_13_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram117_run box19941_13_gram117_left_eq box19941_13_gram117_right_eq box19941_13_gram118_checked box19941_13_gram119_checked

private def box19941_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram116_right.bind (run row19941Orientation.signs 32 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4a0b3a0b16320b6a7a073b671a671a3414231403184b064b0612043ba6052653250b1b67143516320a1b4a1b370b3b073b652605254b170b150b1b251b051b731))).map Grid.toRows)
private def box19941_13_gram120_run0 : Option (Grid 12) := box19941_13_gram120_run0Rows.map Grid.ofRows
private theorem box19941_13_gram120_run0_eq : (box19941_13_gram116_right.bind (run row19941Orientation.signs 32 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4a0b3a0b16320b6a7a073b671a671a3414231403184b064b0612043ba6052653250b1b67143516320a1b4a1b370b3b073b652605254b170b150b1b251b051b731)) = box19941_13_gram120_run0 := by decide +kernel

private def box19941_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram120_run0.bind (run row19941Orientation.signs 22 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4))).map Grid.toRows)
private def box19941_13_gram120_run32 : Option (Grid 12) := box19941_13_gram120_run32Rows.map Grid.ofRows
private theorem box19941_13_gram120_run32_eq : (box19941_13_gram120_run0.bind (run row19941Orientation.signs 22 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4)) = box19941_13_gram120_run32 := by decide +kernel

private theorem box19941_13_gram120_run : box19941_13_gram116_right.bind (run row19941Orientation.signs 54 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4a0b3a0b16320b6a7a073b671a671a3414231403184b064b0612043ba6052653250b1b67143516320a1b4a1b370b3b073b652605254b170b150b1b251b051b731) = box19941_13_gram120_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4a0b3a0b16320b6a7a073b671a671a3414231403184b064b0612043ba6052653250b1b67143516320a1b4a1b370b3b073b652605254b170b150b1b251b051b731 box19941_13_gram120_run0_eq (box19941_13_gram120_run32_eq)

def box19941_13_gram120 : Tree 12 := .close 54 0x80949062405250424296926595646532954164b063b0b63060b49184b65460526532b6a764b0a630a0b460b4a0b3a0b16320b6a7a073b671a671a3414231403184b064b0612043ba6052653250b1b67143516320a1b4a1b370b3b073b652605254b170b150b1b251b051b731
private theorem box19941_13_gram120_checked : box19941_13_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram120_run (by decide +kernel)

def box19941_13_gram116 : Tree 12 := .split 5 0x8173b073708187b381b3 1 11 (78657869258930) box19941_13_gram117 box19941_13_gram120
private theorem box19941_13_gram116_checked : box19941_13_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram116_run box19941_13_gram116_left_eq box19941_13_gram116_right_eq box19941_13_gram117_checked box19941_13_gram120_checked

def box19941_13_gram110 : Tree 12 := .split 0 0x0 3 11 (-126112259280631) box19941_13_gram111 box19941_13_gram116
theorem box19941_13_gram110_checked : box19941_13_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram110_run box19941_13_gram110_left_eq box19941_13_gram110_right_eq box19941_13_gram111_checked box19941_13_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
