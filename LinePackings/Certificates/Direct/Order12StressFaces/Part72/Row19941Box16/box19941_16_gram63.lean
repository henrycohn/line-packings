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
private theorem box19941_16_gram63_run : box19941_16_gram39_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram39_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram39_right

private def box19941_16_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram39_right 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram63_left : Option (Grid 12) := box19941_16_gram63_leftRows.map Grid.ofRows
private theorem box19941_16_gram63_left_eq : splitChild? row19941Orientation.signs box19941_16_gram39_right 0 0 4 11 (45318166141760) false = box19941_16_gram63_left := by decide +kernel

private def box19941_16_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram39_right 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram63_right : Option (Grid 12) := box19941_16_gram63_rightRows.map Grid.ofRows
private theorem box19941_16_gram63_right_eq : splitChild? row19941Orientation.signs box19941_16_gram39_right 0 0 4 11 (45318166141760) true = box19941_16_gram63_right := by decide +kernel

private theorem box19941_16_gram64_run : box19941_16_gram63_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram63_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram63_left

private def box19941_16_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram63_left 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram64_left : Option (Grid 12) := box19941_16_gram64_leftRows.map Grid.ofRows
private theorem box19941_16_gram64_left_eq : splitChild? row19941Orientation.signs box19941_16_gram63_left 0 0 1 11 (56861732013594) false = box19941_16_gram64_left := by decide +kernel

private def box19941_16_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram63_left 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram64_right : Option (Grid 12) := box19941_16_gram64_rightRows.map Grid.ofRows
private theorem box19941_16_gram64_right_eq : splitChild? row19941Orientation.signs box19941_16_gram63_left 0 0 1 11 (56861732013594) true = box19941_16_gram64_right := by decide +kernel

private def box19941_16_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram64_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051))).map Grid.toRows)
private def box19941_16_gram65_run0 : Option (Grid 12) := box19941_16_gram65_run0Rows.map Grid.ofRows
private theorem box19941_16_gram65_run0_eq : (box19941_16_gram64_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051)) = box19941_16_gram65_run0 := by decide +kernel

private theorem box19941_16_gram65_run : box19941_16_gram64_left.bind (run row19941Orientation.signs 7 0x43714351b65274b154b1b251b051) = box19941_16_gram65_run0 :=
  box19941_16_gram65_run0_eq

private def box19941_16_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram65_run0 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram65_left : Option (Grid 12) := box19941_16_gram65_leftRows.map Grid.ofRows
private theorem box19941_16_gram65_left_eq : splitChild? row19941Orientation.signs box19941_16_gram65_run0 0 0 3 11 (-126123127244602) false = box19941_16_gram65_left := by decide +kernel

private def box19941_16_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram65_run0 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram65_right : Option (Grid 12) := box19941_16_gram65_rightRows.map Grid.ofRows
private theorem box19941_16_gram65_right_eq : splitChild? row19941Orientation.signs box19941_16_gram65_run0 0 0 3 11 (-126123127244602) true = box19941_16_gram65_right := by decide +kernel

private def box19941_16_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram65_left.bind (run row19941Orientation.signs 32 0x5031502121b05360b260b6406540631061b460b4b064b652605265326351b25164b061b0b6802130321060b48694215360526532b671635184b064b061b0531080b3605250b140b1b6716571b0317183b073708187b381b3b731))).map Grid.toRows)
private def box19941_16_gram66_run0 : Option (Grid 12) := box19941_16_gram66_run0Rows.map Grid.ofRows
private theorem box19941_16_gram66_run0_eq : (box19941_16_gram65_left.bind (run row19941Orientation.signs 32 0x5031502121b05360b260b6406540631061b460b4b064b652605265326351b25164b061b0b6802130321060b48694215360526532b671635184b064b061b0531080b3605250b140b1b6716571b0317183b073708187b381b3b731)) = box19941_16_gram66_run0 := by decide +kernel

private def box19941_16_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram66_run0.bind (run row19941Orientation.signs 13 0x5031502121b05360b260b6406540631061b460b4b064b6526052))).map Grid.toRows)
private def box19941_16_gram66_run32 : Option (Grid 12) := box19941_16_gram66_run32Rows.map Grid.ofRows
private theorem box19941_16_gram66_run32_eq : (box19941_16_gram66_run0.bind (run row19941Orientation.signs 13 0x5031502121b05360b260b6406540631061b460b4b064b6526052)) = box19941_16_gram66_run32 := by decide +kernel

private theorem box19941_16_gram66_run : box19941_16_gram65_left.bind (run row19941Orientation.signs 45 0x5031502121b05360b260b6406540631061b460b4b064b652605265326351b25164b061b0b6802130321060b48694215360526532b671635184b064b061b0531080b3605250b140b1b6716571b0317183b073708187b381b3b731) = box19941_16_gram66_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x5031502121b05360b260b6406540631061b460b4b064b652605265326351b25164b061b0b6802130321060b48694215360526532b671635184b064b061b0531080b3605250b140b1b6716571b0317183b073708187b381b3b731 box19941_16_gram66_run0_eq (box19941_16_gram66_run32_eq)

def box19941_16_gram66 : Tree 12 := .close 45 0x5031502121b05360b260b6406540631061b460b4b064b652605265326351b25164b061b0b6802130321060b48694215360526532b671635184b064b061b0531080b3605250b140b1b6716571b0317183b073708187b381b3b731
private theorem box19941_16_gram66_checked : box19941_16_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram66_run (by decide +kernel)

private def box19941_16_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram65_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1))).map Grid.toRows)
private def box19941_16_gram67_run0 : Option (Grid 12) := box19941_16_gram67_run0Rows.map Grid.ofRows
private theorem box19941_16_gram67_run0_eq : (box19941_16_gram65_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1)) = box19941_16_gram67_run0 := by decide +kernel

private theorem box19941_16_gram67_run : box19941_16_gram65_right.bind (run row19941Orientation.signs 3 0x54b3b45343b1) = box19941_16_gram67_run0 :=
  box19941_16_gram67_run0_eq

def box19941_16_gram67 : Tree 12 := .close 3 0x54b3b45343b1
private theorem box19941_16_gram67_checked : box19941_16_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram67_run (by decide +kernel)

def box19941_16_gram65 : Tree 12 := .split 7 0x43714351b65274b154b1b251b051 3 11 (-126123127244602) box19941_16_gram66 box19941_16_gram67
private theorem box19941_16_gram65_checked : box19941_16_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram65_run box19941_16_gram65_left_eq box19941_16_gram65_right_eq box19941_16_gram66_checked box19941_16_gram67_checked

private def box19941_16_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram64_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_16_gram68_run0 : Option (Grid 12) := box19941_16_gram68_run0Rows.map Grid.ofRows
private theorem box19941_16_gram68_run0_eq : (box19941_16_gram64_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_16_gram68_run0 := by decide +kernel

private theorem box19941_16_gram68_run : box19941_16_gram64_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_16_gram68_run0 :=
  box19941_16_gram68_run0_eq

private def box19941_16_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram68_run0 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram68_left : Option (Grid 12) := box19941_16_gram68_leftRows.map Grid.ofRows
private theorem box19941_16_gram68_left_eq : splitChild? row19941Orientation.signs box19941_16_gram68_run0 0 0 3 11 (-126123127244602) false = box19941_16_gram68_left := by decide +kernel

private def box19941_16_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram68_run0 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram68_right : Option (Grid 12) := box19941_16_gram68_rightRows.map Grid.ofRows
private theorem box19941_16_gram68_right_eq : splitChild? row19941Orientation.signs box19941_16_gram68_run0 0 0 3 11 (-126123127244602) true = box19941_16_gram68_right := by decide +kernel

private def box19941_16_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram68_left.bind (run row19941Orientation.signs 20 0x653263206052653250b140b165206320b073605270b150b171838173b073708193b887b381b3b731))).map Grid.toRows)
private def box19941_16_gram69_run0 : Option (Grid 12) := box19941_16_gram69_run0Rows.map Grid.ofRows
private theorem box19941_16_gram69_run0_eq : (box19941_16_gram68_left.bind (run row19941Orientation.signs 20 0x653263206052653250b140b165206320b073605270b150b171838173b073708193b887b381b3b731)) = box19941_16_gram69_run0 := by decide +kernel

private theorem box19941_16_gram69_run : box19941_16_gram68_left.bind (run row19941Orientation.signs 20 0x653263206052653250b140b165206320b073605270b150b171838173b073708193b887b381b3b731) = box19941_16_gram69_run0 :=
  box19941_16_gram69_run0_eq

private def box19941_16_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram69_run0 0 0 4 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram69_left : Option (Grid 12) := box19941_16_gram69_leftRows.map Grid.ofRows
private theorem box19941_16_gram69_left_eq : splitChild? row19941Orientation.signs box19941_16_gram69_run0 0 0 4 11 (33774600269926) false = box19941_16_gram69_left := by decide +kernel

private def box19941_16_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram69_run0 0 0 4 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram69_right : Option (Grid 12) := box19941_16_gram69_rightRows.map Grid.ofRows
private theorem box19941_16_gram69_right_eq : splitChild? row19941Orientation.signs box19941_16_gram69_run0 0 0 4 11 (33774600269926) true = box19941_16_gram69_right := by decide +kernel

private def box19941_16_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram69_left.bind (run row19941Orientation.signs 20 0xa671612061b460b464b0b6a7b671a671612060b4b671b6a7a67174baa2b5a5b4a1b4918484b06120))).map Grid.toRows)
private def box19941_16_gram70_run0 : Option (Grid 12) := box19941_16_gram70_run0Rows.map Grid.ofRows
private theorem box19941_16_gram70_run0_eq : (box19941_16_gram69_left.bind (run row19941Orientation.signs 20 0xa671612061b460b464b0b6a7b671a671612060b4b671b6a7a67174baa2b5a5b4a1b4918484b06120)) = box19941_16_gram70_run0 := by decide +kernel

private theorem box19941_16_gram70_run : box19941_16_gram69_left.bind (run row19941Orientation.signs 20 0xa671612061b460b464b0b6a7b671a671612060b4b671b6a7a67174baa2b5a5b4a1b4918484b06120) = box19941_16_gram70_run0 :=
  box19941_16_gram70_run0_eq

private def box19941_16_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram70_run0 0 0 1 11 (62633514949511) false).map Grid.toRows)
private def box19941_16_gram70_left : Option (Grid 12) := box19941_16_gram70_leftRows.map Grid.ofRows
private theorem box19941_16_gram70_left_eq : splitChild? row19941Orientation.signs box19941_16_gram70_run0 0 0 1 11 (62633514949511) false = box19941_16_gram70_left := by decide +kernel

private def box19941_16_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram70_run0 0 0 1 11 (62633514949511) true).map Grid.toRows)
private def box19941_16_gram70_right : Option (Grid 12) := box19941_16_gram70_rightRows.map Grid.ofRows
private theorem box19941_16_gram70_right_eq : splitChild? row19941Orientation.signs box19941_16_gram70_run0 0 0 1 11 (62633514949511) true = box19941_16_gram70_right := by decide +kernel

private def box19941_16_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram70_left.bind (run row19941Orientation.signs 32 0xb4104096907660b490849764b064b654b05450626052903184b064b0b6807430652060b4869480b370b3b652605264b154b143b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_16_gram71_run0 : Option (Grid 12) := box19941_16_gram71_run0Rows.map Grid.ofRows
private theorem box19941_16_gram71_run0_eq : (box19941_16_gram70_left.bind (run row19941Orientation.signs 32 0xb4104096907660b490849764b064b654b05450626052903184b064b0b6807430652060b4869480b370b3b652605264b154b143b150b140b1b671b251b051b731b031)) = box19941_16_gram71_run0 := by decide +kernel

private def box19941_16_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram71_run0.bind (run row19941Orientation.signs 1 0xb410))).map Grid.toRows)
private def box19941_16_gram71_run32 : Option (Grid 12) := box19941_16_gram71_run32Rows.map Grid.ofRows
private theorem box19941_16_gram71_run32_eq : (box19941_16_gram71_run0.bind (run row19941Orientation.signs 1 0xb410)) = box19941_16_gram71_run32 := by decide +kernel

private theorem box19941_16_gram71_run : box19941_16_gram70_left.bind (run row19941Orientation.signs 33 0xb4104096907660b490849764b064b654b05450626052903184b064b0b6807430652060b4869480b370b3b652605264b154b143b150b140b1b671b251b051b731b031) = box19941_16_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb4104096907660b490849764b064b654b05450626052903184b064b0b6807430652060b4869480b370b3b652605264b154b143b150b140b1b671b251b051b731b031 box19941_16_gram71_run0_eq (box19941_16_gram71_run32_eq)

def box19941_16_gram71 : Tree 12 := .close 33 0xb4104096907660b490849764b064b654b05450626052903184b064b0b6807430652060b4869480b370b3b652605264b154b143b150b140b1b671b251b051b731b031
private theorem box19941_16_gram71_checked : box19941_16_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram70_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram71_run (by decide +kernel)

private def box19941_16_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram70_right.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184b654a8b3a0b382a380a3a2536052a0b150b14351a051a341534184b064b043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_16_gram72_run0 : Option (Grid 12) := box19941_16_gram72_run0Rows.map Grid.ofRows
private theorem box19941_16_gram72_run0_eq : (box19941_16_gram70_right.bind (run row19941Orientation.signs 32 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184b654a8b3a0b382a380a3a2536052a0b150b14351a051a341534184b064b043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b251b051b731)) = box19941_16_gram72_run0 := by decide +kernel

private def box19941_16_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram72_run0.bind (run row19941Orientation.signs 22 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184))).map Grid.toRows)
private def box19941_16_gram72_run32 : Option (Grid 12) := box19941_16_gram72_run32Rows.map Grid.ofRows
private theorem box19941_16_gram72_run32_eq : (box19941_16_gram72_run0.bind (run row19941Orientation.signs 22 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184)) = box19941_16_gram72_run32 := by decide +kernel

private theorem box19941_16_gram72_run : box19941_16_gram70_right.bind (run row19941Orientation.signs 54 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184b654a8b3a0b382a380a3a2536052a0b150b14351a051a341534184b064b043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b251b051b731) = box19941_16_gram72_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184b654a8b3a0b382a380a3a2536052a0b150b14351a051a341534184b064b043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b251b051b731 box19941_16_gram72_run0_eq (box19941_16_gram72_run32_eq)

def box19941_16_gram72 : Tree 12 := .close 54 0x9084906292b184b08490b980b940b26560b49184908480a3906240b1a341903184b0b680928660b486949184b654a8b3a0b382a380a3a2536052a0b150b14351a051a341534184b064b043bab6a7a5b4a1b4a8b381b3b073605254b1a3b143b150b140b1b671b251b051b731
private theorem box19941_16_gram72_checked : box19941_16_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram70_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram72_run (by decide +kernel)

def box19941_16_gram70 : Tree 12 := .split 20 0xa671612061b460b464b0b6a7b671a671612060b4b671b6a7a67174baa2b5a5b4a1b4918484b06120 1 11 (62633514949511) box19941_16_gram71 box19941_16_gram72
private theorem box19941_16_gram70_checked : box19941_16_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram69_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram70_run box19941_16_gram70_left_eq box19941_16_gram70_right_eq box19941_16_gram71_checked box19941_16_gram72_checked

private def box19941_16_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram69_right.bind (run row19941Orientation.signs 23 0xa630612061b460b4b6716120b6a7a63060b464b1b6a7a341a0b4a0b1b671a6714351a051a1b454b140b184b06120))).map Grid.toRows)
private def box19941_16_gram73_run0 : Option (Grid 12) := box19941_16_gram73_run0Rows.map Grid.ofRows
private theorem box19941_16_gram73_run0_eq : (box19941_16_gram69_right.bind (run row19941Orientation.signs 23 0xa630612061b460b4b6716120b6a7a63060b464b1b6a7a341a0b4a0b1b671a6714351a051a1b454b140b184b06120)) = box19941_16_gram73_run0 := by decide +kernel

private theorem box19941_16_gram73_run : box19941_16_gram69_right.bind (run row19941Orientation.signs 23 0xa630612061b460b4b6716120b6a7a63060b464b1b6a7a341a0b4a0b1b671a6714351a051a1b454b140b184b06120) = box19941_16_gram73_run0 :=
  box19941_16_gram73_run0_eq

private def box19941_16_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram73_run0 0 0 1 11 (62633514949511) false).map Grid.toRows)
private def box19941_16_gram73_left : Option (Grid 12) := box19941_16_gram73_leftRows.map Grid.ofRows
private theorem box19941_16_gram73_left_eq : splitChild? row19941Orientation.signs box19941_16_gram73_run0 0 0 1 11 (62633514949511) false = box19941_16_gram73_left := by decide +kernel

private def box19941_16_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram73_run0 0 0 1 11 (62633514949511) true).map Grid.toRows)
private def box19941_16_gram73_right : Option (Grid 12) := box19941_16_gram73_rightRows.map Grid.ofRows
private theorem box19941_16_gram73_right_eq : splitChild? row19941Orientation.signs box19941_16_gram73_run0 0 0 1 11 (62633514949511) true = box19941_16_gram73_right := by decide +kernel

private def box19941_16_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram73_left.bind (run row19941Orientation.signs 25 0xb064b654b0545062605264b1b6a161b0b6806520a1b461b460b4869480b3b652605264b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_16_gram74_run0 : Option (Grid 12) := box19941_16_gram74_run0Rows.map Grid.ofRows
private theorem box19941_16_gram74_run0_eq : (box19941_16_gram73_left.bind (run row19941Orientation.signs 25 0xb064b654b0545062605264b1b6a161b0b6806520a1b461b460b4869480b3b652605264b150b140b1b671b251b051b731b031)) = box19941_16_gram74_run0 := by decide +kernel

private theorem box19941_16_gram74_run : box19941_16_gram73_left.bind (run row19941Orientation.signs 25 0xb064b654b0545062605264b1b6a161b0b6806520a1b461b460b4869480b3b652605264b150b140b1b671b251b051b731b031) = box19941_16_gram74_run0 :=
  box19941_16_gram74_run0_eq

def box19941_16_gram74 : Tree 12 := .close 25 0xb064b654b0545062605264b1b6a161b0b6806520a1b461b460b4869480b3b652605264b150b140b1b671b251b051b731b031
private theorem box19941_16_gram74_checked : box19941_16_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram74_run (by decide +kernel)

private def box19941_16_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram73_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b6a761b460b491849764b054506284b064b0b680a630b6a760b486946052653250b140b184b064b0b680a630632074bab6a7a0b4869481b3b073605274b164b154b1a3b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_16_gram75_run0 : Option (Grid 12) := box19941_16_gram75_run0Rows.map Grid.ofRows
private theorem box19941_16_gram75_run0_eq : (box19941_16_gram73_right.bind (run row19941Orientation.signs 32 0x809490629271976161b0b6a761b460b491849764b054506284b064b0b680a630b6a760b486946052653250b140b184b064b0b680a630632074bab6a7a0b4869481b3b073605274b164b154b1a3b150b140b1b671b051b731)) = box19941_16_gram75_run0 := by decide +kernel

private def box19941_16_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram75_run0.bind (run row19941Orientation.signs 12 0x809490629271976161b0b6a761b460b491849764b0545062))).map Grid.toRows)
private def box19941_16_gram75_run32 : Option (Grid 12) := box19941_16_gram75_run32Rows.map Grid.ofRows
private theorem box19941_16_gram75_run32_eq : (box19941_16_gram75_run0.bind (run row19941Orientation.signs 12 0x809490629271976161b0b6a761b460b491849764b0545062)) = box19941_16_gram75_run32 := by decide +kernel

private theorem box19941_16_gram75_run : box19941_16_gram73_right.bind (run row19941Orientation.signs 44 0x809490629271976161b0b6a761b460b491849764b054506284b064b0b680a630b6a760b486946052653250b140b184b064b0b680a630632074bab6a7a0b4869481b3b073605274b164b154b1a3b150b140b1b671b051b731) = box19941_16_gram75_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x809490629271976161b0b6a761b460b491849764b054506284b064b0b680a630b6a760b486946052653250b140b184b064b0b680a630632074bab6a7a0b4869481b3b073605274b164b154b1a3b150b140b1b671b051b731 box19941_16_gram75_run0_eq (box19941_16_gram75_run32_eq)

def box19941_16_gram75 : Tree 12 := .close 44 0x809490629271976161b0b6a761b460b491849764b054506284b064b0b680a630b6a760b486946052653250b140b184b064b0b680a630632074bab6a7a0b4869481b3b073605274b164b154b1a3b150b140b1b671b051b731
private theorem box19941_16_gram75_checked : box19941_16_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram73_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram75_run (by decide +kernel)

def box19941_16_gram73 : Tree 12 := .split 23 0xa630612061b460b4b6716120b6a7a63060b464b1b6a7a341a0b4a0b1b671a6714351a051a1b454b140b184b06120 1 11 (62633514949511) box19941_16_gram74 box19941_16_gram75
private theorem box19941_16_gram73_checked : box19941_16_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram73_run box19941_16_gram73_left_eq box19941_16_gram73_right_eq box19941_16_gram74_checked box19941_16_gram75_checked

def box19941_16_gram69 : Tree 12 := .split 20 0x653263206052653250b140b165206320b073605270b150b171838173b073708193b887b381b3b731 4 11 (33774600269926) box19941_16_gram70 box19941_16_gram73
private theorem box19941_16_gram69_checked : box19941_16_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram68_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram69_run box19941_16_gram69_left_eq box19941_16_gram69_right_eq box19941_16_gram70_checked box19941_16_gram73_checked

private def box19941_16_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram68_right.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_16_gram76_run0 : Option (Grid 12) := box19941_16_gram76_run0Rows.map Grid.ofRows
private theorem box19941_16_gram76_run0_eq : (box19941_16_gram68_right.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3)) = box19941_16_gram76_run0 := by decide +kernel

private theorem box19941_16_gram76_run : box19941_16_gram68_right.bind (run row19941Orientation.signs 13 0x53623210215353b121506520531050b1b031b073708187b381b3) = box19941_16_gram76_run0 :=
  box19941_16_gram76_run0_eq

def box19941_16_gram76 : Tree 12 := .close 13 0x53623210215353b121506520531050b1b031b073708187b381b3
private theorem box19941_16_gram76_checked : box19941_16_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram76_run (by decide +kernel)

def box19941_16_gram68 : Tree 12 := .split 2 0xb251b051 3 11 (-126123127244602) box19941_16_gram69 box19941_16_gram76
private theorem box19941_16_gram68_checked : box19941_16_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram68_run box19941_16_gram68_left_eq box19941_16_gram68_right_eq box19941_16_gram69_checked box19941_16_gram76_checked

def box19941_16_gram64 : Tree 12 := .split 0 0x0 1 11 (56861732013594) box19941_16_gram65 box19941_16_gram68
private theorem box19941_16_gram64_checked : box19941_16_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram64_run box19941_16_gram64_left_eq box19941_16_gram64_right_eq box19941_16_gram65_checked box19941_16_gram68_checked

private theorem box19941_16_gram77_run : box19941_16_gram63_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram63_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram63_right

private def box19941_16_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram63_right 0 0 1 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram77_left : Option (Grid 12) := box19941_16_gram77_leftRows.map Grid.ofRows
private theorem box19941_16_gram77_left_eq : splitChild? row19941Orientation.signs box19941_16_gram63_right 0 0 1 11 (56861732013594) false = box19941_16_gram77_left := by decide +kernel

private def box19941_16_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram63_right 0 0 1 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram77_right : Option (Grid 12) := box19941_16_gram77_rightRows.map Grid.ofRows
private theorem box19941_16_gram77_right_eq : splitChild? row19941Orientation.signs box19941_16_gram63_right 0 0 1 11 (56861732013594) true = box19941_16_gram77_right := by decide +kernel

private def box19941_16_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram77_left.bind (run row19941Orientation.signs 32 0x215360526532b67161b063203210215360526532b67161b0632032102153605284b0652053104310a0b450b140b1b031b07370b1b073a051705175baa5b14351a1b4b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_16_gram78_run0 : Option (Grid 12) := box19941_16_gram78_run0Rows.map Grid.ofRows
private theorem box19941_16_gram78_run0_eq : (box19941_16_gram77_left.bind (run row19941Orientation.signs 32 0x215360526532b67161b063203210215360526532b67161b0632032102153605284b0652053104310a0b450b140b1b031b07370b1b073a051705175baa5b14351a1b4b65254b1b671b251b051b731)) = box19941_16_gram78_run0 := by decide +kernel

private def box19941_16_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram78_run0.bind (run row19941Orientation.signs 7 0x215360526532b67161b063203210))).map Grid.toRows)
private def box19941_16_gram78_run32 : Option (Grid 12) := box19941_16_gram78_run32Rows.map Grid.ofRows
private theorem box19941_16_gram78_run32_eq : (box19941_16_gram78_run0.bind (run row19941Orientation.signs 7 0x215360526532b67161b063203210)) = box19941_16_gram78_run32 := by decide +kernel

private theorem box19941_16_gram78_run : box19941_16_gram77_left.bind (run row19941Orientation.signs 39 0x215360526532b67161b063203210215360526532b67161b0632032102153605284b0652053104310a0b450b140b1b031b07370b1b073a051705175baa5b14351a1b4b65254b1b671b251b051b731) = box19941_16_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x215360526532b67161b063203210215360526532b67161b0632032102153605284b0652053104310a0b450b140b1b031b07370b1b073a051705175baa5b14351a1b4b65254b1b671b251b051b731 box19941_16_gram78_run0_eq (box19941_16_gram78_run32_eq)

private def box19941_16_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram78_run32 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram78_left : Option (Grid 12) := box19941_16_gram78_leftRows.map Grid.ofRows
private theorem box19941_16_gram78_left_eq : splitChild? row19941Orientation.signs box19941_16_gram78_run32 0 0 3 11 (-126123127244602) false = box19941_16_gram78_left := by decide +kernel

private def box19941_16_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram78_run32 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram78_right : Option (Grid 12) := box19941_16_gram78_rightRows.map Grid.ofRows
private theorem box19941_16_gram78_right_eq : splitChild? row19941Orientation.signs box19941_16_gram78_run32 0 0 3 11 (-126123127244602) true = box19941_16_gram78_right := by decide +kernel

private def box19941_16_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram78_left.bind (run row19941Orientation.signs 29 0xb640b630631061b460b46052653264b1b6a1635161b0b680a680321061b460b48694a8b380b360526532a3b1b671b73164b061b0213063203210))).map Grid.toRows)
private def box19941_16_gram79_run0 : Option (Grid 12) := box19941_16_gram79_run0Rows.map Grid.ofRows
private theorem box19941_16_gram79_run0_eq : (box19941_16_gram78_left.bind (run row19941Orientation.signs 29 0xb640b630631061b460b46052653264b1b6a1635161b0b680a680321061b460b48694a8b380b360526532a3b1b671b73164b061b0213063203210)) = box19941_16_gram79_run0 := by decide +kernel

private theorem box19941_16_gram79_run : box19941_16_gram78_left.bind (run row19941Orientation.signs 29 0xb640b630631061b460b46052653264b1b6a1635161b0b680a680321061b460b48694a8b380b360526532a3b1b671b73164b061b0213063203210) = box19941_16_gram79_run0 :=
  box19941_16_gram79_run0_eq

def box19941_16_gram79 : Tree 12 := .close 29 0xb640b630631061b460b46052653264b1b6a1635161b0b680a680321061b460b48694a8b380b360526532a3b1b671b73164b061b0213063203210
private theorem box19941_16_gram79_checked : box19941_16_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram79_run (by decide +kernel)

private def box19941_16_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram78_right.bind (run row19941Orientation.signs 5 0xb05454b3b45343b1b031))).map Grid.toRows)
private def box19941_16_gram80_run0 : Option (Grid 12) := box19941_16_gram80_run0Rows.map Grid.ofRows
private theorem box19941_16_gram80_run0_eq : (box19941_16_gram78_right.bind (run row19941Orientation.signs 5 0xb05454b3b45343b1b031)) = box19941_16_gram80_run0 := by decide +kernel

private theorem box19941_16_gram80_run : box19941_16_gram78_right.bind (run row19941Orientation.signs 5 0xb05454b3b45343b1b031) = box19941_16_gram80_run0 :=
  box19941_16_gram80_run0_eq

def box19941_16_gram80 : Tree 12 := .close 5 0xb05454b3b45343b1b031
private theorem box19941_16_gram80_checked : box19941_16_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram80_run (by decide +kernel)

def box19941_16_gram78 : Tree 12 := .split 39 0x215360526532b67161b063203210215360526532b67161b0632032102153605284b0652053104310a0b450b140b1b031b07370b1b073a051705175baa5b14351a1b4b65254b1b671b251b051b731 3 11 (-126123127244602) box19941_16_gram79 box19941_16_gram80
private theorem box19941_16_gram78_checked : box19941_16_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram78_run box19941_16_gram78_left_eq box19941_16_gram78_right_eq box19941_16_gram79_checked box19941_16_gram80_checked

private def box19941_16_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram77_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_16_gram81_run0 : Option (Grid 12) := box19941_16_gram81_run0Rows.map Grid.ofRows
private theorem box19941_16_gram81_run0_eq : (box19941_16_gram77_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731)) = box19941_16_gram81_run0 := by decide +kernel

private theorem box19941_16_gram81_run : box19941_16_gram77_right.bind (run row19941Orientation.signs 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731) = box19941_16_gram81_run0 :=
  box19941_16_gram81_run0_eq

private def box19941_16_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram81_run0 0 0 3 11 (-126123127244602) false).map Grid.toRows)
private def box19941_16_gram81_left : Option (Grid 12) := box19941_16_gram81_leftRows.map Grid.ofRows
private theorem box19941_16_gram81_left_eq : splitChild? row19941Orientation.signs box19941_16_gram81_run0 0 0 3 11 (-126123127244602) false = box19941_16_gram81_left := by decide +kernel

private def box19941_16_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram81_run0 0 0 3 11 (-126123127244602) true).map Grid.toRows)
private def box19941_16_gram81_right : Option (Grid 12) := box19941_16_gram81_rightRows.map Grid.ofRows
private theorem box19941_16_gram81_right_eq : splitChild? row19941Orientation.signs box19941_16_gram81_run0 0 0 3 11 (-126123127244602) true = box19941_16_gram81_right := by decide +kernel

private def box19941_16_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram81_left.bind (run row19941Orientation.signs 15 0xb671612060b4b67161208173605250b140b174ba71ba87b381b3b073b731))).map Grid.toRows)
private def box19941_16_gram82_run0 : Option (Grid 12) := box19941_16_gram82_run0Rows.map Grid.ofRows
private theorem box19941_16_gram82_run0_eq : (box19941_16_gram81_left.bind (run row19941Orientation.signs 15 0xb671612060b4b67161208173605250b140b174ba71ba87b381b3b073b731)) = box19941_16_gram82_run0 := by decide +kernel

private theorem box19941_16_gram82_run : box19941_16_gram81_left.bind (run row19941Orientation.signs 15 0xb671612060b4b67161208173605250b140b174ba71ba87b381b3b073b731) = box19941_16_gram82_run0 :=
  box19941_16_gram82_run0_eq

private def box19941_16_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram82_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram82_left : Option (Grid 12) := box19941_16_gram82_leftRows.map Grid.ofRows
private theorem box19941_16_gram82_left_eq : splitChild? row19941Orientation.signs box19941_16_gram82_run0 0 0 4 11 (56861732013594) false = box19941_16_gram82_left := by decide +kernel

private def box19941_16_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram82_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram82_right : Option (Grid 12) := box19941_16_gram82_rightRows.map Grid.ofRows
private theorem box19941_16_gram82_right_eq : splitChild? row19941Orientation.signs box19941_16_gram82_run0 0 0 4 11 (56861732013594) true = box19941_16_gram82_right := by decide +kernel

private def box19941_16_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram82_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b48694a653653264b1b6806370612061b460b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1))).map Grid.toRows)
private def box19941_16_gram83_run0 : Option (Grid 12) := box19941_16_gram83_run0Rows.map Grid.ofRows
private theorem box19941_16_gram83_run0_eq : (box19941_16_gram82_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b48694a653653264b1b6806370612061b460b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1)) = box19941_16_gram83_run0 := by decide +kernel

private def box19941_16_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram83_run0.bind (run row19941Orientation.signs 30 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b4869461526532))).map Grid.toRows)
private def box19941_16_gram83_run32 : Option (Grid 12) := box19941_16_gram83_run32Rows.map Grid.ofRows
private theorem box19941_16_gram83_run32_eq : (box19941_16_gram83_run0.bind (run row19941Orientation.signs 30 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b4869461526532)) = box19941_16_gram83_run32 := by decide +kernel

private theorem box19941_16_gram83_run : box19941_16_gram82_left.bind (run row19941Orientation.signs 62 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b48694a653653264b1b6806370612061b460b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1) = box19941_16_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b48694a653653264b1b6806370612061b460b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1 box19941_16_gram83_run0_eq (box19941_16_gram83_run32_eq)

def box19941_16_gram83 : Tree 12 := .close 62 0x8094906292719761726161b0b63061b49764b654b0545062653264b1b6a1637061b460b4b6546152653264b1b6a1b680637061b460b486946152653264b1b6806370b6a761b460b48694a653653264b1b6806370612061b460b48694918464b1a3b1b671703184b0612071baa5b4a1b461b460b474b164b154b140b1
private theorem box19941_16_gram83_checked : box19941_16_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram83_run (by decide +kernel)

private def box19941_16_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram82_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_16_gram84_run0 : Option (Grid 12) := box19941_16_gram84_run0Rows.map Grid.ofRows
private theorem box19941_16_gram84_run0_eq : (box19941_16_gram82_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_16_gram84_run0 := by decide +kernel

private theorem box19941_16_gram84_run : box19941_16_gram82_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_16_gram84_run0 :=
  box19941_16_gram84_run0_eq

def box19941_16_gram84 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_16_gram84_checked : box19941_16_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram84_run (by decide +kernel)

def box19941_16_gram82 : Tree 12 := .split 15 0xb671612060b4b67161208173605250b140b174ba71ba87b381b3b073b731 4 11 (56861732013594) box19941_16_gram83 box19941_16_gram84
private theorem box19941_16_gram82_checked : box19941_16_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram82_run box19941_16_gram82_left_eq box19941_16_gram82_right_eq box19941_16_gram83_checked box19941_16_gram84_checked

private def box19941_16_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram81_right.bind (run row19941Orientation.signs 23 0x6540653060b454b3b6526052653253b143b1b671b25164b061b02150b730632053104310605250b140b1b671b031))).map Grid.toRows)
private def box19941_16_gram85_run0 : Option (Grid 12) := box19941_16_gram85_run0Rows.map Grid.ofRows
private theorem box19941_16_gram85_run0_eq : (box19941_16_gram81_right.bind (run row19941Orientation.signs 23 0x6540653060b454b3b6526052653253b143b1b671b25164b061b02150b730632053104310605250b140b1b671b031)) = box19941_16_gram85_run0 := by decide +kernel

private theorem box19941_16_gram85_run : box19941_16_gram81_right.bind (run row19941Orientation.signs 23 0x6540653060b454b3b6526052653253b143b1b671b25164b061b02150b730632053104310605250b140b1b671b031) = box19941_16_gram85_run0 :=
  box19941_16_gram85_run0_eq

def box19941_16_gram85 : Tree 12 := .close 23 0x6540653060b454b3b6526052653253b143b1b671b25164b061b02150b730632053104310605250b140b1b671b031
private theorem box19941_16_gram85_checked : box19941_16_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram81_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram85_run (by decide +kernel)

def box19941_16_gram81 : Tree 12 := .split 17 0x653265716320605270b150b1b073705175ba71baa5b4a1b4b65254b1b251b051b731 3 11 (-126123127244602) box19941_16_gram82 box19941_16_gram85
private theorem box19941_16_gram81_checked : box19941_16_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram77_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram81_run box19941_16_gram81_left_eq box19941_16_gram81_right_eq box19941_16_gram82_checked box19941_16_gram85_checked

def box19941_16_gram77 : Tree 12 := .split 0 0x0 1 11 (56861732013594) box19941_16_gram78 box19941_16_gram81
private theorem box19941_16_gram77_checked : box19941_16_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram77_run box19941_16_gram77_left_eq box19941_16_gram77_right_eq box19941_16_gram78_checked box19941_16_gram81_checked

def box19941_16_gram63 : Tree 12 := .split 0 0x0 4 11 (45318166141760) box19941_16_gram64 box19941_16_gram77
theorem box19941_16_gram63_checked : box19941_16_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram39_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram63_run box19941_16_gram63_left_eq box19941_16_gram63_right_eq box19941_16_gram64_checked box19941_16_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
