module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_20_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram12_left.bind (run row19941Orientation.signs 6 0x7083817393b887b381b3b731))).map Grid.toRows)
private def box19941_20_gram13_run0 : Option (Grid 12) := box19941_20_gram13_run0Rows.map Grid.ofRows
private theorem box19941_20_gram13_run0_eq : (box19941_20_gram12_left.bind (run row19941Orientation.signs 6 0x7083817393b887b381b3b731)) = box19941_20_gram13_run0 := by decide +kernel

private theorem box19941_20_gram13_run : box19941_20_gram12_left.bind (run row19941Orientation.signs 6 0x7083817393b887b381b3b731) = box19941_20_gram13_run0 :=
  box19941_20_gram13_run0_eq

private def box19941_20_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram13_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram13_left : Option (Grid 12) := box19941_20_gram13_leftRows.map Grid.ofRows
private theorem box19941_20_gram13_left_eq : splitChild? row19941Orientation.signs box19941_20_gram13_run0 0 0 4 11 (47313374026382) false = box19941_20_gram13_left := by decide +kernel

private def box19941_20_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram13_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram13_right : Option (Grid 12) := box19941_20_gram13_rightRows.map Grid.ofRows
private theorem box19941_20_gram13_right_eq : splitChild? row19941Orientation.signs box19941_20_gram13_run0 0 0 4 11 (47313374026382) true = box19941_20_gram13_right := by decide +kernel

private theorem box19941_20_gram14_run : box19941_20_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram13_left

private def box19941_20_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram13_left 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram14_left : Option (Grid 12) := box19941_20_gram14_leftRows.map Grid.ofRows
private theorem box19941_20_gram14_left_eq : splitChild? row19941Orientation.signs box19941_20_gram13_left 0 0 1 11 (35859546445316) false = box19941_20_gram14_left := by decide +kernel

private def box19941_20_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram13_left 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram14_right : Option (Grid 12) := box19941_20_gram14_rightRows.map Grid.ofRows
private theorem box19941_20_gram14_right_eq : splitChild? row19941Orientation.signs box19941_20_gram13_left 0 0 1 11 (35859546445316) true = box19941_20_gram14_right := by decide +kernel

private def box19941_20_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram14_left.bind (run row19941Orientation.signs 5 0xb65254b142b1b251b731))).map Grid.toRows)
private def box19941_20_gram15_run0 : Option (Grid 12) := box19941_20_gram15_run0Rows.map Grid.ofRows
private theorem box19941_20_gram15_run0_eq : (box19941_20_gram14_left.bind (run row19941Orientation.signs 5 0xb65254b142b1b251b731)) = box19941_20_gram15_run0 := by decide +kernel

private theorem box19941_20_gram15_run : box19941_20_gram14_left.bind (run row19941Orientation.signs 5 0xb65254b142b1b251b731) = box19941_20_gram15_run0 :=
  box19941_20_gram15_run0_eq

private def box19941_20_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram15_run0 0 0 3 11 (-150397822255977) false).map Grid.toRows)
private def box19941_20_gram15_left : Option (Grid 12) := box19941_20_gram15_leftRows.map Grid.ofRows
private theorem box19941_20_gram15_left_eq : splitChild? row19941Orientation.signs box19941_20_gram15_run0 0 0 3 11 (-150397822255977) false = box19941_20_gram15_left := by decide +kernel

private def box19941_20_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram15_run0 0 0 3 11 (-150397822255977) true).map Grid.toRows)
private def box19941_20_gram15_right : Option (Grid 12) := box19941_20_gram15_rightRows.map Grid.ofRows
private theorem box19941_20_gram15_right_eq : splitChild? row19941Orientation.signs box19941_20_gram15_run0 0 0 3 11 (-150397822255977) true = box19941_20_gram15_right := by decide +kernel

private def box19941_20_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram15_left.bind (run row19941Orientation.signs 32 0x53625361321063b88694215353626152653264b163b184b02130321061b421535362b6526152b052653264b163b140b1b671b251502121303210b07321536152653263b153b1b731b031))).map Grid.toRows)
private def box19941_20_gram16_run0 : Option (Grid 12) := box19941_20_gram16_run0Rows.map Grid.ofRows
private theorem box19941_20_gram16_run0_eq : (box19941_20_gram15_left.bind (run row19941Orientation.signs 32 0x53625361321063b88694215353626152653264b163b184b02130321061b421535362b6526152b052653264b163b140b1b671b251502121303210b07321536152653263b153b1b731b031)) = box19941_20_gram16_run0 := by decide +kernel

private def box19941_20_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram16_run0.bind (run row19941Orientation.signs 5 0x53625361321063b88694))).map Grid.toRows)
private def box19941_20_gram16_run32 : Option (Grid 12) := box19941_20_gram16_run32Rows.map Grid.ofRows
private theorem box19941_20_gram16_run32_eq : (box19941_20_gram16_run0.bind (run row19941Orientation.signs 5 0x53625361321063b88694)) = box19941_20_gram16_run32 := by decide +kernel

private theorem box19941_20_gram16_run : box19941_20_gram15_left.bind (run row19941Orientation.signs 37 0x53625361321063b88694215353626152653264b163b184b02130321061b421535362b6526152b052653264b163b140b1b671b251502121303210b07321536152653263b153b1b731b031) = box19941_20_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x53625361321063b88694215353626152653264b163b184b02130321061b421535362b6526152b052653264b163b140b1b671b251502121303210b07321536152653263b153b1b731b031 box19941_20_gram16_run0_eq (box19941_20_gram16_run32_eq)

def box19941_20_gram16 : Tree 12 := .close 37 0x53625361321063b88694215353626152653264b163b184b02130321061b421535362b6526152b052653264b163b140b1b671b251502121303210b07321536152653263b153b1b731b031
private theorem box19941_20_gram16_checked : box19941_20_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram16_run (by decide +kernel)

private def box19941_20_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram15_right.bind (run row19941Orientation.signs 26 0x80949062609492439043903193b8b940906260b1904161b491849243b67184b064b061b0425343b1b6718031431081b340b1b031))).map Grid.toRows)
private def box19941_20_gram17_run0 : Option (Grid 12) := box19941_20_gram17_run0Rows.map Grid.ofRows
private theorem box19941_20_gram17_run0_eq : (box19941_20_gram15_right.bind (run row19941Orientation.signs 26 0x80949062609492439043903193b8b940906260b1904161b491849243b67184b064b061b0425343b1b6718031431081b340b1b031)) = box19941_20_gram17_run0 := by decide +kernel

private theorem box19941_20_gram17_run : box19941_20_gram15_right.bind (run row19941Orientation.signs 26 0x80949062609492439043903193b8b940906260b1904161b491849243b67184b064b061b0425343b1b6718031431081b340b1b031) = box19941_20_gram17_run0 :=
  box19941_20_gram17_run0_eq

def box19941_20_gram17 : Tree 12 := .close 26 0x80949062609492439043903193b8b940906260b1904161b491849243b67184b064b061b0425343b1b6718031431081b340b1b031
private theorem box19941_20_gram17_checked : box19941_20_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram17_run (by decide +kernel)

def box19941_20_gram15 : Tree 12 := .split 5 0xb65254b142b1b251b731 3 11 (-150397822255977) box19941_20_gram16 box19941_20_gram17
private theorem box19941_20_gram15_checked : box19941_20_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram15_run box19941_20_gram15_left_eq box19941_20_gram15_right_eq box19941_20_gram16_checked box19941_20_gram17_checked

private def box19941_20_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram14_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_20_gram18_run0 : Option (Grid 12) := box19941_20_gram18_run0Rows.map Grid.ofRows
private theorem box19941_20_gram18_run0_eq : (box19941_20_gram14_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_20_gram18_run0 := by decide +kernel

private theorem box19941_20_gram18_run : box19941_20_gram14_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_20_gram18_run0 :=
  box19941_20_gram18_run0_eq

private def box19941_20_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram18_run0 0 0 3 11 (-150397822255977) false).map Grid.toRows)
private def box19941_20_gram18_left : Option (Grid 12) := box19941_20_gram18_leftRows.map Grid.ofRows
private theorem box19941_20_gram18_left_eq : splitChild? row19941Orientation.signs box19941_20_gram18_run0 0 0 3 11 (-150397822255977) false = box19941_20_gram18_left := by decide +kernel

private def box19941_20_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram18_run0 0 0 3 11 (-150397822255977) true).map Grid.toRows)
private def box19941_20_gram18_right : Option (Grid 12) := box19941_20_gram18_rightRows.map Grid.ofRows
private theorem box19941_20_gram18_right_eq : splitChild? row19941Orientation.signs box19941_20_gram18_run0 0 0 3 11 (-150397822255977) true = box19941_20_gram18_right := by decide +kernel

private def box19941_20_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram18_left.bind (run row19941Orientation.signs 15 0x5362532121303210215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_20_gram19_run0 : Option (Grid 12) := box19941_20_gram19_run0Rows.map Grid.ofRows
private theorem box19941_20_gram19_run0_eq : (box19941_20_gram18_left.bind (run row19941Orientation.signs 15 0x5362532121303210215353623210215353626532213063203210215353b1)) = box19941_20_gram19_run0 := by decide +kernel

private theorem box19941_20_gram19_run : box19941_20_gram18_left.bind (run row19941Orientation.signs 15 0x5362532121303210215353623210215353626532213063203210215353b1) = box19941_20_gram19_run0 :=
  box19941_20_gram19_run0_eq

def box19941_20_gram19 : Tree 12 := .close 15 0x5362532121303210215353623210215353626532213063203210215353b1
private theorem box19941_20_gram19_checked : box19941_20_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram19_run (by decide +kernel)

private def box19941_20_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram18_right.bind (run row19941Orientation.signs 6 0x40b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_20_gram20_run0 : Option (Grid 12) := box19941_20_gram20_run0Rows.map Grid.ofRows
private theorem box19941_20_gram20_run0_eq : (box19941_20_gram18_right.bind (run row19941Orientation.signs 6 0x40b1b031b073708187b381b3)) = box19941_20_gram20_run0 := by decide +kernel

private theorem box19941_20_gram20_run : box19941_20_gram18_right.bind (run row19941Orientation.signs 6 0x40b1b031b073708187b381b3) = box19941_20_gram20_run0 :=
  box19941_20_gram20_run0_eq

private def box19941_20_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram20_run0 0 0 4 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram20_left : Option (Grid 12) := box19941_20_gram20_leftRows.map Grid.ofRows
private theorem box19941_20_gram20_left_eq : splitChild? row19941Orientation.signs box19941_20_gram20_run0 0 0 4 11 (35859546445316) false = box19941_20_gram20_left := by decide +kernel

private def box19941_20_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram20_run0 0 0 4 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram20_right : Option (Grid 12) := box19941_20_gram20_rightRows.map Grid.ofRows
private theorem box19941_20_gram20_right_eq : splitChild? row19941Orientation.signs box19941_20_gram20_run0 0 0 4 11 (35859546445316) true = box19941_20_gram20_right := by decide +kernel

private def box19941_20_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram20_left.bind (run row19941Orientation.signs 11 0xb671612060b4b652b671b251605250b454b140b184b0))).map Grid.toRows)
private def box19941_20_gram21_run0 : Option (Grid 12) := box19941_20_gram21_run0Rows.map Grid.ofRows
private theorem box19941_20_gram21_run0_eq : (box19941_20_gram20_left.bind (run row19941Orientation.signs 11 0xb671612060b4b652b671b251605250b454b140b184b0)) = box19941_20_gram21_run0 := by decide +kernel

private theorem box19941_20_gram21_run : box19941_20_gram20_left.bind (run row19941Orientation.signs 11 0xb671612060b4b652b671b251605250b454b140b184b0) = box19941_20_gram21_run0 :=
  box19941_20_gram21_run0_eq

private def box19941_20_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram21_run0 0 0 1 11 (41586460235849) false).map Grid.toRows)
private def box19941_20_gram21_left : Option (Grid 12) := box19941_20_gram21_leftRows.map Grid.ofRows
private theorem box19941_20_gram21_left_eq : splitChild? row19941Orientation.signs box19941_20_gram21_run0 0 0 1 11 (41586460235849) false = box19941_20_gram21_left := by decide +kernel

private def box19941_20_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram21_run0 0 0 1 11 (41586460235849) true).map Grid.toRows)
private def box19941_20_gram21_right : Option (Grid 12) := box19941_20_gram21_rightRows.map Grid.ofRows
private theorem box19941_20_gram21_right_eq : splitChild? row19941Orientation.signs box19941_20_gram21_run0 0 0 1 11 (41586460235849) true = box19941_20_gram21_right := by decide +kernel

private def box19941_20_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram21_left.bind (run row19941Orientation.signs 17 0x605265b161b0b64061b460b4b6526052653263b150b140b1b671b251b731b03164b0))).map Grid.toRows)
private def box19941_20_gram22_run0 : Option (Grid 12) := box19941_20_gram22_run0Rows.map Grid.ofRows
private theorem box19941_20_gram22_run0_eq : (box19941_20_gram21_left.bind (run row19941Orientation.signs 17 0x605265b161b0b64061b460b4b6526052653263b150b140b1b671b251b731b03164b0)) = box19941_20_gram22_run0 := by decide +kernel

private theorem box19941_20_gram22_run : box19941_20_gram21_left.bind (run row19941Orientation.signs 17 0x605265b161b0b64061b460b4b6526052653263b150b140b1b671b251b731b03164b0) = box19941_20_gram22_run0 :=
  box19941_20_gram22_run0_eq

def box19941_20_gram22 : Tree 12 := .close 17 0x605265b161b0b64061b460b4b6526052653263b150b140b1b671b251b731b03164b0
private theorem box19941_20_gram22_checked : box19941_20_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram21_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram22_run (by decide +kernel)

private def box19941_20_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram21_right.bind (run row19941Orientation.signs 32 0x653161b0b680536086406540631063b8849661b460b48694b0545062b652605265326351b25184b064b061b0b6802130321060b4869421536052653254b163b153b150b140b1b671b731b03164b0))).map Grid.toRows)
private def box19941_20_gram23_run0 : Option (Grid 12) := box19941_20_gram23_run0Rows.map Grid.ofRows
private theorem box19941_20_gram23_run0_eq : (box19941_20_gram21_right.bind (run row19941Orientation.signs 32 0x653161b0b680536086406540631063b8849661b460b48694b0545062b652605265326351b25184b064b061b0b6802130321060b4869421536052653254b163b153b150b140b1b671b731b03164b0)) = box19941_20_gram23_run0 := by decide +kernel

private def box19941_20_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram23_run0.bind (run row19941Orientation.signs 7 0x653161b0b6805360864065406310))).map Grid.toRows)
private def box19941_20_gram23_run32 : Option (Grid 12) := box19941_20_gram23_run32Rows.map Grid.ofRows
private theorem box19941_20_gram23_run32_eq : (box19941_20_gram23_run0.bind (run row19941Orientation.signs 7 0x653161b0b6805360864065406310)) = box19941_20_gram23_run32 := by decide +kernel

private theorem box19941_20_gram23_run : box19941_20_gram21_right.bind (run row19941Orientation.signs 39 0x653161b0b680536086406540631063b8849661b460b48694b0545062b652605265326351b25184b064b061b0b6802130321060b4869421536052653254b163b153b150b140b1b671b731b03164b0) = box19941_20_gram23_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x653161b0b680536086406540631063b8849661b460b48694b0545062b652605265326351b25184b064b061b0b6802130321060b4869421536052653254b163b153b150b140b1b671b731b03164b0 box19941_20_gram23_run0_eq (box19941_20_gram23_run32_eq)

def box19941_20_gram23 : Tree 12 := .close 39 0x653161b0b680536086406540631063b8849661b460b48694b0545062b652605265326351b25184b064b061b0b6802130321060b4869421536052653254b163b153b150b140b1b671b731b03164b0
private theorem box19941_20_gram23_checked : box19941_20_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram21_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram23_run (by decide +kernel)

def box19941_20_gram21 : Tree 12 := .split 11 0xb671612060b4b652b671b251605250b454b140b184b0 1 11 (41586460235849) box19941_20_gram22 box19941_20_gram23
private theorem box19941_20_gram21_checked : box19941_20_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram20_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram21_run box19941_20_gram21_left_eq box19941_20_gram21_right_eq box19941_20_gram22_checked box19941_20_gram23_checked

private def box19941_20_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram20_right.bind (run row19941Orientation.signs 20 0x42b5869464b061b0213032102153b652b671b2515341605243b19041431050b4918454b140b184b0))).map Grid.toRows)
private def box19941_20_gram24_run0 : Option (Grid 12) := box19941_20_gram24_run0Rows.map Grid.ofRows
private theorem box19941_20_gram24_run0_eq : (box19941_20_gram20_right.bind (run row19941Orientation.signs 20 0x42b5869464b061b0213032102153b652b671b2515341605243b19041431050b4918454b140b184b0)) = box19941_20_gram24_run0 := by decide +kernel

private theorem box19941_20_gram24_run : box19941_20_gram20_right.bind (run row19941Orientation.signs 20 0x42b5869464b061b0213032102153b652b671b2515341605243b19041431050b4918454b140b184b0) = box19941_20_gram24_run0 :=
  box19941_20_gram24_run0_eq

private def box19941_20_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram24_run0 0 0 1 11 (41586460235849) false).map Grid.toRows)
private def box19941_20_gram24_left : Option (Grid 12) := box19941_20_gram24_leftRows.map Grid.ofRows
private theorem box19941_20_gram24_left_eq : splitChild? row19941Orientation.signs box19941_20_gram24_run0 0 0 1 11 (41586460235849) false = box19941_20_gram24_left := by decide +kernel

private def box19941_20_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram24_run0 0 0 1 11 (41586460235849) true).map Grid.toRows)
private def box19941_20_gram24_right : Option (Grid 12) := box19941_20_gram24_rightRows.map Grid.ofRows
private theorem box19941_20_gram24_right_eq : splitChild? row19941Orientation.signs box19941_20_gram24_run0 0 0 1 11 (41586460235849) true = box19941_20_gram24_right := by decide +kernel

private def box19941_20_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram24_left.bind (run row19941Orientation.signs 21 0x906490626052653263b164b061b0b68060b490849243b6526052653263b143b150b140b1b251b0313210))).map Grid.toRows)
private def box19941_20_gram25_run0 : Option (Grid 12) := box19941_20_gram25_run0Rows.map Grid.ofRows
private theorem box19941_20_gram25_run0_eq : (box19941_20_gram24_left.bind (run row19941Orientation.signs 21 0x906490626052653263b164b061b0b68060b490849243b6526052653263b143b150b140b1b251b0313210)) = box19941_20_gram25_run0 := by decide +kernel

private theorem box19941_20_gram25_run : box19941_20_gram24_left.bind (run row19941Orientation.signs 21 0x906490626052653263b164b061b0b68060b490849243b6526052653263b143b150b140b1b251b0313210) = box19941_20_gram25_run0 :=
  box19941_20_gram25_run0_eq

def box19941_20_gram25 : Tree 12 := .close 21 0x906490626052653263b164b061b0b68060b490849243b6526052653263b143b150b140b1b251b0313210
private theorem box19941_20_gram25_checked : box19941_20_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram25_run (by decide +kernel)

private def box19941_20_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram24_right.bind (run row19941Orientation.signs 19 0xb680b64060b4869460526532635184b064b061b0b6806052653263b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_20_gram26_run0 : Option (Grid 12) := box19941_20_gram26_run0Rows.map Grid.ofRows
private theorem box19941_20_gram26_run0_eq : (box19941_20_gram24_right.bind (run row19941Orientation.signs 19 0xb680b64060b4869460526532635184b064b061b0b6806052653263b150b140b1b671b731b031)) = box19941_20_gram26_run0 := by decide +kernel

private theorem box19941_20_gram26_run : box19941_20_gram24_right.bind (run row19941Orientation.signs 19 0xb680b64060b4869460526532635184b064b061b0b6806052653263b150b140b1b671b731b031) = box19941_20_gram26_run0 :=
  box19941_20_gram26_run0_eq

def box19941_20_gram26 : Tree 12 := .close 19 0xb680b64060b4869460526532635184b064b061b0b6806052653263b150b140b1b671b731b031
private theorem box19941_20_gram26_checked : box19941_20_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram26_run (by decide +kernel)

def box19941_20_gram24 : Tree 12 := .split 20 0x42b5869464b061b0213032102153b652b671b2515341605243b19041431050b4918454b140b184b0 1 11 (41586460235849) box19941_20_gram25 box19941_20_gram26
private theorem box19941_20_gram24_checked : box19941_20_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram20_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram24_run box19941_20_gram24_left_eq box19941_20_gram24_right_eq box19941_20_gram25_checked box19941_20_gram26_checked

def box19941_20_gram20 : Tree 12 := .split 6 0x40b1b031b073708187b381b3 4 11 (35859546445316) box19941_20_gram21 box19941_20_gram24
private theorem box19941_20_gram20_checked : box19941_20_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram20_run box19941_20_gram20_left_eq box19941_20_gram20_right_eq box19941_20_gram21_checked box19941_20_gram24_checked

def box19941_20_gram18 : Tree 12 := .split 1 0xb731 3 11 (-150397822255977) box19941_20_gram19 box19941_20_gram20
private theorem box19941_20_gram18_checked : box19941_20_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram18_run box19941_20_gram18_left_eq box19941_20_gram18_right_eq box19941_20_gram19_checked box19941_20_gram20_checked

def box19941_20_gram14 : Tree 12 := .split 0 0x0 1 11 (35859546445316) box19941_20_gram15 box19941_20_gram18
private theorem box19941_20_gram14_checked : box19941_20_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram14_run box19941_20_gram14_left_eq box19941_20_gram14_right_eq box19941_20_gram15_checked box19941_20_gram18_checked

private def box19941_20_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram13_right.bind (run row19941Orientation.signs 3 0x405174ba54b1))).map Grid.toRows)
private def box19941_20_gram27_run0 : Option (Grid 12) := box19941_20_gram27_run0Rows.map Grid.ofRows
private theorem box19941_20_gram27_run0_eq : (box19941_20_gram13_right.bind (run row19941Orientation.signs 3 0x405174ba54b1)) = box19941_20_gram27_run0 := by decide +kernel

private theorem box19941_20_gram27_run : box19941_20_gram13_right.bind (run row19941Orientation.signs 3 0x405174ba54b1) = box19941_20_gram27_run0 :=
  box19941_20_gram27_run0_eq

private def box19941_20_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram27_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram27_left : Option (Grid 12) := box19941_20_gram27_leftRows.map Grid.ofRows
private theorem box19941_20_gram27_left_eq : splitChild? row19941Orientation.signs box19941_20_gram27_run0 0 0 1 11 (35859546445316) false = box19941_20_gram27_left := by decide +kernel

private def box19941_20_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram27_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram27_right : Option (Grid 12) := box19941_20_gram27_rightRows.map Grid.ofRows
private theorem box19941_20_gram27_right_eq : splitChild? row19941Orientation.signs box19941_20_gram27_run0 0 0 1 11 (35859546445316) true = box19941_20_gram27_right := by decide +kernel

private def box19941_20_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram27_left.bind (run row19941Orientation.signs 32 0x615361526532637565326375653263756532637565326375653285b184b063758173653263b140b161b075ba87b3b073b7a1b7a474b1b7a4a5b174b1703174ba71baa1b4b7a4b65274b170b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_20_gram28_run0 : Option (Grid 12) := box19941_20_gram28_run0Rows.map Grid.ofRows
private theorem box19941_20_gram28_run0_eq : (box19941_20_gram27_left.bind (run row19941Orientation.signs 32 0x615361526532637565326375653263756532637565326375653285b184b063758173653263b140b161b075ba87b3b073b7a1b7a474b1b7a4a5b174b1703174ba71baa1b4b7a4b65274b170b1b671b251b051b731b031)) = box19941_20_gram28_run0 := by decide +kernel

private def box19941_20_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram28_run0.bind (run row19941Orientation.signs 11 0x61536152653263756532637565326375653263756532))).map Grid.toRows)
private def box19941_20_gram28_run32 : Option (Grid 12) := box19941_20_gram28_run32Rows.map Grid.ofRows
private theorem box19941_20_gram28_run32_eq : (box19941_20_gram28_run0.bind (run row19941Orientation.signs 11 0x61536152653263756532637565326375653263756532)) = box19941_20_gram28_run32 := by decide +kernel

private theorem box19941_20_gram28_run : box19941_20_gram27_left.bind (run row19941Orientation.signs 43 0x615361526532637565326375653263756532637565326375653285b184b063758173653263b140b161b075ba87b3b073b7a1b7a474b1b7a4a5b174b1703174ba71baa1b4b7a4b65274b170b1b671b251b051b731b031) = box19941_20_gram28_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x615361526532637565326375653263756532637565326375653285b184b063758173653263b140b161b075ba87b3b073b7a1b7a474b1b7a4a5b174b1703174ba71baa1b4b7a4b65274b170b1b671b251b051b731b031 box19941_20_gram28_run0_eq (box19941_20_gram28_run32_eq)

private def box19941_20_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram28_run32 0 0 3 11 (-150397822255977) false).map Grid.toRows)
private def box19941_20_gram28_left : Option (Grid 12) := box19941_20_gram28_leftRows.map Grid.ofRows
private theorem box19941_20_gram28_left_eq : splitChild? row19941Orientation.signs box19941_20_gram28_run32 0 0 3 11 (-150397822255977) false = box19941_20_gram28_left := by decide +kernel

private def box19941_20_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram28_run32 0 0 3 11 (-150397822255977) true).map Grid.toRows)
private def box19941_20_gram28_right : Option (Grid 12) := box19941_20_gram28_rightRows.map Grid.ofRows
private theorem box19941_20_gram28_right_eq : splitChild? row19941Orientation.signs box19941_20_gram28_run32 0 0 3 11 (-150397822255977) true = box19941_20_gram28_right := by decide +kernel

private def box19941_20_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram28_left.bind (run row19941Orientation.signs 13 0x649884b784968675869487b3653275b174b164b153b1b671b731))).map Grid.toRows)
private def box19941_20_gram29_run0 : Option (Grid 12) := box19941_20_gram29_run0Rows.map Grid.ofRows
private theorem box19941_20_gram29_run0_eq : (box19941_20_gram28_left.bind (run row19941Orientation.signs 13 0x649884b784968675869487b3653275b174b164b153b1b671b731)) = box19941_20_gram29_run0 := by decide +kernel

private theorem box19941_20_gram29_run : box19941_20_gram28_left.bind (run row19941Orientation.signs 13 0x649884b784968675869487b3653275b174b164b153b1b671b731) = box19941_20_gram29_run0 :=
  box19941_20_gram29_run0_eq

def box19941_20_gram29 : Tree 12 := .close 13 0x649884b784968675869487b3653275b174b164b153b1b671b731
private theorem box19941_20_gram29_checked : box19941_20_gram29.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram28_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram29_run (by decide +kernel)

private def box19941_20_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram28_right.bind (run row19941Orientation.signs 29 0x7186817661b486946152653264b163b184b0b64064988496867561b460b48694653285b1803184b0649886756375869487b381b3b07364b1b671))).map Grid.toRows)
private def box19941_20_gram30_run0 : Option (Grid 12) := box19941_20_gram30_run0Rows.map Grid.ofRows
private theorem box19941_20_gram30_run0_eq : (box19941_20_gram28_right.bind (run row19941Orientation.signs 29 0x7186817661b486946152653264b163b184b0b64064988496867561b460b48694653285b1803184b0649886756375869487b381b3b07364b1b671)) = box19941_20_gram30_run0 := by decide +kernel

private theorem box19941_20_gram30_run : box19941_20_gram28_right.bind (run row19941Orientation.signs 29 0x7186817661b486946152653264b163b184b0b64064988496867561b460b48694653285b1803184b0649886756375869487b381b3b07364b1b671) = box19941_20_gram30_run0 :=
  box19941_20_gram30_run0_eq

def box19941_20_gram30 : Tree 12 := .close 29 0x7186817661b486946152653264b163b184b0b64064988496867561b460b48694653285b1803184b0649886756375869487b381b3b07364b1b671
private theorem box19941_20_gram30_checked : box19941_20_gram30.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram28_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram30_run (by decide +kernel)

def box19941_20_gram28 : Tree 12 := .split 43 0x615361526532637565326375653263756532637565326375653285b184b063758173653263b140b161b075ba87b3b073b7a1b7a474b1b7a4a5b174b1703174ba71baa1b4b7a4b65274b170b1b671b251b051b731b031 3 11 (-150397822255977) box19941_20_gram29 box19941_20_gram30
private theorem box19941_20_gram28_checked : box19941_20_gram28.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram27_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram28_run box19941_20_gram28_left_eq box19941_20_gram28_right_eq box19941_20_gram29_checked box19941_20_gram30_checked

private def box19941_20_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram27_right.bind (run row19941Orientation.signs 9 0x703174ba71baa1b470b4b652b251b731b031))).map Grid.toRows)
private def box19941_20_gram31_run0 : Option (Grid 12) := box19941_20_gram31_run0Rows.map Grid.ofRows
private theorem box19941_20_gram31_run0_eq : (box19941_20_gram27_right.bind (run row19941Orientation.signs 9 0x703174ba71baa1b470b4b652b251b731b031)) = box19941_20_gram31_run0 := by decide +kernel

private theorem box19941_20_gram31_run : box19941_20_gram27_right.bind (run row19941Orientation.signs 9 0x703174ba71baa1b470b4b652b251b731b031) = box19941_20_gram31_run0 :=
  box19941_20_gram31_run0_eq

private def box19941_20_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram31_run0 0 0 3 11 (-150397822255977) false).map Grid.toRows)
private def box19941_20_gram31_left : Option (Grid 12) := box19941_20_gram31_leftRows.map Grid.ofRows
private theorem box19941_20_gram31_left_eq : splitChild? row19941Orientation.signs box19941_20_gram31_run0 0 0 3 11 (-150397822255977) false = box19941_20_gram31_left := by decide +kernel

private def box19941_20_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram31_run0 0 0 3 11 (-150397822255977) true).map Grid.toRows)
private def box19941_20_gram31_right : Option (Grid 12) := box19941_20_gram31_rightRows.map Grid.ofRows
private theorem box19941_20_gram31_right_eq : splitChild? row19941Orientation.signs box19941_20_gram31_run0 0 0 3 11 (-150397822255977) true = box19941_20_gram31_right := by decide +kernel

private def box19941_20_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram31_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a174ba71bab1a7b7a474b1b731))).map Grid.toRows)
private def box19941_20_gram32_run0 : Option (Grid 12) := box19941_20_gram32_run0Rows.map Grid.ofRows
private theorem box19941_20_gram32_run0_eq : (box19941_20_gram31_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a174ba71bab1a7b7a474b1b731)) = box19941_20_gram32_run0 := by decide +kernel

private theorem box19941_20_gram32_run : box19941_20_gram31_left.bind (run row19941Orientation.signs 9 0xb7a474b1b7a174ba71bab1a7b7a474b1b731) = box19941_20_gram32_run0 :=
  box19941_20_gram32_run0_eq

def box19941_20_gram32 : Tree 12 := .close 9 0xb7a474b1b7a174ba71bab1a7b7a474b1b731
private theorem box19941_20_gram32_checked : box19941_20_gram32.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram31_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram32_run (by decide +kernel)

private def box19941_20_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram31_right.bind (run row19941Orientation.signs 4 0x61b0b671b031b073))).map Grid.toRows)
private def box19941_20_gram33_run0 : Option (Grid 12) := box19941_20_gram33_run0Rows.map Grid.ofRows
private theorem box19941_20_gram33_run0_eq : (box19941_20_gram31_right.bind (run row19941Orientation.signs 4 0x61b0b671b031b073)) = box19941_20_gram33_run0 := by decide +kernel

private theorem box19941_20_gram33_run : box19941_20_gram31_right.bind (run row19941Orientation.signs 4 0x61b0b671b031b073) = box19941_20_gram33_run0 :=
  box19941_20_gram33_run0_eq

private def box19941_20_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram33_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram33_left : Option (Grid 12) := box19941_20_gram33_leftRows.map Grid.ofRows
private theorem box19941_20_gram33_left_eq : splitChild? row19941Orientation.signs box19941_20_gram33_run0 0 0 4 11 (58767201607448) false = box19941_20_gram33_left := by decide +kernel

private def box19941_20_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram33_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram33_right : Option (Grid 12) := box19941_20_gram33_rightRows.map Grid.ofRows
private theorem box19941_20_gram33_right_eq : splitChild? row19941Orientation.signs box19941_20_gram33_run0 0 0 4 11 (58767201607448) true = box19941_20_gram33_right := by decide +kernel

private def box19941_20_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram33_left.bind (run row19941Orientation.signs 32 0x807686758694607487b385736052653274b164b140b1b7a1b6715371703184b061b075ba74ba71ba637575b461b460b450b4b7a4b674a17487b3b07360526532a5b174b1b7a1b67164b0637074ba71baa1b460b450b4b7a474b154b140b1))).map Grid.toRows)
private def box19941_20_gram34_run0 : Option (Grid 12) := box19941_20_gram34_run0Rows.map Grid.ofRows
private theorem box19941_20_gram34_run0_eq : (box19941_20_gram33_left.bind (run row19941Orientation.signs 32 0x807686758694607487b385736052653274b164b140b1b7a1b6715371703184b061b075ba74ba71ba637575b461b460b450b4b7a4b674a17487b3b07360526532a5b174b1b7a1b67164b0637074ba71baa1b460b450b4b7a474b154b140b1)) = box19941_20_gram34_run0 := by decide +kernel

private def box19941_20_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram34_run0.bind (run row19941Orientation.signs 15 0x807686758694607487b385736052653274b164b140b1b7a1b67153717031))).map Grid.toRows)
private def box19941_20_gram34_run32 : Option (Grid 12) := box19941_20_gram34_run32Rows.map Grid.ofRows
private theorem box19941_20_gram34_run32_eq : (box19941_20_gram34_run0.bind (run row19941Orientation.signs 15 0x807686758694607487b385736052653274b164b140b1b7a1b67153717031)) = box19941_20_gram34_run32 := by decide +kernel

private theorem box19941_20_gram34_run : box19941_20_gram33_left.bind (run row19941Orientation.signs 47 0x807686758694607487b385736052653274b164b140b1b7a1b6715371703184b061b075ba74ba71ba637575b461b460b450b4b7a4b674a17487b3b07360526532a5b174b1b7a1b67164b0637074ba71baa1b460b450b4b7a474b154b140b1) = box19941_20_gram34_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x807686758694607487b385736052653274b164b140b1b7a1b6715371703184b061b075ba74ba71ba637575b461b460b450b4b7a4b674a17487b3b07360526532a5b174b1b7a1b67164b0637074ba71baa1b460b450b4b7a474b154b140b1 box19941_20_gram34_run0_eq (box19941_20_gram34_run32_eq)

def box19941_20_gram34 : Tree 12 := .close 47 0x807686758694607487b385736052653274b164b140b1b7a1b6715371703184b061b075ba74ba71ba637575b461b460b450b4b7a4b674a17487b3b07360526532a5b174b1b7a1b67164b0637074ba71baa1b460b450b4b7a474b154b140b1
private theorem box19941_20_gram34_checked : box19941_20_gram34.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram33_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram34_run (by decide +kernel)

private def box19941_20_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram33_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4))).map Grid.toRows)
private def box19941_20_gram35_run0 : Option (Grid 12) := box19941_20_gram35_run0Rows.map Grid.ofRows
private theorem box19941_20_gram35_run0_eq : (box19941_20_gram33_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4)) = box19941_20_gram35_run0 := by decide +kernel

private theorem box19941_20_gram35_run : box19941_20_gram33_right.bind (run row19941Orientation.signs 2 0xb1a7a1b4) = box19941_20_gram35_run0 :=
  box19941_20_gram35_run0_eq

def box19941_20_gram35 : Tree 12 := .close 2 0xb1a7a1b4
private theorem box19941_20_gram35_checked : box19941_20_gram35.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram33_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram35_run (by decide +kernel)

def box19941_20_gram33 : Tree 12 := .split 4 0x61b0b671b031b073 4 11 (58767201607448) box19941_20_gram34 box19941_20_gram35
private theorem box19941_20_gram33_checked : box19941_20_gram33.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram31_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram33_run box19941_20_gram33_left_eq box19941_20_gram33_right_eq box19941_20_gram34_checked box19941_20_gram35_checked

def box19941_20_gram31 : Tree 12 := .split 9 0x703174ba71baa1b470b4b652b251b731b031 3 11 (-150397822255977) box19941_20_gram32 box19941_20_gram33
private theorem box19941_20_gram31_checked : box19941_20_gram31.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram27_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram31_run box19941_20_gram31_left_eq box19941_20_gram31_right_eq box19941_20_gram32_checked box19941_20_gram33_checked

def box19941_20_gram27 : Tree 12 := .split 3 0x405174ba54b1 1 11 (35859546445316) box19941_20_gram28 box19941_20_gram31
private theorem box19941_20_gram27_checked : box19941_20_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram27_run box19941_20_gram27_left_eq box19941_20_gram27_right_eq box19941_20_gram28_checked box19941_20_gram31_checked

def box19941_20_gram13 : Tree 12 := .split 6 0x7083817393b887b381b3b731 4 11 (47313374026382) box19941_20_gram14 box19941_20_gram27
theorem box19941_20_gram13_checked : box19941_20_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram13_run box19941_20_gram13_left_eq box19941_20_gram13_right_eq box19941_20_gram14_checked box19941_20_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
