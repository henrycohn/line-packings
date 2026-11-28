module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram12_left.bind (run row19941Orientation.signs 6 0x817393b887b381b3b731b031))).map Grid.toRows)
private def box19941_18_gram13_run0 : Option (Grid 12) := box19941_18_gram13_run0Rows.map Grid.ofRows
private theorem box19941_18_gram13_run0_eq : (box19941_18_gram12_left.bind (run row19941Orientation.signs 6 0x817393b887b381b3b731b031)) = box19941_18_gram13_run0 := by decide +kernel

private theorem box19941_18_gram13_run : box19941_18_gram12_left.bind (run row19941Orientation.signs 6 0x817393b887b381b3b731b031) = box19941_18_gram13_run0 :=
  box19941_18_gram13_run0_eq

private def box19941_18_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram13_run0 0 0 4 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram13_left : Option (Grid 12) := box19941_18_gram13_leftRows.map Grid.ofRows
private theorem box19941_18_gram13_left_eq : splitChild? row19941Orientation.signs box19941_18_gram13_run0 0 0 4 11 (46314921535971) false = box19941_18_gram13_left := by decide +kernel

private def box19941_18_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram13_run0 0 0 4 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram13_right : Option (Grid 12) := box19941_18_gram13_rightRows.map Grid.ofRows
private theorem box19941_18_gram13_right_eq : splitChild? row19941Orientation.signs box19941_18_gram13_run0 0 0 4 11 (46314921535971) true = box19941_18_gram13_right := by decide +kernel

private theorem box19941_18_gram14_run : box19941_18_gram13_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram13_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram13_left

private def box19941_18_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram13_left 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram14_left : Option (Grid 12) := box19941_18_gram14_leftRows.map Grid.ofRows
private theorem box19941_18_gram14_left_eq : splitChild? row19941Orientation.signs box19941_18_gram13_left 0 0 1 11 (34816164198942) false = box19941_18_gram14_left := by decide +kernel

private def box19941_18_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram13_left 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram14_right : Option (Grid 12) := box19941_18_gram14_rightRows.map Grid.ofRows
private theorem box19941_18_gram14_right_eq : splitChild? row19941Orientation.signs box19941_18_gram13_left 0 0 1 11 (34816164198942) true = box19941_18_gram14_right := by decide +kernel

private def box19941_18_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram14_left.bind (run row19941Orientation.signs 6 0xb652b05254b142b1b251b941))).map Grid.toRows)
private def box19941_18_gram15_run0 : Option (Grid 12) := box19941_18_gram15_run0Rows.map Grid.ofRows
private theorem box19941_18_gram15_run0_eq : (box19941_18_gram14_left.bind (run row19941Orientation.signs 6 0xb652b05254b142b1b251b941)) = box19941_18_gram15_run0 := by decide +kernel

private theorem box19941_18_gram15_run : box19941_18_gram14_left.bind (run row19941Orientation.signs 6 0xb652b05254b142b1b251b941) = box19941_18_gram15_run0 :=
  box19941_18_gram15_run0_eq

private def box19941_18_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram15_run0 0 0 3 11 (-149803737569231) false).map Grid.toRows)
private def box19941_18_gram15_left : Option (Grid 12) := box19941_18_gram15_leftRows.map Grid.ofRows
private theorem box19941_18_gram15_left_eq : splitChild? row19941Orientation.signs box19941_18_gram15_run0 0 0 3 11 (-149803737569231) false = box19941_18_gram15_left := by decide +kernel

private def box19941_18_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram15_run0 0 0 3 11 (-149803737569231) true).map Grid.toRows)
private def box19941_18_gram15_right : Option (Grid 12) := box19941_18_gram15_rightRows.map Grid.ofRows
private theorem box19941_18_gram15_right_eq : splitChild? row19941Orientation.signs box19941_18_gram15_run0 0 0 3 11 (-149803737569231) true = box19941_18_gram15_right := by decide +kernel

private def box19941_18_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052653264b163b1b671b251502186b02130321061b421535362b65261526052653264b163b1b671b251502184b021306120321060b4215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_18_gram16_run0 : Option (Grid 12) := box19941_18_gram16_run0Rows.map Grid.ofRows
private theorem box19941_18_gram16_run0_eq : (box19941_18_gram15_left.bind (run row19941Orientation.signs 32 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052653264b163b1b671b251502186b02130321061b421535362b65261526052653264b163b1b671b251502184b021306120321060b4215353b140b1b671b731b031)) = box19941_18_gram16_run0 := by decide +kernel

private def box19941_18_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram16_run0.bind (run row19941Orientation.signs 16 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052))).map Grid.toRows)
private def box19941_18_gram16_run32 : Option (Grid 12) := box19941_18_gram16_run32Rows.map Grid.ofRows
private theorem box19941_18_gram16_run32_eq : (box19941_18_gram16_run0.bind (run row19941Orientation.signs 16 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052)) = box19941_18_gram16_run32 := by decide +kernel

private theorem box19941_18_gram16_run : box19941_18_gram15_left.bind (run row19941Orientation.signs 48 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052653264b163b1b671b251502186b02130321061b421535362b65261526052653264b163b1b671b251502184b021306120321060b4215353b140b1b671b731b031) = box19941_18_gram16_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052653264b163b1b671b251502186b02130321061b421535362b65261526052653264b163b1b671b251502184b021306120321060b4215353b140b1b671b731b031 box19941_18_gram16_run0_eq (box19941_18_gram16_run32_eq)

def box19941_18_gram16 : Tree 12 := .close 48 0x5362653263b15361b640321063b86498849661b4869421535362b65261526052653264b163b1b671b251502186b02130321061b421535362b65261526052653264b163b1b671b251502184b021306120321060b4215353b140b1b671b731b031
private theorem box19941_18_gram16_checked : box19941_18_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram15_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram16_run (by decide +kernel)

private def box19941_18_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram15_right.bind (run row19941Orientation.signs 32 0x439093b89043906260b1b94090b861b4b9439243906260b1b671903161b093b861b49184b9439243b67184b064b061b093b84253b94343b1b671803143b081b340b1b031))).map Grid.toRows)
private def box19941_18_gram17_run0 : Option (Grid 12) := box19941_18_gram17_run0Rows.map Grid.ofRows
private theorem box19941_18_gram17_run0_eq : (box19941_18_gram15_right.bind (run row19941Orientation.signs 32 0x439093b89043906260b1b94090b861b4b9439243906260b1b671903161b093b861b49184b9439243b67184b064b061b093b84253b94343b1b671803143b081b340b1b031)) = box19941_18_gram17_run0 := by decide +kernel

private def box19941_18_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram17_run0.bind (run row19941Orientation.signs 2 0x439093b8))).map Grid.toRows)
private def box19941_18_gram17_run32 : Option (Grid 12) := box19941_18_gram17_run32Rows.map Grid.ofRows
private theorem box19941_18_gram17_run32_eq : (box19941_18_gram17_run0.bind (run row19941Orientation.signs 2 0x439093b8)) = box19941_18_gram17_run32 := by decide +kernel

private theorem box19941_18_gram17_run : box19941_18_gram15_right.bind (run row19941Orientation.signs 34 0x439093b89043906260b1b94090b861b4b9439243906260b1b671903161b093b861b49184b9439243b67184b064b061b093b84253b94343b1b671803143b081b340b1b031) = box19941_18_gram17_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x439093b89043906260b1b94090b861b4b9439243906260b1b671903161b093b861b49184b9439243b67184b064b061b093b84253b94343b1b671803143b081b340b1b031 box19941_18_gram17_run0_eq (box19941_18_gram17_run32_eq)

def box19941_18_gram17 : Tree 12 := .close 34 0x439093b89043906260b1b94090b861b4b9439243906260b1b671903161b093b861b49184b9439243b67184b064b061b093b84253b94343b1b671803143b081b340b1b031
private theorem box19941_18_gram17_checked : box19941_18_gram17.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram15_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram17_run (by decide +kernel)

def box19941_18_gram15 : Tree 12 := .split 6 0xb652b05254b142b1b251b941 3 11 (-149803737569231) box19941_18_gram16 box19941_18_gram17
private theorem box19941_18_gram15_checked : box19941_18_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram14_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram15_run box19941_18_gram15_left_eq box19941_18_gram15_right_eq box19941_18_gram16_checked box19941_18_gram17_checked

private def box19941_18_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram14_right.bind (run row19941Orientation.signs 2 0x54b1b731))).map Grid.toRows)
private def box19941_18_gram18_run0 : Option (Grid 12) := box19941_18_gram18_run0Rows.map Grid.ofRows
private theorem box19941_18_gram18_run0_eq : (box19941_18_gram14_right.bind (run row19941Orientation.signs 2 0x54b1b731)) = box19941_18_gram18_run0 := by decide +kernel

private theorem box19941_18_gram18_run : box19941_18_gram14_right.bind (run row19941Orientation.signs 2 0x54b1b731) = box19941_18_gram18_run0 :=
  box19941_18_gram18_run0_eq

private def box19941_18_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram18_run0 0 0 3 11 (-149803737569231) false).map Grid.toRows)
private def box19941_18_gram18_left : Option (Grid 12) := box19941_18_gram18_leftRows.map Grid.ofRows
private theorem box19941_18_gram18_left_eq : splitChild? row19941Orientation.signs box19941_18_gram18_run0 0 0 3 11 (-149803737569231) false = box19941_18_gram18_left := by decide +kernel

private def box19941_18_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram18_run0 0 0 3 11 (-149803737569231) true).map Grid.toRows)
private def box19941_18_gram18_right : Option (Grid 12) := box19941_18_gram18_rightRows.map Grid.ofRows
private theorem box19941_18_gram18_right_eq : splitChild? row19941Orientation.signs box19941_18_gram18_run0 0 0 3 11 (-149803737569231) true = box19941_18_gram18_right := by decide +kernel

private def box19941_18_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram18_left.bind (run row19941Orientation.signs 22 0x5362532121303210215353622130321021535362213032102153213032102153653265b163b153b1b671b731))).map Grid.toRows)
private def box19941_18_gram19_run0 : Option (Grid 12) := box19941_18_gram19_run0Rows.map Grid.ofRows
private theorem box19941_18_gram19_run0_eq : (box19941_18_gram18_left.bind (run row19941Orientation.signs 22 0x5362532121303210215353622130321021535362213032102153213032102153653265b163b153b1b671b731)) = box19941_18_gram19_run0 := by decide +kernel

private theorem box19941_18_gram19_run : box19941_18_gram18_left.bind (run row19941Orientation.signs 22 0x5362532121303210215353622130321021535362213032102153213032102153653265b163b153b1b671b731) = box19941_18_gram19_run0 :=
  box19941_18_gram19_run0_eq

def box19941_18_gram19 : Tree 12 := .close 22 0x5362532121303210215353622130321021535362213032102153213032102153653265b163b153b1b671b731
private theorem box19941_18_gram19_checked : box19941_18_gram19.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram18_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram19_run (by decide +kernel)

private def box19941_18_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram18_right.bind (run row19941Orientation.signs 19 0xb67161b0b67161b0b67161b060526520431060b450b440b1b671b0317183b073708187b381b3))).map Grid.toRows)
private def box19941_18_gram20_run0 : Option (Grid 12) := box19941_18_gram20_run0Rows.map Grid.ofRows
private theorem box19941_18_gram20_run0_eq : (box19941_18_gram18_right.bind (run row19941Orientation.signs 19 0xb67161b0b67161b0b67161b060526520431060b450b440b1b671b0317183b073708187b381b3)) = box19941_18_gram20_run0 := by decide +kernel

private theorem box19941_18_gram20_run : box19941_18_gram18_right.bind (run row19941Orientation.signs 19 0xb67161b0b67161b0b67161b060526520431060b450b440b1b671b0317183b073708187b381b3) = box19941_18_gram20_run0 :=
  box19941_18_gram20_run0_eq

private def box19941_18_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram20_run0 0 0 4 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram20_left : Option (Grid 12) := box19941_18_gram20_leftRows.map Grid.ofRows
private theorem box19941_18_gram20_left_eq : splitChild? row19941Orientation.signs box19941_18_gram20_run0 0 0 4 11 (34816164198942) false = box19941_18_gram20_left := by decide +kernel

private def box19941_18_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram20_run0 0 0 4 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram20_right : Option (Grid 12) := box19941_18_gram20_rightRows.map Grid.ofRows
private theorem box19941_18_gram20_right_eq : splitChild? row19941Orientation.signs box19941_18_gram20_run0 0 0 4 11 (34816164198942) true = box19941_18_gram20_right := by decide +kernel

private def box19941_18_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram20_left.bind (run row19941Orientation.signs 31 0x4093906260b192719761726193b861b4b964976464b061b0b680869491849084b652605250b1b251904184b064b0743050b4918474b154b143b140b184b0))).map Grid.toRows)
private def box19941_18_gram21_run0 : Option (Grid 12) := box19941_18_gram21_run0Rows.map Grid.ofRows
private theorem box19941_18_gram21_run0_eq : (box19941_18_gram20_left.bind (run row19941Orientation.signs 31 0x4093906260b192719761726193b861b4b964976464b061b0b680869491849084b652605250b1b251904184b064b0743050b4918474b154b143b140b184b0)) = box19941_18_gram21_run0 := by decide +kernel

private theorem box19941_18_gram21_run : box19941_18_gram20_left.bind (run row19941Orientation.signs 31 0x4093906260b192719761726193b861b4b964976464b061b0b680869491849084b652605250b1b251904184b064b0743050b4918474b154b143b140b184b0) = box19941_18_gram21_run0 :=
  box19941_18_gram21_run0_eq

def box19941_18_gram21 : Tree 12 := .close 31 0x4093906260b192719761726193b861b4b964976464b061b0b680869491849084b652605250b1b251904184b064b0743050b4918474b154b143b140b184b0
private theorem box19941_18_gram21_checked : box19941_18_gram21.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram20_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram21_run (by decide +kernel)

private def box19941_18_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram20_right.bind (run row19941Orientation.signs 22 0x8094906292719761726161b061b460b4976464b0b68086949184605250b184b064b074ba60b450b474b140b1))).map Grid.toRows)
private def box19941_18_gram22_run0 : Option (Grid 12) := box19941_18_gram22_run0Rows.map Grid.ofRows
private theorem box19941_18_gram22_run0_eq : (box19941_18_gram20_right.bind (run row19941Orientation.signs 22 0x8094906292719761726161b061b460b4976464b0b68086949184605250b184b064b074ba60b450b474b140b1)) = box19941_18_gram22_run0 := by decide +kernel

private theorem box19941_18_gram22_run : box19941_18_gram20_right.bind (run row19941Orientation.signs 22 0x8094906292719761726161b061b460b4976464b0b68086949184605250b184b064b074ba60b450b474b140b1) = box19941_18_gram22_run0 :=
  box19941_18_gram22_run0_eq

def box19941_18_gram22 : Tree 12 := .close 22 0x8094906292719761726161b061b460b4976464b0b68086949184605250b184b064b074ba60b450b474b140b1
private theorem box19941_18_gram22_checked : box19941_18_gram22.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram20_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram22_run (by decide +kernel)

def box19941_18_gram20 : Tree 12 := .split 19 0xb67161b0b67161b0b67161b060526520431060b450b440b1b671b0317183b073708187b381b3 4 11 (34816164198942) box19941_18_gram21 box19941_18_gram22
private theorem box19941_18_gram20_checked : box19941_18_gram20.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram20_run box19941_18_gram20_left_eq box19941_18_gram20_right_eq box19941_18_gram21_checked box19941_18_gram22_checked

def box19941_18_gram18 : Tree 12 := .split 2 0x54b1b731 3 11 (-149803737569231) box19941_18_gram19 box19941_18_gram20
private theorem box19941_18_gram18_checked : box19941_18_gram18.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram14_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram18_run box19941_18_gram18_left_eq box19941_18_gram18_right_eq box19941_18_gram19_checked box19941_18_gram20_checked

def box19941_18_gram14 : Tree 12 := .split 0 0x0 1 11 (34816164198942) box19941_18_gram15 box19941_18_gram18
private theorem box19941_18_gram14_checked : box19941_18_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram13_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram14_run box19941_18_gram14_left_eq box19941_18_gram14_right_eq box19941_18_gram15_checked box19941_18_gram18_checked

private def box19941_18_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram13_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_18_gram23_run0 : Option (Grid 12) := box19941_18_gram23_run0Rows.map Grid.ofRows
private theorem box19941_18_gram23_run0_eq : (box19941_18_gram13_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_18_gram23_run0 := by decide +kernel

private theorem box19941_18_gram23_run : box19941_18_gram13_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_18_gram23_run0 :=
  box19941_18_gram23_run0_eq

private def box19941_18_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram23_run0 0 0 4 11 (57813678873000) false).map Grid.toRows)
private def box19941_18_gram23_left : Option (Grid 12) := box19941_18_gram23_leftRows.map Grid.ofRows
private theorem box19941_18_gram23_left_eq : splitChild? row19941Orientation.signs box19941_18_gram23_run0 0 0 4 11 (57813678873000) false = box19941_18_gram23_left := by decide +kernel

private def box19941_18_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram23_run0 0 0 4 11 (57813678873000) true).map Grid.toRows)
private def box19941_18_gram23_right : Option (Grid 12) := box19941_18_gram23_rightRows.map Grid.ofRows
private theorem box19941_18_gram23_right_eq : splitChild? row19941Orientation.signs box19941_18_gram23_run0 0 0 4 11 (57813678873000) true = box19941_18_gram23_right := by decide +kernel

private def box19941_18_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram23_left.bind (run row19941Orientation.signs 19 0x817387b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b671657171baa1b4b7a474b1))).map Grid.toRows)
private def box19941_18_gram24_run0 : Option (Grid 12) := box19941_18_gram24_run0Rows.map Grid.ofRows
private theorem box19941_18_gram24_run0_eq : (box19941_18_gram23_left.bind (run row19941Orientation.signs 19 0x817387b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b671657171baa1b4b7a474b1)) = box19941_18_gram24_run0 := by decide +kernel

private theorem box19941_18_gram24_run : box19941_18_gram23_left.bind (run row19941Orientation.signs 19 0x817387b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b671657171baa1b4b7a474b1) = box19941_18_gram24_run0 :=
  box19941_18_gram24_run0_eq

private def box19941_18_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram24_run0 0 0 1 11 (34816164198942) false).map Grid.toRows)
private def box19941_18_gram24_left : Option (Grid 12) := box19941_18_gram24_leftRows.map Grid.ofRows
private theorem box19941_18_gram24_left_eq : splitChild? row19941Orientation.signs box19941_18_gram24_run0 0 0 1 11 (34816164198942) false = box19941_18_gram24_left := by decide +kernel

private def box19941_18_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram24_run0 0 0 1 11 (34816164198942) true).map Grid.toRows)
private def box19941_18_gram24_right : Option (Grid 12) := box19941_18_gram24_rightRows.map Grid.ofRows
private theorem box19941_18_gram24_right_eq : splitChild? row19941Orientation.signs box19941_18_gram24_run0 0 0 1 11 (34816164198942) true = box19941_18_gram24_right := by decide +kernel

private def box19941_18_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram24_left.bind (run row19941Orientation.signs 32 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b064b061b075ba637571b461b487b3b0736052653274b163b1b7a1b671507164b061b075ba74ba71baa1b4b7a4b652a5b185b174b140b1b671b251b731b03161b0))).map Grid.toRows)
private def box19941_18_gram25_run0 : Option (Grid 12) := box19941_18_gram25_run0Rows.map Grid.ofRows
private theorem box19941_18_gram25_run0_eq : (box19941_18_gram24_left.bind (run row19941Orientation.signs 32 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b064b061b075ba637571b461b487b3b0736052653274b163b1b7a1b671507164b061b075ba74ba71baa1b4b7a4b652a5b185b174b140b1b671b251b731b03161b0)) = box19941_18_gram25_run0 := by decide +kernel

private def box19941_18_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram25_run0.bind (run row19941Orientation.signs 27 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b0))).map Grid.toRows)
private def box19941_18_gram25_run32 : Option (Grid 12) := box19941_18_gram25_run32Rows.map Grid.ofRows
private theorem box19941_18_gram25_run32_eq : (box19941_18_gram25_run0.bind (run row19941Orientation.signs 27 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b0)) = box19941_18_gram25_run32 := by decide +kernel

private theorem box19941_18_gram25_run : box19941_18_gram24_left.bind (run row19941Orientation.signs 59 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b064b061b075ba637571b461b487b3b0736052653274b163b1b7a1b671507164b061b075ba74ba71baa1b4b7a4b652a5b185b174b140b1b671b251b731b03161b0) = box19941_18_gram25_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b064b061b075ba637571b461b487b3b0736052653274b163b1b7a1b671507164b061b075ba74ba71baa1b4b7a4b652a5b185b174b140b1b671b251b731b03161b0 box19941_18_gram25_run0_eq (box19941_18_gram25_run32_eq)

def box19941_18_gram25 : Tree 12 := .close 59 0x409890b6b98690869076867560b486949764653285b163b1b67164b061b0b640649884968675869481736052653260b1b671507184b064b061b075ba637571b461b487b3b0736052653274b163b1b7a1b671507164b061b075ba74ba71baa1b4b7a4b652a5b185b174b140b1b671b251b731b03161b0
private theorem box19941_18_gram25_checked : box19941_18_gram25.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram24_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram25_run (by decide +kernel)

private def box19941_18_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram24_right.bind (run row19941Orientation.signs 32 0x409890b69076978597659574b0746074976487b36052653285b174b160b140b1b7a1537150719541703184b064b075ba74ba71baa1b461b4b073a5b154b140b1b7a1b671b941b731b03164b061b0))).map Grid.toRows)
private def box19941_18_gram26_run0 : Option (Grid 12) := box19941_18_gram26_run0Rows.map Grid.ofRows
private theorem box19941_18_gram26_run0_eq : (box19941_18_gram24_right.bind (run row19941Orientation.signs 32 0x409890b69076978597659574b0746074976487b36052653285b174b160b140b1b7a1537150719541703184b064b075ba74ba71baa1b461b4b073a5b154b140b1b7a1b671b941b731b03164b061b0)) = box19941_18_gram26_run0 := by decide +kernel

private def box19941_18_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram26_run0.bind (run row19941Orientation.signs 7 0x409890b69076978597659574b074))).map Grid.toRows)
private def box19941_18_gram26_run32 : Option (Grid 12) := box19941_18_gram26_run32Rows.map Grid.ofRows
private theorem box19941_18_gram26_run32_eq : (box19941_18_gram26_run0.bind (run row19941Orientation.signs 7 0x409890b69076978597659574b074)) = box19941_18_gram26_run32 := by decide +kernel

private theorem box19941_18_gram26_run : box19941_18_gram24_right.bind (run row19941Orientation.signs 39 0x409890b69076978597659574b0746074976487b36052653285b174b160b140b1b7a1537150719541703184b064b075ba74ba71baa1b461b4b073a5b154b140b1b7a1b671b941b731b03164b061b0) = box19941_18_gram26_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x409890b69076978597659574b0746074976487b36052653285b174b160b140b1b7a1537150719541703184b064b075ba74ba71baa1b461b4b073a5b154b140b1b7a1b671b941b731b03164b061b0 box19941_18_gram26_run0_eq (box19941_18_gram26_run32_eq)

def box19941_18_gram26 : Tree 12 := .close 39 0x409890b69076978597659574b0746074976487b36052653285b174b160b140b1b7a1537150719541703184b064b075ba74ba71baa1b461b4b073a5b154b140b1b7a1b671b941b731b03164b061b0
private theorem box19941_18_gram26_checked : box19941_18_gram26.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram24_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram26_run (by decide +kernel)

def box19941_18_gram24 : Tree 12 := .split 19 0x817387b3b07370b1b7a1b7a474b1b7a474b1b7a474b1b7a474b1b671657171baa1b4b7a474b1 1 11 (34816164198942) box19941_18_gram25 box19941_18_gram26
private theorem box19941_18_gram24_checked : box19941_18_gram24.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram23_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram24_run box19941_18_gram24_left_eq box19941_18_gram24_right_eq box19941_18_gram25_checked box19941_18_gram26_checked

private def box19941_18_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_18_gram27_run0 : Option (Grid 12) := box19941_18_gram27_run0Rows.map Grid.ofRows
private theorem box19941_18_gram27_run0_eq : (box19941_18_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4)) = box19941_18_gram27_run0 := by decide +kernel

private theorem box19941_18_gram27_run : box19941_18_gram23_right.bind (run row19941Orientation.signs 6 0xb174b17374b1b7a174baa1b4) = box19941_18_gram27_run0 :=
  box19941_18_gram27_run0_eq

def box19941_18_gram27 : Tree 12 := .close 6 0xb174b17374b1b7a174baa1b4
private theorem box19941_18_gram27_checked : box19941_18_gram27.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram23_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram27_run (by decide +kernel)

def box19941_18_gram23 : Tree 12 := .split 1 0x74ba 4 11 (57813678873000) box19941_18_gram24 box19941_18_gram27
private theorem box19941_18_gram23_checked : box19941_18_gram23.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram13_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram23_run box19941_18_gram23_left_eq box19941_18_gram23_right_eq box19941_18_gram24_checked box19941_18_gram27_checked

def box19941_18_gram13 : Tree 12 := .split 6 0x817393b887b381b3b731b031 4 11 (46314921535971) box19941_18_gram14 box19941_18_gram23
theorem box19941_18_gram13_checked : box19941_18_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram12_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram13_run box19941_18_gram13_left_eq box19941_18_gram13_right_eq box19941_18_gram14_checked box19941_18_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
