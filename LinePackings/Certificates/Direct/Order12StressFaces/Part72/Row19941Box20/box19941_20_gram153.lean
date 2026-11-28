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
private def box19941_20_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram127_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_20_gram153_run0 : Option (Grid 12) := box19941_20_gram153_run0Rows.map Grid.ofRows
private theorem box19941_20_gram153_run0_eq : (box19941_20_gram127_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_20_gram153_run0 := by decide +kernel

private theorem box19941_20_gram153_run : box19941_20_gram127_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_20_gram153_run0 :=
  box19941_20_gram153_run0_eq

private def box19941_20_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram153_run0 0 0 3 11 (-148149189728860) false).map Grid.toRows)
private def box19941_20_gram153_left : Option (Grid 12) := box19941_20_gram153_leftRows.map Grid.ofRows
private theorem box19941_20_gram153_left_eq : splitChild? row19941Orientation.signs box19941_20_gram153_run0 0 0 3 11 (-148149189728860) false = box19941_20_gram153_left := by decide +kernel

private def box19941_20_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram153_run0 0 0 3 11 (-148149189728860) true).map Grid.toRows)
private def box19941_20_gram153_right : Option (Grid 12) := box19941_20_gram153_rightRows.map Grid.ofRows
private theorem box19941_20_gram153_right_eq : splitChild? row19941Orientation.signs box19941_20_gram153_run0 0 0 3 11 (-148149189728860) true = box19941_20_gram153_right := by decide +kernel

private def box19941_20_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram153_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram154_run0 : Option (Grid 12) := box19941_20_gram154_run0Rows.map Grid.ofRows
private theorem box19941_20_gram154_run0_eq : (box19941_20_gram153_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram154_run0 := by decide +kernel

private theorem box19941_20_gram154_run : box19941_20_gram153_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram154_run0 :=
  box19941_20_gram154_run0_eq

def box19941_20_gram154 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram154_checked : box19941_20_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram154_run (by decide +kernel)

private theorem box19941_20_gram155_run : box19941_20_gram153_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram153_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram153_right

private def box19941_20_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram153_right 0 0 1 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram155_left : Option (Grid 12) := box19941_20_gram155_leftRows.map Grid.ofRows
private theorem box19941_20_gram155_left_eq : splitChild? row19941Orientation.signs box19941_20_gram153_right 0 0 1 11 (93128684350646) false = box19941_20_gram155_left := by decide +kernel

private def box19941_20_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram153_right 0 0 1 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram155_right : Option (Grid 12) := box19941_20_gram155_rightRows.map Grid.ofRows
private theorem box19941_20_gram155_right_eq : splitChild? row19941Orientation.signs box19941_20_gram153_right 0 0 1 11 (93128684350646) true = box19941_20_gram155_right := by decide +kernel

private def box19941_20_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram155_left.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674b073615365b264b1b671b471b74174ba63b8b6a771b470b4a674b07364b1b671b471b74174bab6a770b4a674b74174ba64b1b671b74174bab652b251b051b741))).map Grid.toRows)
private def box19941_20_gram156_run0 : Option (Grid 12) := box19941_20_gram156_run0Rows.map Grid.ofRows
private theorem box19941_20_gram156_run0_eq : (box19941_20_gram155_left.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674b073615365b264b1b671b471b74174ba63b8b6a771b470b4a674b07364b1b671b471b74174bab6a770b4a674b74174ba64b1b671b74174bab652b251b051b741)) = box19941_20_gram156_run0 := by decide +kernel

private def box19941_20_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_run0.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674))).map Grid.toRows)
private def box19941_20_gram156_run32 : Option (Grid 12) := box19941_20_gram156_run32Rows.map Grid.ofRows
private theorem box19941_20_gram156_run32_eq : (box19941_20_gram156_run0.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674)) = box19941_20_gram156_run32 := by decide +kernel

private def box19941_20_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_run32.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a7))).map Grid.toRows)
private def box19941_20_gram156_run64 : Option (Grid 12) := box19941_20_gram156_run64Rows.map Grid.ofRows
private theorem box19941_20_gram156_run64_eq : (box19941_20_gram156_run32.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a7)) = box19941_20_gram156_run64 := by decide +kernel

private def box19941_20_gram156_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_run64.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7))).map Grid.toRows)
private def box19941_20_gram156_run96 : Option (Grid 12) := box19941_20_gram156_run96Rows.map Grid.ofRows
private theorem box19941_20_gram156_run96_eq : (box19941_20_gram156_run64.bind (run row19941Orientation.signs 32 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7)) = box19941_20_gram156_run96 := by decide +kernel

private def box19941_20_gram156_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_run96.bind (run row19941Orientation.signs 20 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094))).map Grid.toRows)
private def box19941_20_gram156_run128 : Option (Grid 12) := box19941_20_gram156_run128Rows.map Grid.ofRows
private theorem box19941_20_gram156_run128_eq : (box19941_20_gram156_run96.bind (run row19941Orientation.signs 20 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094)) = box19941_20_gram156_run128 := by decide +kernel

private theorem box19941_20_gram156_run : box19941_20_gram155_left.bind (run row19941Orientation.signs 148 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674b073615365b264b1b671b471b74174ba63b8b6a771b470b4a674b07364b1b671b471b74174bab6a770b4a674b74174ba64b1b671b74174bab652b251b051b741) = box19941_20_gram156_run128 :=
  run_from_eq row19941Orientation.signs 32 116 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674b073615365b264b1b671b471b74174ba63b8b6a771b470b4a674b07364b1b671b471b74174bab6a770b4a674b74174ba64b1b671b74174bab652b251b051b741 box19941_20_gram156_run0_eq (run_from_eq row19941Orientation.signs 32 84 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674 box19941_20_gram156_run32_eq (run_from_eq row19941Orientation.signs 32 52 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a7 box19941_20_gram156_run64_eq (run_from_eq row19941Orientation.signs 32 20 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7 box19941_20_gram156_run96_eq (box19941_20_gram156_run128_eq))))

private def box19941_20_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram156_run128 0 0 3 11 (-132092764620820) false).map Grid.toRows)
private def box19941_20_gram156_left : Option (Grid 12) := box19941_20_gram156_leftRows.map Grid.ofRows
private theorem box19941_20_gram156_left_eq : splitChild? row19941Orientation.signs box19941_20_gram156_run128 0 0 3 11 (-132092764620820) false = box19941_20_gram156_left := by decide +kernel

private def box19941_20_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram156_run128 0 0 3 11 (-132092764620820) true).map Grid.toRows)
private def box19941_20_gram156_right : Option (Grid 12) := box19941_20_gram156_rightRows.map Grid.ofRows
private theorem box19941_20_gram156_right_eq : splitChild? row19941Orientation.signs box19941_20_gram156_run128 0 0 3 11 (-132092764620820) true = box19941_20_gram156_right := by decide +kernel

private def box19941_20_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_left.bind (run row19941Orientation.signs 24 0xb291b961b2619261b9802130612032102196b26561b46094b6749174907490626152653264b163b1b731b03197406120))).map Grid.toRows)
private def box19941_20_gram157_run0 : Option (Grid 12) := box19941_20_gram157_run0Rows.map Grid.ofRows
private theorem box19941_20_gram157_run0_eq : (box19941_20_gram156_left.bind (run row19941Orientation.signs 24 0xb291b961b2619261b9802130612032102196b26561b46094b6749174907490626152653264b163b1b731b03197406120)) = box19941_20_gram157_run0 := by decide +kernel

private theorem box19941_20_gram157_run : box19941_20_gram156_left.bind (run row19941Orientation.signs 24 0xb291b961b2619261b9802130612032102196b26561b46094b6749174907490626152653264b163b1b731b03197406120) = box19941_20_gram157_run0 :=
  box19941_20_gram157_run0_eq

def box19941_20_gram157 : Tree 12 := .close 24 0xb291b961b2619261b9802130612032102196b26561b46094b6749174907490626152653264b163b1b731b03197406120
private theorem box19941_20_gram157_checked : box19941_20_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram156_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram157_run (by decide +kernel)

private def box19941_20_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram156_right.bind (run row19941Orientation.signs 32 0x931093b8917490749062605250b140b1b091b471b9619261974021306120321074bab6a7219661b4609491749074b073906264b140b1b691b471b74197406120))).map Grid.toRows)
private def box19941_20_gram158_run0 : Option (Grid 12) := box19941_20_gram158_run0Rows.map Grid.ofRows
private theorem box19941_20_gram158_run0_eq : (box19941_20_gram156_right.bind (run row19941Orientation.signs 32 0x931093b8917490749062605250b140b1b091b471b9619261974021306120321074bab6a7219661b4609491749074b073906264b140b1b691b471b74197406120)) = box19941_20_gram158_run0 := by decide +kernel

private theorem box19941_20_gram158_run : box19941_20_gram156_right.bind (run row19941Orientation.signs 32 0x931093b8917490749062605250b140b1b091b471b9619261974021306120321074bab6a7219661b4609491749074b073906264b140b1b691b471b74197406120) = box19941_20_gram158_run0 :=
  box19941_20_gram158_run0_eq

def box19941_20_gram158 : Tree 12 := .close 32 0x931093b8917490749062605250b140b1b091b471b9619261974021306120321074bab6a7219661b4609491749074b073906264b140b1b691b471b74197406120
private theorem box19941_20_gram158_checked : box19941_20_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram158_run (by decide +kernel)

def box19941_20_gram156 : Tree 12 := .split 148 0x74ba64976094b97491749074906292b140b1b4719761b7417031612074ba6497b26571b461b46094b97491749074906292b140b1b4719761b74174bab6a7b26571b461b46094b674a6749174907490626152653264b192b140b1b4719761b741903174ba63b8b6a7b26561b460b4b974b674a67491746152653264b140b1b47193719761b74174ba63b8b6a771b461b4b674a67491746152653264b1b671b471b74174ba63b8b6a797b471b461b491a4a974a6746152653264b1b671b471b74174ba63b8b6a7a1b471b461b4a67461526052653264b150b1b671b471b74174ba63b8b6a771b4a674b073615365b264b1b671b471b74174ba63b8b6a771b470b4a674b07364b1b671b471b74174bab6a770b4a674b74174ba64b1b671b74174bab652b251b051b741 3 11 (-132092764620820) box19941_20_gram157 box19941_20_gram158
private theorem box19941_20_gram156_checked : box19941_20_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram155_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram156_run box19941_20_gram156_left_eq box19941_20_gram156_right_eq box19941_20_gram157_checked box19941_20_gram158_checked

private def box19941_20_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram155_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_20_gram159_run0 : Option (Grid 12) := box19941_20_gram159_run0Rows.map Grid.ofRows
private theorem box19941_20_gram159_run0_eq : (box19941_20_gram155_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_20_gram159_run0 := by decide +kernel

private theorem box19941_20_gram159_run : box19941_20_gram155_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_20_gram159_run0 :=
  box19941_20_gram159_run0_eq

def box19941_20_gram159 : Tree 12 := .close 1 0xb031
private theorem box19941_20_gram159_checked : box19941_20_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram155_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram159_run (by decide +kernel)

def box19941_20_gram155 : Tree 12 := .split 0 0x0 1 11 (93128684350646) box19941_20_gram156 box19941_20_gram159
private theorem box19941_20_gram155_checked : box19941_20_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram155_run box19941_20_gram155_left_eq box19941_20_gram155_right_eq box19941_20_gram156_checked box19941_20_gram159_checked

def box19941_20_gram153 : Tree 12 := .split 1 0x74ba 3 11 (-148149189728860) box19941_20_gram154 box19941_20_gram155
theorem box19941_20_gram153_checked : box19941_20_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram153_run box19941_20_gram153_left_eq box19941_20_gram153_right_eq box19941_20_gram154_checked box19941_20_gram155_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
