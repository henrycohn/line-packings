module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram685_left.bind (run row12112Orientation.signs 2 0x32856582))).map Grid.toRows)
private def box12112_21_gram686_run0 : Option (Grid 12) := box12112_21_gram686_run0Rows.map Grid.ofRows
private theorem box12112_21_gram686_run0_eq : (box12112_21_gram685_left.bind (run row12112Orientation.signs 2 0x32856582)) = box12112_21_gram686_run0 := by decide +kernel

private theorem box12112_21_gram686_run : box12112_21_gram685_left.bind (run row12112Orientation.signs 2 0x32856582) = box12112_21_gram686_run0 :=
  box12112_21_gram686_run0_eq

private def box12112_21_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram686_run0 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram686_left : Option (Grid 12) := box12112_21_gram686_leftRows.map Grid.ofRows
private theorem box12112_21_gram686_left_eq : splitChild? row12112Orientation.signs box12112_21_gram686_run0 0 0 3 6 (89197175071735) false = box12112_21_gram686_left := by decide +kernel

private def box12112_21_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram686_run0 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram686_right : Option (Grid 12) := box12112_21_gram686_rightRows.map Grid.ofRows
private theorem box12112_21_gram686_right_eq : splitChild? row12112Orientation.signs box12112_21_gram686_run0 0 0 3 6 (89197175071735) true = box12112_21_gram686_right := by decide +kernel

private theorem box12112_21_gram687_run : box12112_21_gram686_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram686_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram686_left

private def box12112_21_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram686_left 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram687_left : Option (Grid 12) := box12112_21_gram687_leftRows.map Grid.ofRows
private theorem box12112_21_gram687_left_eq : splitChild? row12112Orientation.signs box12112_21_gram686_left 0 0 2 8 (-184989043624473) false = box12112_21_gram687_left := by decide +kernel

private def box12112_21_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram686_left 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram687_right : Option (Grid 12) := box12112_21_gram687_rightRows.map Grid.ofRows
private theorem box12112_21_gram687_right_eq : splitChild? row12112Orientation.signs box12112_21_gram686_left 0 0 2 8 (-184989043624473) true = box12112_21_gram687_right := by decide +kernel

private def box12112_21_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram687_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram688_run0 : Option (Grid 12) := box12112_21_gram688_run0Rows.map Grid.ofRows
private theorem box12112_21_gram688_run0_eq : (box12112_21_gram687_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram688_run0 := by decide +kernel

private theorem box12112_21_gram688_run : box12112_21_gram687_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram688_run0 :=
  box12112_21_gram688_run0_eq

def box12112_21_gram688 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram688_checked : box12112_21_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram687_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram688_run (by decide +kernel)

private theorem box12112_21_gram689_run : box12112_21_gram687_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram687_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram687_right

private def box12112_21_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram687_right 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram689_left : Option (Grid 12) := box12112_21_gram689_leftRows.map Grid.ofRows
private theorem box12112_21_gram689_left_eq : splitChild? row12112Orientation.signs box12112_21_gram687_right 0 0 2 3 (47548255356798) false = box12112_21_gram689_left := by decide +kernel

private def box12112_21_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram687_right 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram689_right : Option (Grid 12) := box12112_21_gram689_rightRows.map Grid.ofRows
private theorem box12112_21_gram689_right_eq : splitChild? row12112Orientation.signs box12112_21_gram687_right 0 0 2 3 (47548255356798) true = box12112_21_gram689_right := by decide +kernel

private def box12112_21_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram689_left.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b263b37272857563b26376b2b3627285756376b272857563b263b387b873b173b3627632b3877283b263b8326532))).map Grid.toRows)
private def box12112_21_gram690_run0 : Option (Grid 12) := box12112_21_gram690_run0Rows.map Grid.ofRows
private theorem box12112_21_gram690_run0_eq : (box12112_21_gram689_left.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b263b37272857563b26376b2b3627285756376b272857563b263b387b873b173b3627632b3877283b263b8326532)) = box12112_21_gram690_run0 := by decide +kernel

private def box12112_21_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram690_run0.bind (run row12112Orientation.signs 2 0x72857563))).map Grid.toRows)
private def box12112_21_gram690_run32 : Option (Grid 12) := box12112_21_gram690_run32Rows.map Grid.ofRows
private theorem box12112_21_gram690_run32_eq : (box12112_21_gram690_run0.bind (run row12112Orientation.signs 2 0x72857563)) = box12112_21_gram690_run32 := by decide +kernel

private theorem box12112_21_gram690_run : box12112_21_gram689_left.bind (run row12112Orientation.signs 34 0x72857563b26376b2b372b36272857563b26376b2b372b263b37272857563b26376b2b3627285756376b272857563b263b387b873b173b3627632b3877283b263b8326532) = box12112_21_gram690_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x72857563b26376b2b372b36272857563b26376b2b372b263b37272857563b26376b2b3627285756376b272857563b263b387b873b173b3627632b3877283b263b8326532 box12112_21_gram690_run0_eq (box12112_21_gram690_run32_eq)

private def box12112_21_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram690_run32 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram690_left : Option (Grid 12) := box12112_21_gram690_leftRows.map Grid.ofRows
private theorem box12112_21_gram690_left_eq : splitChild? row12112Orientation.signs box12112_21_gram690_run32 0 0 3 6 (77331724767431) false = box12112_21_gram690_left := by decide +kernel

private def box12112_21_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram690_run32 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram690_right : Option (Grid 12) := box12112_21_gram690_rightRows.map Grid.ofRows
private theorem box12112_21_gram690_right_eq : splitChild? row12112Orientation.signs box12112_21_gram690_run32 0 0 3 6 (77331724767431) true = box12112_21_gram690_right := by decide +kernel

private theorem box12112_21_gram691_run : box12112_21_gram690_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram690_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram690_left

private def box12112_21_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram690_left 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram691_left : Option (Grid 12) := box12112_21_gram691_leftRows.map Grid.ofRows
private theorem box12112_21_gram691_left_eq : splitChild? row12112Orientation.signs box12112_21_gram690_left 0 0 2 8 (-173557726379322) false = box12112_21_gram691_left := by decide +kernel

private def box12112_21_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram690_left 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram691_right : Option (Grid 12) := box12112_21_gram691_rightRows.map Grid.ofRows
private theorem box12112_21_gram691_right_eq : splitChild? row12112Orientation.signs box12112_21_gram690_left 0 0 2 8 (-173557726379322) true = box12112_21_gram691_right := by decide +kernel

private def box12112_21_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram691_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram692_run0 : Option (Grid 12) := box12112_21_gram692_run0Rows.map Grid.ofRows
private theorem box12112_21_gram692_run0_eq : (box12112_21_gram691_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram692_run0 := by decide +kernel

private theorem box12112_21_gram692_run : box12112_21_gram691_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram692_run0 :=
  box12112_21_gram692_run0_eq

def box12112_21_gram692 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram692_checked : box12112_21_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram691_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram692_run (by decide +kernel)

private def box12112_21_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram691_right.bind (run row12112Orientation.signs 19 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263))).map Grid.toRows)
private def box12112_21_gram693_run0 : Option (Grid 12) := box12112_21_gram693_run0Rows.map Grid.ofRows
private theorem box12112_21_gram693_run0_eq : (box12112_21_gram691_right.bind (run row12112Orientation.signs 19 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263)) = box12112_21_gram693_run0 := by decide +kernel

private theorem box12112_21_gram693_run : box12112_21_gram691_right.bind (run row12112Orientation.signs 19 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263) = box12112_21_gram693_run0 :=
  box12112_21_gram693_run0_eq

private def box12112_21_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram693_run0 0 0 2 3 (36249428774579) false).map Grid.toRows)
private def box12112_21_gram693_left : Option (Grid 12) := box12112_21_gram693_leftRows.map Grid.ofRows
private theorem box12112_21_gram693_left_eq : splitChild? row12112Orientation.signs box12112_21_gram693_run0 0 0 2 3 (36249428774579) false = box12112_21_gram693_left := by decide +kernel

private def box12112_21_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram693_run0 0 0 2 3 (36249428774579) true).map Grid.toRows)
private def box12112_21_gram693_right : Option (Grid 12) := box12112_21_gram693_rightRows.map Grid.ofRows
private theorem box12112_21_gram693_right_eq : splitChild? row12112Orientation.signs box12112_21_gram693_run0 0 0 2 3 (36249428774579) true = box12112_21_gram693_right := by decide +kernel

private def box12112_21_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram693_left.bind (run row12112Orientation.signs 27 0x51bab583b8735163b372b362b5326532b132a1325132a3b853b8a2b8a8b5728575b3b583b873b563b2635382b372b362653261322130))).map Grid.toRows)
private def box12112_21_gram694_run0 : Option (Grid 12) := box12112_21_gram694_run0Rows.map Grid.ofRows
private theorem box12112_21_gram694_run0_eq : (box12112_21_gram693_left.bind (run row12112Orientation.signs 27 0x51bab583b8735163b372b362b5326532b132a1325132a3b853b8a2b8a8b5728575b3b583b873b563b2635382b372b362653261322130)) = box12112_21_gram694_run0 := by decide +kernel

private theorem box12112_21_gram694_run : box12112_21_gram693_left.bind (run row12112Orientation.signs 27 0x51bab583b8735163b372b362b5326532b132a1325132a3b853b8a2b8a8b5728575b3b583b873b563b2635382b372b362653261322130) = box12112_21_gram694_run0 :=
  box12112_21_gram694_run0_eq

def box12112_21_gram694 : Tree 12 := .close 27 0x51bab583b8735163b372b362b5326532b132a1325132a3b853b8a2b8a8b5728575b3b583b873b563b2635382b372b362653261322130
private theorem box12112_21_gram694_checked : box12112_21_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram693_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram694_run (by decide +kernel)

private def box12112_21_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram693_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram695_run0 : Option (Grid 12) := box12112_21_gram695_run0Rows.map Grid.ofRows
private theorem box12112_21_gram695_run0_eq : (box12112_21_gram693_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram695_run0 := by decide +kernel

private theorem box12112_21_gram695_run : box12112_21_gram693_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram695_run0 :=
  box12112_21_gram695_run0_eq

def box12112_21_gram695 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram695_checked : box12112_21_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram693_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram695_run (by decide +kernel)

def box12112_21_gram693 : Tree 12 := .split 19 0xa3b6a28572857563b26376b2b372b362a8b57285b873b5637563b26376b2b372b3627285b263 2 3 (36249428774579) box12112_21_gram694 box12112_21_gram695
private theorem box12112_21_gram693_checked : box12112_21_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram691_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram693_run box12112_21_gram693_left_eq box12112_21_gram693_right_eq box12112_21_gram694_checked box12112_21_gram695_checked

def box12112_21_gram691 : Tree 12 := .split 0 0x0 2 8 (-173557726379322) box12112_21_gram692 box12112_21_gram693
private theorem box12112_21_gram691_checked : box12112_21_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram690_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram691_run box12112_21_gram691_left_eq box12112_21_gram691_right_eq box12112_21_gram692_checked box12112_21_gram693_checked

private def box12112_21_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram690_right.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b776b3b873b563b263b372b362a7b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_21_gram696_run0 : Option (Grid 12) := box12112_21_gram696_run0Rows.map Grid.ofRows
private theorem box12112_21_gram696_run0_eq : (box12112_21_gram690_right.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b776b3b873b563b263b372b362a7b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b3626532)) = box12112_21_gram696_run0 := by decide +kernel

private def box12112_21_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram696_run0.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3))).map Grid.toRows)
private def box12112_21_gram696_run32 : Option (Grid 12) := box12112_21_gram696_run32Rows.map Grid.ofRows
private theorem box12112_21_gram696_run32_eq : (box12112_21_gram696_run0.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3)) = box12112_21_gram696_run32 := by decide +kernel

private def box12112_21_gram696_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram696_run32.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8))).map Grid.toRows)
private def box12112_21_gram696_run64 : Option (Grid 12) := box12112_21_gram696_run64Rows.map Grid.ofRows
private theorem box12112_21_gram696_run64_eq : (box12112_21_gram696_run32.bind (run row12112Orientation.signs 32 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8)) = box12112_21_gram696_run64 := by decide +kernel

private def box12112_21_gram696_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram696_run64.bind (run row12112Orientation.signs 22 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263))).map Grid.toRows)
private def box12112_21_gram696_run96 : Option (Grid 12) := box12112_21_gram696_run96Rows.map Grid.ofRows
private theorem box12112_21_gram696_run96_eq : (box12112_21_gram696_run64.bind (run row12112Orientation.signs 22 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263)) = box12112_21_gram696_run96 := by decide +kernel

private theorem box12112_21_gram696_run : box12112_21_gram690_right.bind (run row12112Orientation.signs 118 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b776b3b873b563b263b372b362a7b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b3626532) = box12112_21_gram696_run96 :=
  run_from_eq row12112Orientation.signs 32 86 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b776b3b873b563b263b372b362a7b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b3626532 box12112_21_gram696_run0_eq (run_from_eq row12112Orientation.signs 32 54 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3 box12112_21_gram696_run32_eq (run_from_eq row12112Orientation.signs 32 22 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8 box12112_21_gram696_run64_eq (box12112_21_gram696_run96_eq)))

private def box12112_21_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram696_run96 0 0 2 8 (-173557726379322) false).map Grid.toRows)
private def box12112_21_gram696_left : Option (Grid 12) := box12112_21_gram696_leftRows.map Grid.ofRows
private theorem box12112_21_gram696_left_eq : splitChild? row12112Orientation.signs box12112_21_gram696_run96 0 0 2 8 (-173557726379322) false = box12112_21_gram696_left := by decide +kernel

private def box12112_21_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram696_run96 0 0 2 8 (-173557726379322) true).map Grid.toRows)
private def box12112_21_gram696_right : Option (Grid 12) := box12112_21_gram696_rightRows.map Grid.ofRows
private theorem box12112_21_gram696_right_eq : splitChild? row12112Orientation.signs box12112_21_gram696_run96 0 0 2 8 (-173557726379322) true = box12112_21_gram696_right := by decide +kernel

private def box12112_21_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram696_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram697_run0 : Option (Grid 12) := box12112_21_gram697_run0Rows.map Grid.ofRows
private theorem box12112_21_gram697_run0_eq : (box12112_21_gram696_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram697_run0 := by decide +kernel

private theorem box12112_21_gram697_run : box12112_21_gram696_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram697_run0 :=
  box12112_21_gram697_run0_eq

def box12112_21_gram697 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram697_checked : box12112_21_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram696_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram697_run (by decide +kernel)

private def box12112_21_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram696_right.bind (run row12112Orientation.signs 16 0x42b342a3b43243212130a3b8a2b832b642a5b873b372a2b8429792867285a865))).map Grid.toRows)
private def box12112_21_gram698_run0 : Option (Grid 12) := box12112_21_gram698_run0Rows.map Grid.ofRows
private theorem box12112_21_gram698_run0_eq : (box12112_21_gram696_right.bind (run row12112Orientation.signs 16 0x42b342a3b43243212130a3b8a2b832b642a5b873b372a2b8429792867285a865)) = box12112_21_gram698_run0 := by decide +kernel

private theorem box12112_21_gram698_run : box12112_21_gram696_right.bind (run row12112Orientation.signs 16 0x42b342a3b43243212130a3b8a2b832b642a5b873b372a2b8429792867285a865) = box12112_21_gram698_run0 :=
  box12112_21_gram698_run0_eq

def box12112_21_gram698 : Tree 12 := .close 16 0x42b342a3b43243212130a3b8a2b832b642a5b873b372a2b8429792867285a865
private theorem box12112_21_gram698_checked : box12112_21_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram696_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram698_run (by decide +kernel)

def box12112_21_gram696 : Tree 12 := .split 118 0xa6b8b8738673b372b3627632728576b372b37563b263b372b36253b8a8b5728576b3b583b873b5637563b263b372b362a632653253b8a2b8a8b5a3b5a285728576b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b776b3b873b563b263b372b362a7b8a8b57285b873b5637563b26376b2b372b36272857563b26376b2b372b3626532 2 8 (-173557726379322) box12112_21_gram697 box12112_21_gram698
private theorem box12112_21_gram696_checked : box12112_21_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram690_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram696_run box12112_21_gram696_left_eq box12112_21_gram696_right_eq box12112_21_gram697_checked box12112_21_gram698_checked

def box12112_21_gram690 : Tree 12 := .split 34 0x72857563b26376b2b372b36272857563b26376b2b372b263b37272857563b26376b2b3627285756376b272857563b263b387b873b173b3627632b3877283b263b8326532 3 6 (77331724767431) box12112_21_gram691 box12112_21_gram696
private theorem box12112_21_gram690_checked : box12112_21_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram689_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram690_run box12112_21_gram690_left_eq box12112_21_gram690_right_eq box12112_21_gram691_checked box12112_21_gram696_checked

private def box12112_21_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram689_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram699_run0 : Option (Grid 12) := box12112_21_gram699_run0Rows.map Grid.ofRows
private theorem box12112_21_gram699_run0_eq : (box12112_21_gram689_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram699_run0 := by decide +kernel

private theorem box12112_21_gram699_run : box12112_21_gram689_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram699_run0 :=
  box12112_21_gram699_run0_eq

def box12112_21_gram699 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram699_checked : box12112_21_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram689_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram699_run (by decide +kernel)

def box12112_21_gram689 : Tree 12 := .split 0 0x0 2 3 (47548255356798) box12112_21_gram690 box12112_21_gram699
private theorem box12112_21_gram689_checked : box12112_21_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram687_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram689_run box12112_21_gram689_left_eq box12112_21_gram689_right_eq box12112_21_gram690_checked box12112_21_gram699_checked

def box12112_21_gram687 : Tree 12 := .split 0 0x0 2 8 (-184989043624473) box12112_21_gram688 box12112_21_gram689
private theorem box12112_21_gram687_checked : box12112_21_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram686_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram687_run box12112_21_gram687_left_eq box12112_21_gram687_right_eq box12112_21_gram688_checked box12112_21_gram689_checked

private def box12112_21_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram686_right.bind (run row12112Orientation.signs 3 0xb173b2637683))).map Grid.toRows)
private def box12112_21_gram700_run0 : Option (Grid 12) := box12112_21_gram700_run0Rows.map Grid.ofRows
private theorem box12112_21_gram700_run0_eq : (box12112_21_gram686_right.bind (run row12112Orientation.signs 3 0xb173b2637683)) = box12112_21_gram700_run0 := by decide +kernel

private theorem box12112_21_gram700_run : box12112_21_gram686_right.bind (run row12112Orientation.signs 3 0xb173b2637683) = box12112_21_gram700_run0 :=
  box12112_21_gram700_run0_eq

private def box12112_21_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram700_run0 0 0 2 8 (-184989043624473) false).map Grid.toRows)
private def box12112_21_gram700_left : Option (Grid 12) := box12112_21_gram700_leftRows.map Grid.ofRows
private theorem box12112_21_gram700_left_eq : splitChild? row12112Orientation.signs box12112_21_gram700_run0 0 0 2 8 (-184989043624473) false = box12112_21_gram700_left := by decide +kernel

private def box12112_21_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram700_run0 0 0 2 8 (-184989043624473) true).map Grid.toRows)
private def box12112_21_gram700_right : Option (Grid 12) := box12112_21_gram700_rightRows.map Grid.ofRows
private theorem box12112_21_gram700_right_eq : splitChild? row12112Orientation.signs box12112_21_gram700_run0 0 0 2 8 (-184989043624473) true = box12112_21_gram700_right := by decide +kernel

private def box12112_21_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram700_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_21_gram701_run0 : Option (Grid 12) := box12112_21_gram701_run0Rows.map Grid.ofRows
private theorem box12112_21_gram701_run0_eq : (box12112_21_gram700_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_21_gram701_run0 := by decide +kernel

private theorem box12112_21_gram701_run : box12112_21_gram700_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_21_gram701_run0 :=
  box12112_21_gram701_run0_eq

def box12112_21_gram701 : Tree 12 := .close 1 0x8120
private theorem box12112_21_gram701_checked : box12112_21_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram700_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram701_run (by decide +kernel)

private def box12112_21_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram700_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362))).map Grid.toRows)
private def box12112_21_gram702_run0 : Option (Grid 12) := box12112_21_gram702_run0Rows.map Grid.ofRows
private theorem box12112_21_gram702_run0_eq : (box12112_21_gram700_right.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362)) = box12112_21_gram702_run0 := by decide +kernel

private def box12112_21_gram702_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram702_run0.bind (run row12112Orientation.signs 14 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873))).map Grid.toRows)
private def box12112_21_gram702_run32 : Option (Grid 12) := box12112_21_gram702_run32Rows.map Grid.ofRows
private theorem box12112_21_gram702_run32_eq : (box12112_21_gram702_run0.bind (run row12112Orientation.signs 14 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873)) = box12112_21_gram702_run32 := by decide +kernel

private theorem box12112_21_gram702_run : box12112_21_gram700_right.bind (run row12112Orientation.signs 46 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362) = box12112_21_gram702_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362 box12112_21_gram702_run0_eq (box12112_21_gram702_run32_eq)

private def box12112_21_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram702_run32 0 0 2 3 (47548255356798) false).map Grid.toRows)
private def box12112_21_gram702_left : Option (Grid 12) := box12112_21_gram702_leftRows.map Grid.ofRows
private theorem box12112_21_gram702_left_eq : splitChild? row12112Orientation.signs box12112_21_gram702_run32 0 0 2 3 (47548255356798) false = box12112_21_gram702_left := by decide +kernel

private def box12112_21_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram702_run32 0 0 2 3 (47548255356798) true).map Grid.toRows)
private def box12112_21_gram702_right : Option (Grid 12) := box12112_21_gram702_rightRows.map Grid.ofRows
private theorem box12112_21_gram702_right_eq : splitChild? row12112Orientation.signs box12112_21_gram702_run32 0 0 2 3 (47548255356798) true = box12112_21_gram702_right := by decide +kernel

private def box12112_21_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram702_left.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563b2635063b372b362653253b8a285728576b3b873b5637563b26376b2b372b36272857563b26376b2b362b38772857283b8737563b263b3626532613260322130))).map Grid.toRows)
private def box12112_21_gram703_run0 : Option (Grid 12) := box12112_21_gram703_run0Rows.map Grid.ofRows
private theorem box12112_21_gram703_run0_eq : (box12112_21_gram702_left.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563b2635063b372b362653253b8a285728576b3b873b5637563b26376b2b372b36272857563b26376b2b362b38772857283b8737563b263b3626532613260322130)) = box12112_21_gram703_run0 := by decide +kernel

private def box12112_21_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563))).map Grid.toRows)
private def box12112_21_gram703_run32 : Option (Grid 12) := box12112_21_gram703_run32Rows.map Grid.ofRows
private theorem box12112_21_gram703_run32_eq : (box12112_21_gram703_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563)) = box12112_21_gram703_run32 := by decide +kernel

private def box12112_21_gram703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b8))).map Grid.toRows)
private def box12112_21_gram703_run64 : Option (Grid 12) := box12112_21_gram703_run64Rows.map Grid.ofRows
private theorem box12112_21_gram703_run64_eq : (box12112_21_gram703_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b8)) = box12112_21_gram703_run64 := by decide +kernel

private def box12112_21_gram703_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run64.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3))).map Grid.toRows)
private def box12112_21_gram703_run96 : Option (Grid 12) := box12112_21_gram703_run96Rows.map Grid.ofRows
private theorem box12112_21_gram703_run96_eq : (box12112_21_gram703_run64.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3)) = box12112_21_gram703_run96 := by decide +kernel

private def box12112_21_gram703_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run96.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051ba))).map Grid.toRows)
private def box12112_21_gram703_run128 : Option (Grid 12) := box12112_21_gram703_run128Rows.map Grid.ofRows
private theorem box12112_21_gram703_run128_eq : (box12112_21_gram703_run96.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051ba)) = box12112_21_gram703_run128 := by decide +kernel

private def box12112_21_gram703_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run128.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba))).map Grid.toRows)
private def box12112_21_gram703_run160 : Option (Grid 12) := box12112_21_gram703_run160Rows.map Grid.ofRows
private theorem box12112_21_gram703_run160_eq : (box12112_21_gram703_run128.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba)) = box12112_21_gram703_run160 := by decide +kernel

private def box12112_21_gram703_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram703_run160.bind (run row12112Orientation.signs 9 0xa4b3b4a3a3b243b2b372b362b43242b14351))).map Grid.toRows)
private def box12112_21_gram703_run192 : Option (Grid 12) := box12112_21_gram703_run192Rows.map Grid.ofRows
private theorem box12112_21_gram703_run192_eq : (box12112_21_gram703_run160.bind (run row12112Orientation.signs 9 0xa4b3b4a3a3b243b2b372b362b43242b14351)) = box12112_21_gram703_run192 := by decide +kernel

private theorem box12112_21_gram703_run : box12112_21_gram702_left.bind (run row12112Orientation.signs 201 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563b2635063b372b362653253b8a285728576b3b873b5637563b26376b2b372b36272857563b26376b2b362b38772857283b8737563b263b3626532613260322130) = box12112_21_gram703_run192 :=
  run_from_eq row12112Orientation.signs 32 169 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563b2635063b372b362653253b8a285728576b3b873b5637563b26376b2b372b36272857563b26376b2b362b38772857283b8737563b263b3626532613260322130 box12112_21_gram703_run0_eq (run_from_eq row12112Orientation.signs 32 137 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563 box12112_21_gram703_run32_eq (run_from_eq row12112Orientation.signs 32 105 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b8 box12112_21_gram703_run64_eq (run_from_eq row12112Orientation.signs 32 73 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3 box12112_21_gram703_run96_eq (run_from_eq row12112Orientation.signs 32 41 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051ba box12112_21_gram703_run128_eq (run_from_eq row12112Orientation.signs 32 9 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba box12112_21_gram703_run160_eq (box12112_21_gram703_run192_eq))))))

def box12112_21_gram703 : Tree 12 := .close 201 0xa4b3b4a3a3b243b2b372b362b43242b143514251a3214321213054ba51baa2b832b642a57285a865a1657583b183b873b2638653a253b372b3628152b5326532b432b1326132513243914251a321213054ba51baa6b853b8a2b893b632b642a57285a865a16591a4b8737563b2638653a25376b2b982b37293729172b362b5326532b132a132713261325132a321213051baa6b853b8a2b832b6a98692867285a865a365a16572b3b8737563b2638653a25376b2b372b362b5326532b13261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8a8b5728572b3b583b8737563b263b372b362b532653253b8a3b7728576b3b873b5637563b2635163b372b36265325120a7b853b8728576b3b873b5637563b2635063b372b362653253b8a285728576b3b873b5637563b26376b2b372b36272857563b26376b2b362b38772857283b8737563b263b3626532613260322130
private theorem box12112_21_gram703_checked : box12112_21_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram702_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram703_run (by decide +kernel)

private def box12112_21_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram702_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram704_run0 : Option (Grid 12) := box12112_21_gram704_run0Rows.map Grid.ofRows
private theorem box12112_21_gram704_run0_eq : (box12112_21_gram702_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram704_run0 := by decide +kernel

private theorem box12112_21_gram704_run : box12112_21_gram702_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram704_run0 :=
  box12112_21_gram704_run0_eq

def box12112_21_gram704 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram704_checked : box12112_21_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram702_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram704_run (by decide +kernel)

def box12112_21_gram702 : Tree 12 := .split 46 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362 2 3 (47548255356798) box12112_21_gram703 box12112_21_gram704
private theorem box12112_21_gram702_checked : box12112_21_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram700_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram702_run box12112_21_gram702_left_eq box12112_21_gram702_right_eq box12112_21_gram703_checked box12112_21_gram704_checked

def box12112_21_gram700 : Tree 12 := .split 3 0xb173b2637683 2 8 (-184989043624473) box12112_21_gram701 box12112_21_gram702
private theorem box12112_21_gram700_checked : box12112_21_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram686_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram700_run box12112_21_gram700_left_eq box12112_21_gram700_right_eq box12112_21_gram701_checked box12112_21_gram702_checked

def box12112_21_gram686 : Tree 12 := .split 2 0x32856582 3 6 (89197175071735) box12112_21_gram687 box12112_21_gram700
theorem box12112_21_gram686_checked : box12112_21_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram685_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram686_run box12112_21_gram686_left_eq box12112_21_gram686_right_eq box12112_21_gram687_checked box12112_21_gram700_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
