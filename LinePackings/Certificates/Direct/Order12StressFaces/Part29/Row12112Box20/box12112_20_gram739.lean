module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram738_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_20_gram739_run0 : Option (Grid 12) := box12112_20_gram739_run0Rows.map Grid.ofRows
private theorem box12112_20_gram739_run0_eq : (box12112_20_gram738_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_20_gram739_run0 := by decide +kernel

private theorem box12112_20_gram739_run : box12112_20_gram738_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_20_gram739_run0 :=
  box12112_20_gram739_run0_eq

private def box12112_20_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram739_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram739_left : Option (Grid 12) := box12112_20_gram739_leftRows.map Grid.ofRows
private theorem box12112_20_gram739_left_eq : splitChild? row12112Orientation.signs box12112_20_gram739_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram739_left := by decide +kernel

private def box12112_20_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram739_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram739_right : Option (Grid 12) := box12112_20_gram739_rightRows.map Grid.ofRows
private theorem box12112_20_gram739_right_eq : splitChild? row12112Orientation.signs box12112_20_gram739_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram739_right := by decide +kernel

private theorem box12112_20_gram740_run : box12112_20_gram739_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram739_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram739_left

private def box12112_20_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram739_left 0 0 2 3 (56658175845597) false).map Grid.toRows)
private def box12112_20_gram740_left : Option (Grid 12) := box12112_20_gram740_leftRows.map Grid.ofRows
private theorem box12112_20_gram740_left_eq : splitChild? row12112Orientation.signs box12112_20_gram739_left 0 0 2 3 (56658175845597) false = box12112_20_gram740_left := by decide +kernel

private def box12112_20_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram739_left 0 0 2 3 (56658175845597) true).map Grid.toRows)
private def box12112_20_gram740_right : Option (Grid 12) := box12112_20_gram740_rightRows.map Grid.ofRows
private theorem box12112_20_gram740_right_eq : splitChild? row12112Orientation.signs box12112_20_gram739_left 0 0 2 3 (56658175845597) true = box12112_20_gram740_right := by decide +kernel

private def box12112_20_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram740_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_20_gram741_run0 : Option (Grid 12) := box12112_20_gram741_run0Rows.map Grid.ofRows
private theorem box12112_20_gram741_run0_eq : (box12112_20_gram740_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_20_gram741_run0 := by decide +kernel

private theorem box12112_20_gram741_run : box12112_20_gram740_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_20_gram741_run0 :=
  box12112_20_gram741_run0_eq

private def box12112_20_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram741_run0 0 0 3 6 (41347146304805) false).map Grid.toRows)
private def box12112_20_gram741_left : Option (Grid 12) := box12112_20_gram741_leftRows.map Grid.ofRows
private theorem box12112_20_gram741_left_eq : splitChild? row12112Orientation.signs box12112_20_gram741_run0 0 0 3 6 (41347146304805) false = box12112_20_gram741_left := by decide +kernel

private def box12112_20_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram741_run0 0 0 3 6 (41347146304805) true).map Grid.toRows)
private def box12112_20_gram741_right : Option (Grid 12) := box12112_20_gram741_rightRows.map Grid.ofRows
private theorem box12112_20_gram741_right_eq : splitChild? row12112Orientation.signs box12112_20_gram741_run0 0 0 3 6 (41347146304805) true = box12112_20_gram741_right := by decide +kernel

private def box12112_20_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram741_left.bind (run row12112Orientation.signs 29 0xb1a5b563a1826532b1328132a251b387a8b5b873b863b563b263826381635132b130213053863286b37676835163b06363826082516286326132))).map Grid.toRows)
private def box12112_20_gram742_run0 : Option (Grid 12) := box12112_20_gram742_run0Rows.map Grid.ofRows
private theorem box12112_20_gram742_run0_eq : (box12112_20_gram741_left.bind (run row12112Orientation.signs 29 0xb1a5b563a1826532b1328132a251b387a8b5b873b863b563b263826381635132b130213053863286b37676835163b06363826082516286326132)) = box12112_20_gram742_run0 := by decide +kernel

private theorem box12112_20_gram742_run : box12112_20_gram741_left.bind (run row12112Orientation.signs 29 0xb1a5b563a1826532b1328132a251b387a8b5b873b863b563b263826381635132b130213053863286b37676835163b06363826082516286326132) = box12112_20_gram742_run0 :=
  box12112_20_gram742_run0_eq

def box12112_20_gram742 : Tree 12 := .close 29 0xb1a5b563a1826532b1328132a251b387a8b5b873b863b563b263826381635132b130213053863286b37676835163b06363826082516286326132
private theorem box12112_20_gram742_checked : box12112_20_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram741_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram742_run (by decide +kernel)

private def box12112_20_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram741_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_20_gram743_run0 : Option (Grid 12) := box12112_20_gram743_run0Rows.map Grid.ofRows
private theorem box12112_20_gram743_run0_eq : (box12112_20_gram741_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_20_gram743_run0 := by decide +kernel

private theorem box12112_20_gram743_run : box12112_20_gram741_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_20_gram743_run0 :=
  box12112_20_gram743_run0_eq

def box12112_20_gram743 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_20_gram743_checked : box12112_20_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram741_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram743_run (by decide +kernel)

def box12112_20_gram741 : Tree 12 := .split 3 0x865265322130 3 6 (41347146304805) box12112_20_gram742 box12112_20_gram743
private theorem box12112_20_gram741_checked : box12112_20_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram740_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram741_run box12112_20_gram741_left_eq box12112_20_gram741_right_eq box12112_20_gram742_checked box12112_20_gram743_checked

private theorem box12112_20_gram744_run : box12112_20_gram740_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram740_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram740_right

private def box12112_20_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram740_right 0 0 3 6 (41347146304805) false).map Grid.toRows)
private def box12112_20_gram744_left : Option (Grid 12) := box12112_20_gram744_leftRows.map Grid.ofRows
private theorem box12112_20_gram744_left_eq : splitChild? row12112Orientation.signs box12112_20_gram740_right 0 0 3 6 (41347146304805) false = box12112_20_gram744_left := by decide +kernel

private def box12112_20_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram740_right 0 0 3 6 (41347146304805) true).map Grid.toRows)
private def box12112_20_gram744_right : Option (Grid 12) := box12112_20_gram744_rightRows.map Grid.ofRows
private theorem box12112_20_gram744_right_eq : splitChild? row12112Orientation.signs box12112_20_gram740_right 0 0 3 6 (41347146304805) true = box12112_20_gram744_right := by decide +kernel

private def box12112_20_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram744_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_20_gram745_run0 : Option (Grid 12) := box12112_20_gram745_run0Rows.map Grid.ofRows
private theorem box12112_20_gram745_run0_eq : (box12112_20_gram744_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_20_gram745_run0 := by decide +kernel

private theorem box12112_20_gram745_run : box12112_20_gram744_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_20_gram745_run0 :=
  box12112_20_gram745_run0_eq

private def box12112_20_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram745_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram745_left : Option (Grid 12) := box12112_20_gram745_leftRows.map Grid.ofRows
private theorem box12112_20_gram745_left_eq : splitChild? row12112Orientation.signs box12112_20_gram745_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram745_left := by decide +kernel

private def box12112_20_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram745_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram745_right : Option (Grid 12) := box12112_20_gram745_rightRows.map Grid.ofRows
private theorem box12112_20_gram745_right_eq : splitChild? row12112Orientation.signs box12112_20_gram745_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram745_right := by decide +kernel

private theorem box12112_20_gram746_run : box12112_20_gram745_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram745_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram745_left

private def box12112_20_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram745_left 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram746_left : Option (Grid 12) := box12112_20_gram746_leftRows.map Grid.ofRows
private theorem box12112_20_gram746_left_eq : splitChild? row12112Orientation.signs box12112_20_gram745_left 0 0 2 3 (72784404336270) false = box12112_20_gram746_left := by decide +kernel

private def box12112_20_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram745_left 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram746_right : Option (Grid 12) := box12112_20_gram746_rightRows.map Grid.ofRows
private theorem box12112_20_gram746_right_eq : splitChild? row12112Orientation.signs box12112_20_gram745_left 0 0 2 3 (72784404336270) true = box12112_20_gram746_right := by decide +kernel

private def box12112_20_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram746_left.bind (run row12112Orientation.signs 25 0xb873b372b263b372b263b372b263b37253867283b263b372863272817263865265328132b2635382b1628152613251322130))).map Grid.toRows)
private def box12112_20_gram747_run0 : Option (Grid 12) := box12112_20_gram747_run0Rows.map Grid.ofRows
private theorem box12112_20_gram747_run0_eq : (box12112_20_gram746_left.bind (run row12112Orientation.signs 25 0xb873b372b263b372b263b372b263b37253867283b263b372863272817263865265328132b2635382b1628152613251322130)) = box12112_20_gram747_run0 := by decide +kernel

private theorem box12112_20_gram747_run : box12112_20_gram746_left.bind (run row12112Orientation.signs 25 0xb873b372b263b372b263b372b263b37253867283b263b372863272817263865265328132b2635382b1628152613251322130) = box12112_20_gram747_run0 :=
  box12112_20_gram747_run0_eq

private def box12112_20_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram747_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram747_left : Option (Grid 12) := box12112_20_gram747_leftRows.map Grid.ofRows
private theorem box12112_20_gram747_left_eq : splitChild? row12112Orientation.signs box12112_20_gram747_run0 0 0 3 6 (29467159600769) false = box12112_20_gram747_left := by decide +kernel

private def box12112_20_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram747_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram747_right : Option (Grid 12) := box12112_20_gram747_rightRows.map Grid.ofRows
private theorem box12112_20_gram747_right_eq : splitChild? row12112Orientation.signs box12112_20_gram747_run0 0 0 3 6 (29467159600769) true = box12112_20_gram747_right := by decide +kernel

private def box12112_20_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram747_left.bind (run row12112Orientation.signs 32 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873b863b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b86365326132))).map Grid.toRows)
private def box12112_20_gram748_run0 : Option (Grid 12) := box12112_20_gram748_run0Rows.map Grid.ofRows
private theorem box12112_20_gram748_run0_eq : (box12112_20_gram747_left.bind (run row12112Orientation.signs 32 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873b863b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b86365326132)) = box12112_20_gram748_run0 := by decide +kernel

private def box12112_20_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram748_run0.bind (run row12112Orientation.signs 32 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873))).map Grid.toRows)
private def box12112_20_gram748_run32 : Option (Grid 12) := box12112_20_gram748_run32Rows.map Grid.ofRows
private theorem box12112_20_gram748_run32_eq : (box12112_20_gram748_run0.bind (run row12112Orientation.signs 32 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873)) = box12112_20_gram748_run32 := by decide +kernel

private def box12112_20_gram748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram748_run32.bind (run row12112Orientation.signs 10 0x321021b7b1a551a4a154b563b2637263b3727132))).map Grid.toRows)
private def box12112_20_gram748_run64 : Option (Grid 12) := box12112_20_gram748_run64Rows.map Grid.ofRows
private theorem box12112_20_gram748_run64_eq : (box12112_20_gram748_run32.bind (run row12112Orientation.signs 10 0x321021b7b1a551a4a154b563b2637263b3727132)) = box12112_20_gram748_run64 := by decide +kernel

private theorem box12112_20_gram748_run : box12112_20_gram747_left.bind (run row12112Orientation.signs 74 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873b863b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b86365326132) = box12112_20_gram748_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873b863b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b86365326132 box12112_20_gram748_run0_eq (run_from_eq row12112Orientation.signs 32 10 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873 box12112_20_gram748_run32_eq (box12112_20_gram748_run64_eq))

def box12112_20_gram748 : Tree 12 := .close 74 0x321021b7b1a551a4a154b563b2637263b3727132546151ba54969586a1b5b1a576b3b563b2637263b372a152b13251baa2b8a8b5b1a576b3b563b2637263b372a1526532b132513251baa2b85386a8b576b3b873b863b563b2637263b372a1526532b1325132a2b85386a8b5a26576b3b873b863b563b2637263b3726532538676b3b26372636532b387538676b3b86365326132
private theorem box12112_20_gram748_checked : box12112_20_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram747_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram748_run (by decide +kernel)

private def box12112_20_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram747_right.bind (run row12112Orientation.signs 32 0x51a4a154a1525461a25151baa2b8a8b5a1b5b1a5b873b563b263b372a1526532b1325132a2b85386a8b5a265b873b863b563b26372636532b38753867683b863863265326132))).map Grid.toRows)
private def box12112_20_gram749_run0 : Option (Grid 12) := box12112_20_gram749_run0Rows.map Grid.ofRows
private theorem box12112_20_gram749_run0_eq : (box12112_20_gram747_right.bind (run row12112Orientation.signs 32 0x51a4a154a1525461a25151baa2b8a8b5a1b5b1a5b873b563b263b372a1526532b1325132a2b85386a8b5a265b873b863b563b26372636532b38753867683b863863265326132)) = box12112_20_gram749_run0 := by decide +kernel

private def box12112_20_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram749_run0.bind (run row12112Orientation.signs 3 0x51a4a154a152))).map Grid.toRows)
private def box12112_20_gram749_run32 : Option (Grid 12) := box12112_20_gram749_run32Rows.map Grid.ofRows
private theorem box12112_20_gram749_run32_eq : (box12112_20_gram749_run0.bind (run row12112Orientation.signs 3 0x51a4a154a152)) = box12112_20_gram749_run32 := by decide +kernel

private theorem box12112_20_gram749_run : box12112_20_gram747_right.bind (run row12112Orientation.signs 35 0x51a4a154a1525461a25151baa2b8a8b5a1b5b1a5b873b563b263b372a1526532b1325132a2b85386a8b5a265b873b863b563b26372636532b38753867683b863863265326132) = box12112_20_gram749_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51a4a154a1525461a25151baa2b8a8b5a1b5b1a5b873b563b263b372a1526532b1325132a2b85386a8b5a265b873b863b563b26372636532b38753867683b863863265326132 box12112_20_gram749_run0_eq (box12112_20_gram749_run32_eq)

def box12112_20_gram749 : Tree 12 := .close 35 0x51a4a154a1525461a25151baa2b8a8b5a1b5b1a5b873b563b263b372a1526532b1325132a2b85386a8b5a265b873b863b563b26372636532b38753867683b863863265326132
private theorem box12112_20_gram749_checked : box12112_20_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram749_run (by decide +kernel)

def box12112_20_gram747 : Tree 12 := .split 25 0xb873b372b263b372b263b372b263b37253867283b263b372863272817263865265328132b2635382b1628152613251322130 3 6 (29467159600769) box12112_20_gram748 box12112_20_gram749
private theorem box12112_20_gram747_checked : box12112_20_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram747_run box12112_20_gram747_left_eq box12112_20_gram747_right_eq box12112_20_gram748_checked box12112_20_gram749_checked

private def box12112_20_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram746_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130))).map Grid.toRows)
private def box12112_20_gram750_run0 : Option (Grid 12) := box12112_20_gram750_run0Rows.map Grid.ofRows
private theorem box12112_20_gram750_run0_eq : (box12112_20_gram746_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130)) = box12112_20_gram750_run0 := by decide +kernel

private theorem box12112_20_gram750_run : box12112_20_gram746_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130) = box12112_20_gram750_run0 :=
  box12112_20_gram750_run0_eq

private def box12112_20_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_run0 0 0 3 6 (29467159600769) false).map Grid.toRows)
private def box12112_20_gram750_left : Option (Grid 12) := box12112_20_gram750_leftRows.map Grid.ofRows
private theorem box12112_20_gram750_left_eq : splitChild? row12112Orientation.signs box12112_20_gram750_run0 0 0 3 6 (29467159600769) false = box12112_20_gram750_left := by decide +kernel

private def box12112_20_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_run0 0 0 3 6 (29467159600769) true).map Grid.toRows)
private def box12112_20_gram750_right : Option (Grid 12) := box12112_20_gram750_rightRows.map Grid.ofRows
private theorem box12112_20_gram750_right_eq : splitChild? row12112Orientation.signs box12112_20_gram750_run0 0 0 3 6 (29467159600769) true = box12112_20_gram750_right := by decide +kernel

private theorem box12112_20_gram751_run : box12112_20_gram750_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram750_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram750_left

private def box12112_20_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_left 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram751_left : Option (Grid 12) := box12112_20_gram751_leftRows.map Grid.ofRows
private theorem box12112_20_gram751_left_eq : splitChild? row12112Orientation.signs box12112_20_gram750_left 0 0 2 8 (-104582511931713) false = box12112_20_gram751_left := by decide +kernel

private def box12112_20_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_left 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram751_right : Option (Grid 12) := box12112_20_gram751_rightRows.map Grid.ofRows
private theorem box12112_20_gram751_right_eq : splitChild? row12112Orientation.signs box12112_20_gram750_left 0 0 2 8 (-104582511931713) true = box12112_20_gram751_right := by decide +kernel

private def box12112_20_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram751_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_20_gram752_run0 : Option (Grid 12) := box12112_20_gram752_run0Rows.map Grid.ofRows
private theorem box12112_20_gram752_run0_eq : (box12112_20_gram751_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_20_gram752_run0 := by decide +kernel

private theorem box12112_20_gram752_run : box12112_20_gram751_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_20_gram752_run0 :=
  box12112_20_gram752_run0_eq

private def box12112_20_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram752_run0 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram752_left : Option (Grid 12) := box12112_20_gram752_leftRows.map Grid.ofRows
private theorem box12112_20_gram752_left_eq : splitChild? row12112Orientation.signs box12112_20_gram752_run0 0 0 2 3 (80847518581607) false = box12112_20_gram752_left := by decide +kernel

private def box12112_20_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram752_run0 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram752_right : Option (Grid 12) := box12112_20_gram752_rightRows.map Grid.ofRows
private theorem box12112_20_gram752_right_eq : splitChild? row12112Orientation.signs box12112_20_gram752_run0 0 0 2 3 (80847518581607) true = box12112_20_gram752_right := by decide +kernel

private def box12112_20_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram752_left.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194b563b2635182b37265328132713272839183b2635382936281528132513292712130))).map Grid.toRows)
private def box12112_20_gram753_run0 : Option (Grid 12) := box12112_20_gram753_run0Rows.map Grid.ofRows
private theorem box12112_20_gram753_run0_eq : (box12112_20_gram752_left.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194b563b2635182b37265328132713272839183b2635382936281528132513292712130)) = box12112_20_gram753_run0 := by decide +kernel

private theorem box12112_20_gram753_run : box12112_20_gram752_left.bind (run row12112Orientation.signs 21 0x321021b7b1a5a194b563b2635182b37265328132713272839183b2635382936281528132513292712130) = box12112_20_gram753_run0 :=
  box12112_20_gram753_run0_eq

def box12112_20_gram753 : Tree 12 := .close 21 0x321021b7b1a5a194b563b2635182b37265328132713272839183b2635382936281528132513292712130
private theorem box12112_20_gram753_checked : box12112_20_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram752_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram753_run (by decide +kernel)

private def box12112_20_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram752_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130))).map Grid.toRows)
private def box12112_20_gram754_run0 : Option (Grid 12) := box12112_20_gram754_run0Rows.map Grid.ofRows
private theorem box12112_20_gram754_run0_eq : (box12112_20_gram752_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130)) = box12112_20_gram754_run0 := by decide +kernel

private theorem box12112_20_gram754_run : box12112_20_gram752_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130) = box12112_20_gram754_run0 :=
  box12112_20_gram754_run0_eq

def box12112_20_gram754 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132603292712130
private theorem box12112_20_gram754_checked : box12112_20_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram752_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram754_run (by decide +kernel)

def box12112_20_gram752 : Tree 12 := .split 3 0x728575217283 2 3 (80847518581607) box12112_20_gram753 box12112_20_gram754
private theorem box12112_20_gram752_checked : box12112_20_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram751_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram752_run box12112_20_gram752_left_eq box12112_20_gram752_right_eq box12112_20_gram753_checked box12112_20_gram754_checked

private def box12112_20_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram751_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382))).map Grid.toRows)
private def box12112_20_gram755_run0 : Option (Grid 12) := box12112_20_gram755_run0Rows.map Grid.ofRows
private theorem box12112_20_gram755_run0_eq : (box12112_20_gram751_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382)) = box12112_20_gram755_run0 := by decide +kernel

private theorem box12112_20_gram755_run : box12112_20_gram751_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382) = box12112_20_gram755_run0 :=
  box12112_20_gram755_run0_eq

private def box12112_20_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram755_run0 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram755_left : Option (Grid 12) := box12112_20_gram755_leftRows.map Grid.ofRows
private theorem box12112_20_gram755_left_eq : splitChild? row12112Orientation.signs box12112_20_gram755_run0 0 0 2 3 (80847518581607) false = box12112_20_gram755_left := by decide +kernel

private def box12112_20_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram755_run0 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram755_right : Option (Grid 12) := box12112_20_gram755_rightRows.map Grid.ofRows
private theorem box12112_20_gram755_right_eq : splitChild? row12112Orientation.signs box12112_20_gram755_run0 0 0 2 3 (80847518581607) true = box12112_20_gram755_right := by decide +kernel

private def box12112_20_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram755_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532813271322130))).map Grid.toRows)
private def box12112_20_gram756_run0 : Option (Grid 12) := box12112_20_gram756_run0Rows.map Grid.ofRows
private theorem box12112_20_gram756_run0_eq : (box12112_20_gram755_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532813271322130)) = box12112_20_gram756_run0 := by decide +kernel

private theorem box12112_20_gram756_run : box12112_20_gram755_left.bind (run row12112Orientation.signs 11 0xb1a5a194b56391825182b372b1726532813271322130) = box12112_20_gram756_run0 :=
  box12112_20_gram756_run0_eq

def box12112_20_gram756 : Tree 12 := .close 11 0xb1a5a194b56391825182b372b1726532813271322130
private theorem box12112_20_gram756_checked : box12112_20_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram755_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram756_run (by decide +kernel)

private def box12112_20_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram755_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b56391825182b3726532813292712130))).map Grid.toRows)
private def box12112_20_gram757_run0 : Option (Grid 12) := box12112_20_gram757_run0Rows.map Grid.ofRows
private theorem box12112_20_gram757_run0_eq : (box12112_20_gram755_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b56391825182b3726532813292712130)) = box12112_20_gram757_run0 := by decide +kernel

private theorem box12112_20_gram757_run : box12112_20_gram755_right.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b56391825182b3726532813292712130) = box12112_20_gram757_run0 :=
  box12112_20_gram757_run0_eq

def box12112_20_gram757 : Tree 12 := .close 12 0x21b7b1a5a1947183b56391825182b3726532813292712130
private theorem box12112_20_gram757_checked : box12112_20_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram755_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram757_run (by decide +kernel)

def box12112_20_gram755 : Tree 12 := .split 9 0xb263b372b263b372b2637283728575835382 2 3 (80847518581607) box12112_20_gram756 box12112_20_gram757
private theorem box12112_20_gram755_checked : box12112_20_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram751_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram755_run box12112_20_gram755_left_eq box12112_20_gram755_right_eq box12112_20_gram756_checked box12112_20_gram757_checked

def box12112_20_gram751 : Tree 12 := .split 0 0x0 2 8 (-104582511931713) box12112_20_gram752 box12112_20_gram755
private theorem box12112_20_gram751_checked : box12112_20_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram750_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram751_run box12112_20_gram751_left_eq box12112_20_gram751_right_eq box12112_20_gram752_checked box12112_20_gram755_checked

private theorem box12112_20_gram758_run : box12112_20_gram750_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram750_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram750_right

private def box12112_20_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_right 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram758_left : Option (Grid 12) := box12112_20_gram758_leftRows.map Grid.ofRows
private theorem box12112_20_gram758_left_eq : splitChild? row12112Orientation.signs box12112_20_gram750_right 0 0 2 8 (-104582511931713) false = box12112_20_gram758_left := by decide +kernel

private def box12112_20_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram750_right 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram758_right : Option (Grid 12) := box12112_20_gram758_rightRows.map Grid.ofRows
private theorem box12112_20_gram758_right_eq : splitChild? row12112Orientation.signs box12112_20_gram750_right 0 0 2 8 (-104582511931713) true = box12112_20_gram758_right := by decide +kernel

private def box12112_20_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram758_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_20_gram759_run0 : Option (Grid 12) := box12112_20_gram759_run0Rows.map Grid.ofRows
private theorem box12112_20_gram759_run0_eq : (box12112_20_gram758_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_20_gram759_run0 := by decide +kernel

private theorem box12112_20_gram759_run : box12112_20_gram758_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_20_gram759_run0 :=
  box12112_20_gram759_run0_eq

private def box12112_20_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram759_run0 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram759_left : Option (Grid 12) := box12112_20_gram759_leftRows.map Grid.ofRows
private theorem box12112_20_gram759_left_eq : splitChild? row12112Orientation.signs box12112_20_gram759_run0 0 0 2 3 (80847518581607) false = box12112_20_gram759_left := by decide +kernel

private def box12112_20_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram759_run0 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram759_right : Option (Grid 12) := box12112_20_gram759_rightRows.map Grid.ofRows
private theorem box12112_20_gram759_right_eq : splitChild? row12112Orientation.signs box12112_20_gram759_run0 0 0 2 3 (80847518581607) true = box12112_20_gram759_right := by decide +kernel

private def box12112_20_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132a19472839183b263538293626532813292712130))).map Grid.toRows)
private def box12112_20_gram760_run0 : Option (Grid 12) := box12112_20_gram760_run0Rows.map Grid.ofRows
private theorem box12112_20_gram760_run0_eq : (box12112_20_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132a19472839183b263538293626532813292712130)) = box12112_20_gram760_run0 := by decide +kernel

private theorem box12112_20_gram760_run : box12112_20_gram759_left.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b37271325132a19472839183b263538293626532813292712130) = box12112_20_gram760_run0 :=
  box12112_20_gram760_run0_eq

def box12112_20_gram760 : Tree 12 := .close 17 0x21b7b1a5b563b263b37271325132a19472839183b263538293626532813292712130
private theorem box12112_20_gram760_checked : box12112_20_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram760_run (by decide +kernel)

private def box12112_20_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram759_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130))).map Grid.toRows)
private def box12112_20_gram761_run0 : Option (Grid 12) := box12112_20_gram761_run0Rows.map Grid.ofRows
private theorem box12112_20_gram761_run0_eq : (box12112_20_gram759_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130)) = box12112_20_gram761_run0 := by decide +kernel

private theorem box12112_20_gram761_run : box12112_20_gram759_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130) = box12112_20_gram761_run0 :=
  box12112_20_gram761_run0_eq

def box12112_20_gram761 : Tree 12 := .close 12 0x619464304031432143914210918393628132603292712130
private theorem box12112_20_gram761_checked : box12112_20_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram761_run (by decide +kernel)

def box12112_20_gram759 : Tree 12 := .split 3 0x728575217283 2 3 (80847518581607) box12112_20_gram760 box12112_20_gram761
private theorem box12112_20_gram759_checked : box12112_20_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram758_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram759_run box12112_20_gram759_left_eq box12112_20_gram759_right_eq box12112_20_gram760_checked box12112_20_gram761_checked

private def box12112_20_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram758_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382))).map Grid.toRows)
private def box12112_20_gram762_run0 : Option (Grid 12) := box12112_20_gram762_run0Rows.map Grid.ofRows
private theorem box12112_20_gram762_run0_eq : (box12112_20_gram758_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382)) = box12112_20_gram762_run0 := by decide +kernel

private theorem box12112_20_gram762_run : box12112_20_gram758_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382) = box12112_20_gram762_run0 :=
  box12112_20_gram762_run0_eq

private def box12112_20_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram762_run0 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram762_left : Option (Grid 12) := box12112_20_gram762_leftRows.map Grid.ofRows
private theorem box12112_20_gram762_left_eq : splitChild? row12112Orientation.signs box12112_20_gram762_run0 0 0 2 3 (80847518581607) false = box12112_20_gram762_left := by decide +kernel

private def box12112_20_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram762_run0 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram762_right : Option (Grid 12) := box12112_20_gram762_rightRows.map Grid.ofRows
private theorem box12112_20_gram762_right_eq : splitChild? row12112Orientation.signs box12112_20_gram762_run0 0 0 2 3 (80847518581607) true = box12112_20_gram762_right := by decide +kernel

private def box12112_20_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram762_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130))).map Grid.toRows)
private def box12112_20_gram763_run0 : Option (Grid 12) := box12112_20_gram763_run0Rows.map Grid.ofRows
private theorem box12112_20_gram763_run0_eq : (box12112_20_gram762_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130)) = box12112_20_gram763_run0 := by decide +kernel

private theorem box12112_20_gram763_run : box12112_20_gram762_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130) = box12112_20_gram763_run0 :=
  box12112_20_gram763_run0_eq

def box12112_20_gram763 : Tree 12 := .close 10 0xb1a5a194b5635382918251826532b13281322130
private theorem box12112_20_gram763_checked : box12112_20_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram763_run (by decide +kernel)

private def box12112_20_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram762_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563918251826532813292712130))).map Grid.toRows)
private def box12112_20_gram764_run0 : Option (Grid 12) := box12112_20_gram764_run0Rows.map Grid.ofRows
private theorem box12112_20_gram764_run0_eq : (box12112_20_gram762_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563918251826532813292712130)) = box12112_20_gram764_run0 := by decide +kernel

private theorem box12112_20_gram764_run : box12112_20_gram762_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947183b563918251826532813292712130) = box12112_20_gram764_run0 :=
  box12112_20_gram764_run0_eq

def box12112_20_gram764 : Tree 12 := .close 11 0x21b7b1a5a1947183b563918251826532813292712130
private theorem box12112_20_gram764_checked : box12112_20_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram762_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram764_run (by decide +kernel)

def box12112_20_gram762 : Tree 12 := .split 9 0xb263b372b263b372b2637283728575835382 2 3 (80847518581607) box12112_20_gram763 box12112_20_gram764
private theorem box12112_20_gram762_checked : box12112_20_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram758_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram762_run box12112_20_gram762_left_eq box12112_20_gram762_right_eq box12112_20_gram763_checked box12112_20_gram764_checked

def box12112_20_gram758 : Tree 12 := .split 0 0x0 2 8 (-104582511931713) box12112_20_gram759 box12112_20_gram762
private theorem box12112_20_gram758_checked : box12112_20_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram750_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram758_run box12112_20_gram758_left_eq box12112_20_gram758_right_eq box12112_20_gram759_checked box12112_20_gram762_checked

def box12112_20_gram750 : Tree 12 := .split 7 0x75217283b1626132513272302130 3 6 (29467159600769) box12112_20_gram751 box12112_20_gram758
private theorem box12112_20_gram750_checked : box12112_20_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram750_run box12112_20_gram750_left_eq box12112_20_gram750_right_eq box12112_20_gram751_checked box12112_20_gram758_checked

def box12112_20_gram746 : Tree 12 := .split 0 0x0 2 3 (72784404336270) box12112_20_gram747 box12112_20_gram750
private theorem box12112_20_gram746_checked : box12112_20_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram746_run box12112_20_gram746_left_eq box12112_20_gram746_right_eq box12112_20_gram747_checked box12112_20_gram750_checked

private def box12112_20_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram745_right.bind (run row12112Orientation.signs 3 0x428576838652))).map Grid.toRows)
private def box12112_20_gram765_run0 : Option (Grid 12) := box12112_20_gram765_run0Rows.map Grid.ofRows
private theorem box12112_20_gram765_run0_eq : (box12112_20_gram745_right.bind (run row12112Orientation.signs 3 0x428576838652)) = box12112_20_gram765_run0 := by decide +kernel

private theorem box12112_20_gram765_run : box12112_20_gram745_right.bind (run row12112Orientation.signs 3 0x428576838652) = box12112_20_gram765_run0 :=
  box12112_20_gram765_run0_eq

private def box12112_20_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram765_run0 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram765_left : Option (Grid 12) := box12112_20_gram765_leftRows.map Grid.ofRows
private theorem box12112_20_gram765_left_eq : splitChild? row12112Orientation.signs box12112_20_gram765_run0 0 0 2 3 (72784404336270) false = box12112_20_gram765_left := by decide +kernel

private def box12112_20_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram765_run0 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram765_right : Option (Grid 12) := box12112_20_gram765_rightRows.map Grid.ofRows
private theorem box12112_20_gram765_right_eq : splitChild? row12112Orientation.signs box12112_20_gram765_run0 0 0 2 3 (72784404336270) true = box12112_20_gram765_right := by decide +kernel

private def box12112_20_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram765_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_20_gram766_run0 : Option (Grid 12) := box12112_20_gram766_run0Rows.map Grid.ofRows
private theorem box12112_20_gram766_run0_eq : (box12112_20_gram765_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_20_gram766_run0 := by decide +kernel

private theorem box12112_20_gram766_run : box12112_20_gram765_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_20_gram766_run0 :=
  box12112_20_gram766_run0_eq

def box12112_20_gram766 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_20_gram766_checked : box12112_20_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram765_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram766_run (by decide +kernel)

private def box12112_20_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram765_right.bind (run row12112Orientation.signs 32 0x43626432428184314321431042104081403143b24251b38754969586b873b263b83265325132b3875386b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276768372837263816361828632653281322130))).map Grid.toRows)
private def box12112_20_gram767_run0 : Option (Grid 12) := box12112_20_gram767_run0Rows.map Grid.ofRows
private theorem box12112_20_gram767_run0_eq : (box12112_20_gram765_right.bind (run row12112Orientation.signs 32 0x43626432428184314321431042104081403143b24251b38754969586b873b263b83265325132b3875386b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276768372837263816361828632653281322130)) = box12112_20_gram767_run0 := by decide +kernel

private def box12112_20_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram767_run0.bind (run row12112Orientation.signs 15 0x43626432428184314321431042104081403143b24251b38754969586b873))).map Grid.toRows)
private def box12112_20_gram767_run32 : Option (Grid 12) := box12112_20_gram767_run32Rows.map Grid.ofRows
private theorem box12112_20_gram767_run32_eq : (box12112_20_gram767_run0.bind (run row12112Orientation.signs 15 0x43626432428184314321431042104081403143b24251b38754969586b873)) = box12112_20_gram767_run32 := by decide +kernel

private theorem box12112_20_gram767_run : box12112_20_gram765_right.bind (run row12112Orientation.signs 47 0x43626432428184314321431042104081403143b24251b38754969586b873b263b83265325132b3875386b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276768372837263816361828632653281322130) = box12112_20_gram767_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x43626432428184314321431042104081403143b24251b38754969586b873b263b83265325132b3875386b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276768372837263816361828632653281322130 box12112_20_gram767_run0_eq (box12112_20_gram767_run32_eq)

def box12112_20_gram767 : Tree 12 := .close 47 0x43626432428184314321431042104081403143b24251b38754969586b873b263b83265325132b3875386b873b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276768372837263816361828632653281322130
private theorem box12112_20_gram767_checked : box12112_20_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram765_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram767_run (by decide +kernel)

def box12112_20_gram765 : Tree 12 := .split 3 0x428576838652 2 3 (72784404336270) box12112_20_gram766 box12112_20_gram767
private theorem box12112_20_gram765_checked : box12112_20_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram745_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram765_run box12112_20_gram765_left_eq box12112_20_gram765_right_eq box12112_20_gram766_checked box12112_20_gram767_checked

def box12112_20_gram745 : Tree 12 := .split 4 0x5120506365326032 2 8 (-93128684350647) box12112_20_gram746 box12112_20_gram765
private theorem box12112_20_gram745_checked : box12112_20_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram744_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram745_run box12112_20_gram745_left_eq box12112_20_gram745_right_eq box12112_20_gram746_checked box12112_20_gram765_checked

private def box12112_20_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram744_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032))).map Grid.toRows)
private def box12112_20_gram768_run0 : Option (Grid 12) := box12112_20_gram768_run0Rows.map Grid.ofRows
private theorem box12112_20_gram768_run0_eq : (box12112_20_gram744_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032)) = box12112_20_gram768_run0 := by decide +kernel

private theorem box12112_20_gram768_run : box12112_20_gram744_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032) = box12112_20_gram768_run0 :=
  box12112_20_gram768_run0_eq

private def box12112_20_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram768_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram768_left : Option (Grid 12) := box12112_20_gram768_leftRows.map Grid.ofRows
private theorem box12112_20_gram768_left_eq : splitChild? row12112Orientation.signs box12112_20_gram768_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram768_left := by decide +kernel

private def box12112_20_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram768_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram768_right : Option (Grid 12) := box12112_20_gram768_rightRows.map Grid.ofRows
private theorem box12112_20_gram768_right_eq : splitChild? row12112Orientation.signs box12112_20_gram768_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram768_right := by decide +kernel

private theorem box12112_20_gram769_run : box12112_20_gram768_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram768_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram768_left

private def box12112_20_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram768_left 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram769_left : Option (Grid 12) := box12112_20_gram769_leftRows.map Grid.ofRows
private theorem box12112_20_gram769_left_eq : splitChild? row12112Orientation.signs box12112_20_gram768_left 0 0 2 3 (72784404336270) false = box12112_20_gram769_left := by decide +kernel

private def box12112_20_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram768_left 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram769_right : Option (Grid 12) := box12112_20_gram769_rightRows.map Grid.ofRows
private theorem box12112_20_gram769_right_eq : splitChild? row12112Orientation.signs box12112_20_gram768_left 0 0 2 3 (72784404336270) true = box12112_20_gram769_right := by decide +kernel

private def box12112_20_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram769_left.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372b8326532b263b372b263b3725386a194b263b372916286329271728371839182865265328132927172857563b263726381635382b16281526532613251322130))).map Grid.toRows)
private def box12112_20_gram770_run0 : Option (Grid 12) := box12112_20_gram770_run0Rows.map Grid.ofRows
private theorem box12112_20_gram770_run0_eq : (box12112_20_gram769_left.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372b8326532b263b372b263b3725386a194b263b372916286329271728371839182865265328132927172857563b263726381635382b16281526532613251322130)) = box12112_20_gram770_run0 := by decide +kernel

private def box12112_20_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram770_run0.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372))).map Grid.toRows)
private def box12112_20_gram770_run32 : Option (Grid 12) := box12112_20_gram770_run32Rows.map Grid.ofRows
private theorem box12112_20_gram770_run32_eq : (box12112_20_gram770_run0.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372)) = box12112_20_gram770_run32 := by decide +kernel

private def box12112_20_gram770_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram770_run32.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b832))).map Grid.toRows)
private def box12112_20_gram770_run64 : Option (Grid 12) := box12112_20_gram770_run64Rows.map Grid.ofRows
private theorem box12112_20_gram770_run64_eq : (box12112_20_gram770_run32.bind (run row12112Orientation.signs 32 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b832)) = box12112_20_gram770_run64 := by decide +kernel

private def box12112_20_gram770_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram770_run64.bind (run row12112Orientation.signs 1 0x4296))).map Grid.toRows)
private def box12112_20_gram770_run96 : Option (Grid 12) := box12112_20_gram770_run96Rows.map Grid.ofRows
private theorem box12112_20_gram770_run96_eq : (box12112_20_gram770_run64.bind (run row12112Orientation.signs 1 0x4296)) = box12112_20_gram770_run96 := by decide +kernel

private theorem box12112_20_gram770_run : box12112_20_gram769_left.bind (run row12112Orientation.signs 97 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372b8326532b263b372b263b3725386a194b263b372916286329271728371839182865265328132927172857563b263726381635382b16281526532613251322130) = box12112_20_gram770_run96 :=
  run_from_eq row12112Orientation.signs 32 65 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372b8326532b263b372b263b3725386a194b263b372916286329271728371839182865265328132927172857563b263726381635382b16281526532613251322130 box12112_20_gram770_run0_eq (run_from_eq row12112Orientation.signs 32 33 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372 box12112_20_gram770_run32_eq (run_from_eq row12112Orientation.signs 32 1 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b832 box12112_20_gram770_run64_eq (box12112_20_gram770_run96_eq)))

private def box12112_20_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram770_run96 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram770_left : Option (Grid 12) := box12112_20_gram770_leftRows.map Grid.ofRows
private theorem box12112_20_gram770_left_eq : splitChild? row12112Orientation.signs box12112_20_gram770_run96 0 0 3 6 (53227133008841) false = box12112_20_gram770_left := by decide +kernel

private def box12112_20_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram770_run96 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram770_right : Option (Grid 12) := box12112_20_gram770_rightRows.map Grid.ofRows
private theorem box12112_20_gram770_right_eq : splitChild? row12112Orientation.signs box12112_20_gram770_run96 0 0 3 6 (53227133008841) true = box12112_20_gram770_right := by decide +kernel

private def box12112_20_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram770_left.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310))).map Grid.toRows)
private def box12112_20_gram771_run0 : Option (Grid 12) := box12112_20_gram771_run0Rows.map Grid.ofRows
private theorem box12112_20_gram771_run0_eq : (box12112_20_gram770_left.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310)) = box12112_20_gram771_run0 := by decide +kernel

private theorem box12112_20_gram771_run : box12112_20_gram770_left.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310) = box12112_20_gram771_run0 :=
  box12112_20_gram771_run0_eq

def box12112_20_gram771 : Tree 12 := .close 6 0xb142b4324281843143214310
private theorem box12112_20_gram771_checked : box12112_20_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram770_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram771_run (by decide +kernel)

private def box12112_20_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram770_right.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310))).map Grid.toRows)
private def box12112_20_gram772_run0 : Option (Grid 12) := box12112_20_gram772_run0Rows.map Grid.ofRows
private theorem box12112_20_gram772_run0_eq : (box12112_20_gram770_right.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310)) = box12112_20_gram772_run0 := by decide +kernel

private theorem box12112_20_gram772_run : box12112_20_gram770_right.bind (run row12112Orientation.signs 6 0xb142b4324281843143214310) = box12112_20_gram772_run0 :=
  box12112_20_gram772_run0_eq

def box12112_20_gram772 : Tree 12 := .close 6 0xb142b4324281843143214310
private theorem box12112_20_gram772_checked : box12112_20_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram770_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram772_run (by decide +kernel)

def box12112_20_gram770 : Tree 12 := .split 97 0x4296648164514031431051bab1a5b56343b2a152b13251baa2b8b387a8b5b1a5b873b563b263a152b832b13251baa2b8b3875496a8b58465b873b563b263a152b8326532b13251324251403151baa2b8b387b26343b2a152b8324251a2b8b387549695865386a8b5a265b873b563b263b8326532b1325132b3875386b873b263b372b8326532b263b372b263b3725386a194b263b372916286329271728371839182865265328132927172857563b263726381635382b16281526532613251322130 3 6 (53227133008841) box12112_20_gram771 box12112_20_gram772
private theorem box12112_20_gram770_checked : box12112_20_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram769_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram770_run box12112_20_gram770_left_eq box12112_20_gram770_right_eq box12112_20_gram771_checked box12112_20_gram772_checked

private def box12112_20_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram769_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130))).map Grid.toRows)
private def box12112_20_gram773_run0 : Option (Grid 12) := box12112_20_gram773_run0Rows.map Grid.ofRows
private theorem box12112_20_gram773_run0_eq : (box12112_20_gram769_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130)) = box12112_20_gram773_run0 := by decide +kernel

private theorem box12112_20_gram773_run : box12112_20_gram769_right.bind (run row12112Orientation.signs 9 0x9271728391639362b1626132513292712130) = box12112_20_gram773_run0 :=
  box12112_20_gram773_run0_eq

private def box12112_20_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram773_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram773_left : Option (Grid 12) := box12112_20_gram773_leftRows.map Grid.ofRows
private theorem box12112_20_gram773_left_eq : splitChild? row12112Orientation.signs box12112_20_gram773_run0 0 0 3 6 (53227133008841) false = box12112_20_gram773_left := by decide +kernel

private def box12112_20_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram773_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram773_right : Option (Grid 12) := box12112_20_gram773_rightRows.map Grid.ofRows
private theorem box12112_20_gram773_right_eq : splitChild? row12112Orientation.signs box12112_20_gram773_run0 0 0 3 6 (53227133008841) true = box12112_20_gram773_right := by decide +kernel

private def box12112_20_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram773_left.bind (run row12112Orientation.signs 5 0x72637683b26381636132))).map Grid.toRows)
private def box12112_20_gram774_run0 : Option (Grid 12) := box12112_20_gram774_run0Rows.map Grid.ofRows
private theorem box12112_20_gram774_run0_eq : (box12112_20_gram773_left.bind (run row12112Orientation.signs 5 0x72637683b26381636132)) = box12112_20_gram774_run0 := by decide +kernel

private theorem box12112_20_gram774_run : box12112_20_gram773_left.bind (run row12112Orientation.signs 5 0x72637683b26381636132) = box12112_20_gram774_run0 :=
  box12112_20_gram774_run0_eq

private def box12112_20_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram774_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram774_left : Option (Grid 12) := box12112_20_gram774_leftRows.map Grid.ofRows
private theorem box12112_20_gram774_left_eq : splitChild? row12112Orientation.signs box12112_20_gram774_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram774_left := by decide +kernel

private def box12112_20_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram774_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram774_right : Option (Grid 12) := box12112_20_gram774_rightRows.map Grid.ofRows
private theorem box12112_20_gram774_right_eq : splitChild? row12112Orientation.signs box12112_20_gram774_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram774_right := by decide +kernel

private def box12112_20_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram774_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_20_gram775_run0 : Option (Grid 12) := box12112_20_gram775_run0Rows.map Grid.ofRows
private theorem box12112_20_gram775_run0_eq : (box12112_20_gram774_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_20_gram775_run0 := by decide +kernel

private theorem box12112_20_gram775_run : box12112_20_gram774_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_20_gram775_run0 :=
  box12112_20_gram775_run0_eq

private def box12112_20_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram775_run0 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram775_left : Option (Grid 12) := box12112_20_gram775_leftRows.map Grid.ofRows
private theorem box12112_20_gram775_left_eq : splitChild? row12112Orientation.signs box12112_20_gram775_run0 0 0 2 3 (80847518581607) false = box12112_20_gram775_left := by decide +kernel

private def box12112_20_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram775_run0 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram775_right : Option (Grid 12) := box12112_20_gram775_rightRows.map Grid.ofRows
private theorem box12112_20_gram775_right_eq : splitChild? row12112Orientation.signs box12112_20_gram775_run0 0 0 2 3 (80847518581607) true = box12112_20_gram775_right := by decide +kernel

private def box12112_20_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram775_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a1947283b263538291626132))).map Grid.toRows)
private def box12112_20_gram776_run0 : Option (Grid 12) := box12112_20_gram776_run0Rows.map Grid.ofRows
private theorem box12112_20_gram776_run0_eq : (box12112_20_gram775_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a1947283b263538291626132)) = box12112_20_gram776_run0 := by decide +kernel

private theorem box12112_20_gram776_run : box12112_20_gram775_left.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372653271325132a1947283b263538291626132) = box12112_20_gram776_run0 :=
  box12112_20_gram776_run0_eq

def box12112_20_gram776 : Tree 12 := .close 14 0x21b7b1a5b563b263b372653271325132a1947283b263538291626132
private theorem box12112_20_gram776_checked : box12112_20_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram775_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram776_run (by decide +kernel)

private def box12112_20_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram775_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813260322130))).map Grid.toRows)
private def box12112_20_gram777_run0 : Option (Grid 12) := box12112_20_gram777_run0Rows.map Grid.ofRows
private theorem box12112_20_gram777_run0_eq : (box12112_20_gram775_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813260322130)) = box12112_20_gram777_run0 := by decide +kernel

private theorem box12112_20_gram777_run : box12112_20_gram775_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813260322130) = box12112_20_gram777_run0 :=
  box12112_20_gram777_run0_eq

def box12112_20_gram777 : Tree 12 := .close 12 0x619464304031432143914210918342539362813260322130
private theorem box12112_20_gram777_checked : box12112_20_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram775_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram777_run (by decide +kernel)

def box12112_20_gram775 : Tree 12 := .split 3 0x728575217283 2 3 (80847518581607) box12112_20_gram776 box12112_20_gram777
private theorem box12112_20_gram775_checked : box12112_20_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram774_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram775_run box12112_20_gram775_left_eq box12112_20_gram775_right_eq box12112_20_gram776_checked box12112_20_gram777_checked

private def box12112_20_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram774_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031a2b8a8b5b1a5b873b863b563b26343b2b3724285b263b3725461425154969586a194b26391825182b37286328132713272838652815265325132728575635382))).map Grid.toRows)
private def box12112_20_gram778_run0 : Option (Grid 12) := box12112_20_gram778_run0Rows.map Grid.ofRows
private theorem box12112_20_gram778_run0_eq : (box12112_20_gram774_right.bind (run row12112Orientation.signs 32 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031a2b8a8b5b1a5b873b863b563b26343b2b3724285b263b3725461425154969586a194b26391825182b37286328132713272838652815265325132728575635382)) = box12112_20_gram778_run0 := by decide +kernel

private def box12112_20_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram778_run0.bind (run row12112Orientation.signs 15 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031))).map Grid.toRows)
private def box12112_20_gram778_run32 : Option (Grid 12) := box12112_20_gram778_run32Rows.map Grid.ofRows
private theorem box12112_20_gram778_run32_eq : (box12112_20_gram778_run0.bind (run row12112Orientation.signs 15 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031)) = box12112_20_gram778_run32 := by decide +kernel

private theorem box12112_20_gram778_run : box12112_20_gram774_right.bind (run row12112Orientation.signs 47 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031a2b8a8b5b1a5b873b863b563b26343b2b3724285b263b3725461425154969586a194b26391825182b37286328132713272838652815265325132728575635382) = box12112_20_gram778_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031a2b8a8b5b1a5b873b863b563b26343b2b3724285b263b3725461425154969586a194b26391825182b37286328132713272838652815265325132728575635382 box12112_20_gram778_run0_eq (box12112_20_gram778_run32_eq)

def box12112_20_gram778 : Tree 12 := .close 47 0x21b7b1a4b4535482a152a2b142b143104210b263b372a152b13240814031a2b8a8b5b1a5b873b863b563b26343b2b3724285b263b3725461425154969586a194b26391825182b37286328132713272838652815265325132728575635382
private theorem box12112_20_gram778_checked : box12112_20_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram778_run (by decide +kernel)

def box12112_20_gram774 : Tree 12 := .split 5 0x72637683b26381636132 2 8 (-104582511931713) box12112_20_gram775 box12112_20_gram778
private theorem box12112_20_gram774_checked : box12112_20_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram774_run box12112_20_gram774_left_eq box12112_20_gram774_right_eq box12112_20_gram775_checked box12112_20_gram778_checked

private def box12112_20_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram773_right.bind (run row12112Orientation.signs 9 0x728575637263a1947683b263916265326132))).map Grid.toRows)
private def box12112_20_gram779_run0 : Option (Grid 12) := box12112_20_gram779_run0Rows.map Grid.ofRows
private theorem box12112_20_gram779_run0_eq : (box12112_20_gram773_right.bind (run row12112Orientation.signs 9 0x728575637263a1947683b263916265326132)) = box12112_20_gram779_run0 := by decide +kernel

private theorem box12112_20_gram779_run : box12112_20_gram773_right.bind (run row12112Orientation.signs 9 0x728575637263a1947683b263916265326132) = box12112_20_gram779_run0 :=
  box12112_20_gram779_run0_eq

private def box12112_20_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram779_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram779_left : Option (Grid 12) := box12112_20_gram779_leftRows.map Grid.ofRows
private theorem box12112_20_gram779_left_eq : splitChild? row12112Orientation.signs box12112_20_gram779_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram779_left := by decide +kernel

private def box12112_20_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram779_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram779_right : Option (Grid 12) := box12112_20_gram779_rightRows.map Grid.ofRows
private theorem box12112_20_gram779_right_eq : splitChild? row12112Orientation.signs box12112_20_gram779_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram779_right := by decide +kernel

private theorem box12112_20_gram780_run : box12112_20_gram779_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram779_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram779_left

private def box12112_20_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram779_left 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram780_left : Option (Grid 12) := box12112_20_gram780_leftRows.map Grid.ofRows
private theorem box12112_20_gram780_left_eq : splitChild? row12112Orientation.signs box12112_20_gram779_left 0 0 2 3 (80847518581607) false = box12112_20_gram780_left := by decide +kernel

private def box12112_20_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram779_left 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram780_right : Option (Grid 12) := box12112_20_gram780_rightRows.map Grid.ofRows
private theorem box12112_20_gram780_right_eq : splitChild? row12112Orientation.signs box12112_20_gram779_left 0 0 2 3 (80847518581607) true = box12112_20_gram780_right := by decide +kernel

private def box12112_20_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram780_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a9825182b372b1726532813271329261a251a1947283b263538291628152613251322130))).map Grid.toRows)
private def box12112_20_gram781_run0 : Option (Grid 12) := box12112_20_gram781_run0Rows.map Grid.ofRows
private theorem box12112_20_gram781_run0_eq : (box12112_20_gram780_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a9825182b372b1726532813271329261a251a1947283b263538291628152613251322130)) = box12112_20_gram781_run0 := by decide +kernel

private theorem box12112_20_gram781_run : box12112_20_gram780_left.bind (run row12112Orientation.signs 21 0xb1a5a194b563a9825182b372b1726532813271329261a251a1947283b263538291628152613251322130) = box12112_20_gram781_run0 :=
  box12112_20_gram781_run0_eq

def box12112_20_gram781 : Tree 12 := .close 21 0xb1a5a194b563a9825182b372b1726532813271329261a251a1947283b263538291628152613251322130
private theorem box12112_20_gram781_checked : box12112_20_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram780_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram781_run (by decide +kernel)

private def box12112_20_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram780_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210425393629162613260322130))).map Grid.toRows)
private def box12112_20_gram782_run0 : Option (Grid 12) := box12112_20_gram782_run0Rows.map Grid.ofRows
private theorem box12112_20_gram782_run0_eq : (box12112_20_gram780_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210425393629162613260322130)) = box12112_20_gram782_run0 := by decide +kernel

private theorem box12112_20_gram782_run : box12112_20_gram780_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210425393629162613260322130) = box12112_20_gram782_run0 :=
  box12112_20_gram782_run0_eq

def box12112_20_gram782 : Tree 12 := .close 12 0x619464304031432143914210425393629162613260322130
private theorem box12112_20_gram782_checked : box12112_20_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram780_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram782_run (by decide +kernel)

def box12112_20_gram780 : Tree 12 := .split 0 0x0 2 3 (80847518581607) box12112_20_gram781 box12112_20_gram782
private theorem box12112_20_gram780_checked : box12112_20_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram779_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram780_run box12112_20_gram780_left_eq box12112_20_gram780_right_eq box12112_20_gram781_checked box12112_20_gram782_checked

private def box12112_20_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram779_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b2635182b372b1728132b263b372815265327132513272835382))).map Grid.toRows)
private def box12112_20_gram783_run0 : Option (Grid 12) := box12112_20_gram783_run0Rows.map Grid.ofRows
private theorem box12112_20_gram783_run0_eq : (box12112_20_gram779_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b2635182b372b1728132b263b372815265327132513272835382)) = box12112_20_gram783_run0 := by decide +kernel

private theorem box12112_20_gram783_run : box12112_20_gram779_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b2635182b372b1728132b263b372815265327132513272835382) = box12112_20_gram783_run0 :=
  box12112_20_gram783_run0_eq

def box12112_20_gram783 : Tree 12 := .close 16 0x21b7b1a5b563b2635182b372b1728132b263b372815265327132513272835382
private theorem box12112_20_gram783_checked : box12112_20_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram779_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram783_run (by decide +kernel)

def box12112_20_gram779 : Tree 12 := .split 9 0x728575637263a1947683b263916265326132 2 8 (-104582511931713) box12112_20_gram780 box12112_20_gram783
private theorem box12112_20_gram779_checked : box12112_20_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram779_run box12112_20_gram779_left_eq box12112_20_gram779_right_eq box12112_20_gram780_checked box12112_20_gram783_checked

def box12112_20_gram773 : Tree 12 := .split 9 0x9271728391639362b1626132513292712130 3 6 (53227133008841) box12112_20_gram774 box12112_20_gram779
private theorem box12112_20_gram773_checked : box12112_20_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram769_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram773_run box12112_20_gram773_left_eq box12112_20_gram773_right_eq box12112_20_gram774_checked box12112_20_gram779_checked

def box12112_20_gram769 : Tree 12 := .split 0 0x0 2 3 (72784404336270) box12112_20_gram770 box12112_20_gram773
private theorem box12112_20_gram769_checked : box12112_20_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram768_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram769_run box12112_20_gram769_left_eq box12112_20_gram769_right_eq box12112_20_gram770_checked box12112_20_gram773_checked

private def box12112_20_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram768_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_20_gram784_run0 : Option (Grid 12) := box12112_20_gram784_run0Rows.map Grid.ofRows
private theorem box12112_20_gram784_run0_eq : (box12112_20_gram768_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_20_gram784_run0 := by decide +kernel

private theorem box12112_20_gram784_run : box12112_20_gram768_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_20_gram784_run0 :=
  box12112_20_gram784_run0_eq

private def box12112_20_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram784_run0 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram784_left : Option (Grid 12) := box12112_20_gram784_leftRows.map Grid.ofRows
private theorem box12112_20_gram784_left_eq : splitChild? row12112Orientation.signs box12112_20_gram784_run0 0 0 2 3 (72784404336270) false = box12112_20_gram784_left := by decide +kernel

private def box12112_20_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram784_run0 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram784_right : Option (Grid 12) := box12112_20_gram784_rightRows.map Grid.ofRows
private theorem box12112_20_gram784_right_eq : splitChild? row12112Orientation.signs box12112_20_gram784_run0 0 0 2 3 (72784404336270) true = box12112_20_gram784_right := by decide +kernel

private def box12112_20_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram784_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_20_gram785_run0 : Option (Grid 12) := box12112_20_gram785_run0Rows.map Grid.ofRows
private theorem box12112_20_gram785_run0_eq : (box12112_20_gram784_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_20_gram785_run0 := by decide +kernel

private theorem box12112_20_gram785_run : box12112_20_gram784_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_20_gram785_run0 :=
  box12112_20_gram785_run0_eq

def box12112_20_gram785 : Tree 12 := .close 1 0x8632
private theorem box12112_20_gram785_checked : box12112_20_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram784_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram785_run (by decide +kernel)

private def box12112_20_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram784_right.bind (run row12112Orientation.signs 15 0x814242818461425154969586518684656183816365826182863281322130))).map Grid.toRows)
private def box12112_20_gram786_run0 : Option (Grid 12) := box12112_20_gram786_run0Rows.map Grid.ofRows
private theorem box12112_20_gram786_run0_eq : (box12112_20_gram784_right.bind (run row12112Orientation.signs 15 0x814242818461425154969586518684656183816365826182863281322130)) = box12112_20_gram786_run0 := by decide +kernel

private theorem box12112_20_gram786_run : box12112_20_gram784_right.bind (run row12112Orientation.signs 15 0x814242818461425154969586518684656183816365826182863281322130) = box12112_20_gram786_run0 :=
  box12112_20_gram786_run0_eq

def box12112_20_gram786 : Tree 12 := .close 15 0x814242818461425154969586518684656183816365826182863281322130
private theorem box12112_20_gram786_checked : box12112_20_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram784_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram786_run (by decide +kernel)

def box12112_20_gram784 : Tree 12 := .split 2 0x42858652 2 3 (72784404336270) box12112_20_gram785 box12112_20_gram786
private theorem box12112_20_gram784_checked : box12112_20_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram768_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram784_run box12112_20_gram784_left_eq box12112_20_gram784_right_eq box12112_20_gram785_checked box12112_20_gram786_checked

def box12112_20_gram768 : Tree 12 := .split 6 0x726351207683506365326032 2 8 (-93128684350647) box12112_20_gram769 box12112_20_gram784
private theorem box12112_20_gram768_checked : box12112_20_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram744_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram768_run box12112_20_gram768_left_eq box12112_20_gram768_right_eq box12112_20_gram769_checked box12112_20_gram784_checked

def box12112_20_gram744 : Tree 12 := .split 0 0x0 3 6 (41347146304805) box12112_20_gram745 box12112_20_gram768
private theorem box12112_20_gram744_checked : box12112_20_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram740_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram744_run box12112_20_gram744_left_eq box12112_20_gram744_right_eq box12112_20_gram745_checked box12112_20_gram768_checked

def box12112_20_gram740 : Tree 12 := .split 0 0x0 2 3 (56658175845597) box12112_20_gram741 box12112_20_gram744
private theorem box12112_20_gram740_checked : box12112_20_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram739_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram740_run box12112_20_gram740_left_eq box12112_20_gram740_right_eq box12112_20_gram741_checked box12112_20_gram744_checked

private def box12112_20_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram739_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_20_gram787_run0 : Option (Grid 12) := box12112_20_gram787_run0Rows.map Grid.ofRows
private theorem box12112_20_gram787_run0_eq : (box12112_20_gram739_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_20_gram787_run0 := by decide +kernel

private theorem box12112_20_gram787_run : box12112_20_gram739_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_20_gram787_run0 :=
  box12112_20_gram787_run0_eq

private def box12112_20_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram787_run0 0 0 2 3 (56658175845597) false).map Grid.toRows)
private def box12112_20_gram787_left : Option (Grid 12) := box12112_20_gram787_leftRows.map Grid.ofRows
private theorem box12112_20_gram787_left_eq : splitChild? row12112Orientation.signs box12112_20_gram787_run0 0 0 2 3 (56658175845597) false = box12112_20_gram787_left := by decide +kernel

private def box12112_20_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram787_run0 0 0 2 3 (56658175845597) true).map Grid.toRows)
private def box12112_20_gram787_right : Option (Grid 12) := box12112_20_gram787_rightRows.map Grid.ofRows
private theorem box12112_20_gram787_right_eq : splitChild? row12112Orientation.signs box12112_20_gram787_run0 0 0 2 3 (56658175845597) true = box12112_20_gram787_right := by decide +kernel

private def box12112_20_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram787_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_20_gram788_run0 : Option (Grid 12) := box12112_20_gram788_run0Rows.map Grid.ofRows
private theorem box12112_20_gram788_run0_eq : (box12112_20_gram787_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_20_gram788_run0 := by decide +kernel

private theorem box12112_20_gram788_run : box12112_20_gram787_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_20_gram788_run0 :=
  box12112_20_gram788_run0_eq

def box12112_20_gram788 : Tree 12 := .close 1 0x6532
private theorem box12112_20_gram788_checked : box12112_20_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram787_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram788_run (by decide +kernel)

private def box12112_20_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram787_right.bind (run row12112Orientation.signs 3 0x836286526532))).map Grid.toRows)
private def box12112_20_gram789_run0 : Option (Grid 12) := box12112_20_gram789_run0Rows.map Grid.ofRows
private theorem box12112_20_gram789_run0_eq : (box12112_20_gram787_right.bind (run row12112Orientation.signs 3 0x836286526532)) = box12112_20_gram789_run0 := by decide +kernel

private theorem box12112_20_gram789_run : box12112_20_gram787_right.bind (run row12112Orientation.signs 3 0x836286526532) = box12112_20_gram789_run0 :=
  box12112_20_gram789_run0_eq

def box12112_20_gram789 : Tree 12 := .close 3 0x836286526532
private theorem box12112_20_gram789_checked : box12112_20_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram787_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram789_run (by decide +kernel)

def box12112_20_gram787 : Tree 12 := .split 2 0x65828632 2 3 (56658175845597) box12112_20_gram788 box12112_20_gram789
private theorem box12112_20_gram787_checked : box12112_20_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram739_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram787_run box12112_20_gram787_left_eq box12112_20_gram787_right_eq box12112_20_gram788_checked box12112_20_gram789_checked

def box12112_20_gram739 : Tree 12 := .split 2 0x61306032 2 8 (-70221029188515) box12112_20_gram740 box12112_20_gram787
theorem box12112_20_gram739_checked : box12112_20_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram738_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram739_run box12112_20_gram739_left_eq box12112_20_gram739_right_eq box12112_20_gram740_checked box12112_20_gram787_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
