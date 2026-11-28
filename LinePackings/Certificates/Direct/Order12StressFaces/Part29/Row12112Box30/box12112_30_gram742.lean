module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram741_left.bind (run row12112Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12112_30_gram742_run0 : Option (Grid 12) := box12112_30_gram742_run0Rows.map Grid.ofRows
private theorem box12112_30_gram742_run0_eq : (box12112_30_gram741_left.bind (run row12112Orientation.signs 1 0xa285)) = box12112_30_gram742_run0 := by decide +kernel

private theorem box12112_30_gram742_run : box12112_30_gram741_left.bind (run row12112Orientation.signs 1 0xa285) = box12112_30_gram742_run0 :=
  box12112_30_gram742_run0_eq

private def box12112_30_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram742_run0 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram742_left : Option (Grid 12) := box12112_30_gram742_leftRows.map Grid.ofRows
private theorem box12112_30_gram742_left_eq : splitChild? row12112Orientation.signs box12112_30_gram742_run0 0 0 2 3 (41831480650853) false = box12112_30_gram742_left := by decide +kernel

private def box12112_30_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram742_run0 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram742_right : Option (Grid 12) := box12112_30_gram742_rightRows.map Grid.ofRows
private theorem box12112_30_gram742_right_eq : splitChild? row12112Orientation.signs box12112_30_gram742_run0 0 0 2 3 (41831480650853) true = box12112_30_gram742_right := by decide +kernel

private def box12112_30_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130))).map Grid.toRows)
private def box12112_30_gram743_run0 : Option (Grid 12) := box12112_30_gram743_run0Rows.map Grid.ofRows
private theorem box12112_30_gram743_run0_eq : (box12112_30_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130)) = box12112_30_gram743_run0 := by decide +kernel

private theorem box12112_30_gram743_run : box12112_30_gram742_left.bind (run row12112Orientation.signs 3 0xb17351322130) = box12112_30_gram743_run0 :=
  box12112_30_gram743_run0_eq

private def box12112_30_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram743_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram743_left : Option (Grid 12) := box12112_30_gram743_leftRows.map Grid.ofRows
private theorem box12112_30_gram743_left_eq : splitChild? row12112Orientation.signs box12112_30_gram743_run0 0 0 3 6 (57003352704467) false = box12112_30_gram743_left := by decide +kernel

private def box12112_30_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram743_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram743_right : Option (Grid 12) := box12112_30_gram743_rightRows.map Grid.ofRows
private theorem box12112_30_gram743_right_eq : splitChild? row12112Orientation.signs box12112_30_gram743_run0 0 0 3 6 (57003352704467) true = box12112_30_gram743_right := by decide +kernel

private def box12112_30_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram743_left.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_30_gram744_run0 : Option (Grid 12) := box12112_30_gram744_run0Rows.map Grid.ofRows
private theorem box12112_30_gram744_run0_eq : (box12112_30_gram743_left.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_30_gram744_run0 := by decide +kernel

private theorem box12112_30_gram744_run : box12112_30_gram743_left.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_30_gram744_run0 :=
  box12112_30_gram744_run0_eq

private def box12112_30_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram744_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram744_left : Option (Grid 12) := box12112_30_gram744_leftRows.map Grid.ofRows
private theorem box12112_30_gram744_left_eq : splitChild? row12112Orientation.signs box12112_30_gram744_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram744_left := by decide +kernel

private def box12112_30_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram744_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram744_right : Option (Grid 12) := box12112_30_gram744_rightRows.map Grid.ofRows
private theorem box12112_30_gram744_right_eq : splitChild? row12112Orientation.signs box12112_30_gram744_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram744_right := by decide +kernel

private def box12112_30_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram744_left.bind (run row12112Orientation.signs 3 0xb26372835082))).map Grid.toRows)
private def box12112_30_gram745_run0 : Option (Grid 12) := box12112_30_gram745_run0Rows.map Grid.ofRows
private theorem box12112_30_gram745_run0_eq : (box12112_30_gram744_left.bind (run row12112Orientation.signs 3 0xb26372835082)) = box12112_30_gram745_run0 := by decide +kernel

private theorem box12112_30_gram745_run : box12112_30_gram744_left.bind (run row12112Orientation.signs 3 0xb26372835082) = box12112_30_gram745_run0 :=
  box12112_30_gram745_run0_eq

private def box12112_30_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram745_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram745_left : Option (Grid 12) := box12112_30_gram745_leftRows.map Grid.ofRows
private theorem box12112_30_gram745_left_eq : splitChild? row12112Orientation.signs box12112_30_gram745_run0 0 0 2 3 (35853926302227) false = box12112_30_gram745_left := by decide +kernel

private def box12112_30_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram745_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram745_right : Option (Grid 12) := box12112_30_gram745_rightRows.map Grid.ofRows
private theorem box12112_30_gram745_right_eq : splitChild? row12112Orientation.signs box12112_30_gram745_run0 0 0 2 3 (35853926302227) true = box12112_30_gram745_right := by decide +kernel

private def box12112_30_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram745_left.bind (run row12112Orientation.signs 25 0xb263a6b276b2b37243107285b263b3727532b263b37240514210549672857283b2635163b372753265326132513250322130))).map Grid.toRows)
private def box12112_30_gram746_run0 : Option (Grid 12) := box12112_30_gram746_run0Rows.map Grid.ofRows
private theorem box12112_30_gram746_run0_eq : (box12112_30_gram745_left.bind (run row12112Orientation.signs 25 0xb263a6b276b2b37243107285b263b3727532b263b37240514210549672857283b2635163b372753265326132513250322130)) = box12112_30_gram746_run0 := by decide +kernel

private theorem box12112_30_gram746_run : box12112_30_gram745_left.bind (run row12112Orientation.signs 25 0xb263a6b276b2b37243107285b263b3727532b263b37240514210549672857283b2635163b372753265326132513250322130) = box12112_30_gram746_run0 :=
  box12112_30_gram746_run0_eq

private def box12112_30_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram746_run0 0 0 3 6 (51137553204794) false).map Grid.toRows)
private def box12112_30_gram746_left : Option (Grid 12) := box12112_30_gram746_leftRows.map Grid.ofRows
private theorem box12112_30_gram746_left_eq : splitChild? row12112Orientation.signs box12112_30_gram746_run0 0 0 3 6 (51137553204794) false = box12112_30_gram746_left := by decide +kernel

private def box12112_30_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram746_run0 0 0 3 6 (51137553204794) true).map Grid.toRows)
private def box12112_30_gram746_right : Option (Grid 12) := box12112_30_gram746_rightRows.map Grid.ofRows
private theorem box12112_30_gram746_right_eq : splitChild? row12112Orientation.signs box12112_30_gram746_run0 0 0 3 6 (51137553204794) true = box12112_30_gram746_right := by decide +kernel

private def box12112_30_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram746_left.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b13242314031431054ba43b2b43242514051431054bab4324251405154bab563516365326132))).map Grid.toRows)
private def box12112_30_gram747_run0 : Option (Grid 12) := box12112_30_gram747_run0Rows.map Grid.ofRows
private theorem box12112_30_gram747_run0_eq : (box12112_30_gram746_left.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b13242314031431054ba43b2b43242514051431054bab4324251405154bab563516365326132)) = box12112_30_gram747_run0 := by decide +kernel

private theorem box12112_30_gram747_run : box12112_30_gram746_left.bind (run row12112Orientation.signs 25 0x541054ba51bab1a4a154b432b13242314031431054ba43b2b43242514051431054bab4324251405154bab563516365326132) = box12112_30_gram747_run0 :=
  box12112_30_gram747_run0_eq

def box12112_30_gram747 : Tree 12 := .close 25 0x541054ba51bab1a4a154b432b13242314031431054ba43b2b43242514051431054bab4324251405154bab563516365326132
private theorem box12112_30_gram747_checked : box12112_30_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram746_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram747_run (by decide +kernel)

private def box12112_30_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram746_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b362a152b4324251405154baa2b8a3b6a8b57285b873b5637563b2635163b3626532))).map Grid.toRows)
private def box12112_30_gram748_run0 : Option (Grid 12) := box12112_30_gram748_run0Rows.map Grid.ofRows
private theorem box12112_30_gram748_run0_eq : (box12112_30_gram746_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b362a152b4324251405154baa2b8a3b6a8b57285b873b5637563b2635163b3626532)) = box12112_30_gram748_run0 := by decide +kernel

private def box12112_30_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram748_run0.bind (run row12112Orientation.signs 6 0x51bab1a4b563b372b432b132))).map Grid.toRows)
private def box12112_30_gram748_run32 : Option (Grid 12) := box12112_30_gram748_run32Rows.map Grid.ofRows
private theorem box12112_30_gram748_run32_eq : (box12112_30_gram748_run0.bind (run row12112Orientation.signs 6 0x51bab1a4b563b372b432b132)) = box12112_30_gram748_run32 := by decide +kernel

private theorem box12112_30_gram748_run : box12112_30_gram746_right.bind (run row12112Orientation.signs 38 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b362a152b4324251405154baa2b8a3b6a8b57285b873b5637563b2635163b3626532) = box12112_30_gram748_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b362a152b4324251405154baa2b8a3b6a8b57285b873b5637563b2635163b3626532 box12112_30_gram748_run0_eq (box12112_30_gram748_run32_eq)

def box12112_30_gram748 : Tree 12 := .close 38 0x51bab1a4b563b372b432b132a1324251431054baa3b8a2b8a8b5a3b57285b873b5637563b26376b2b372b362a152b4324251405154baa2b8a3b6a8b57285b873b5637563b2635163b3626532
private theorem box12112_30_gram748_checked : box12112_30_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram746_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram748_run (by decide +kernel)

def box12112_30_gram746 : Tree 12 := .split 25 0xb263a6b276b2b37243107285b263b3727532b263b37240514210549672857283b2635163b372753265326132513250322130 3 6 (51137553204794) box12112_30_gram747 box12112_30_gram748
private theorem box12112_30_gram746_checked : box12112_30_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram746_run box12112_30_gram746_left_eq box12112_30_gram746_right_eq box12112_30_gram747_checked box12112_30_gram748_checked

private def box12112_30_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram745_right.bind (run row12112Orientation.signs 32 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263b3729362b832b432b1324310b263b372713292714251405154967285b263b3727532645151204210549672857283b2635382b372753265328132613251322130))).map Grid.toRows)
private def box12112_30_gram749_run0 : Option (Grid 12) := box12112_30_gram749_run0Rows.map Grid.ofRows
private theorem box12112_30_gram749_run0_eq : (box12112_30_gram745_right.bind (run row12112Orientation.signs 32 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263b3729362b832b432b1324310b263b372713292714251405154967285b263b3727532645151204210549672857283b2635382b372753265328132613251322130)) = box12112_30_gram749_run0 := by decide +kernel

private def box12112_30_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram749_run0.bind (run row12112Orientation.signs 20 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263))).map Grid.toRows)
private def box12112_30_gram749_run32 : Option (Grid 12) := box12112_30_gram749_run32Rows.map Grid.ofRows
private theorem box12112_30_gram749_run32_eq : (box12112_30_gram749_run0.bind (run row12112Orientation.signs 20 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263)) = box12112_30_gram749_run32 := by decide +kernel

private theorem box12112_30_gram749_run : box12112_30_gram745_right.bind (run row12112Orientation.signs 52 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263b3729362b832b432b1324310b263b372713292714251405154967285b263b3727532645151204210549672857283b2635382b372753265328132613251322130) = box12112_30_gram749_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263b3729362b832b432b1324310b263b372713292714251405154967285b263b3727532645151204210549672857283b2635382b372753265328132613251322130 box12112_30_gram749_run0_eq (box12112_30_gram749_run32_eq)

def box12112_30_gram749 : Tree 12 := .close 52 0xb1a4a142b432b13242314321429643b2b372b43242b192716451425154baa2b8a8b59183b563b263b3729362b832b432b1324310b263b372713292714251405154967285b263b3727532645151204210549672857283b2635382b372753265328132613251322130
private theorem box12112_30_gram749_checked : box12112_30_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram745_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram749_run (by decide +kernel)

def box12112_30_gram745 : Tree 12 := .split 3 0xb26372835082 2 3 (35853926302227) box12112_30_gram746 box12112_30_gram749
private theorem box12112_30_gram745_checked : box12112_30_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram744_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram745_run box12112_30_gram745_left_eq box12112_30_gram745_right_eq box12112_30_gram746_checked box12112_30_gram749_checked

private def box12112_30_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram744_right.bind (run row12112Orientation.signs 14 0xa3b6a6b2b372b263b372b263b372b263b3728673b263b37276327283))).map Grid.toRows)
private def box12112_30_gram750_run0 : Option (Grid 12) := box12112_30_gram750_run0Rows.map Grid.ofRows
private theorem box12112_30_gram750_run0_eq : (box12112_30_gram744_right.bind (run row12112Orientation.signs 14 0xa3b6a6b2b372b263b372b263b372b263b3728673b263b37276327283)) = box12112_30_gram750_run0 := by decide +kernel

private theorem box12112_30_gram750_run : box12112_30_gram744_right.bind (run row12112Orientation.signs 14 0xa3b6a6b2b372b263b372b263b372b263b3728673b263b37276327283) = box12112_30_gram750_run0 :=
  box12112_30_gram750_run0_eq

private def box12112_30_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram750_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram750_left : Option (Grid 12) := box12112_30_gram750_leftRows.map Grid.ofRows
private theorem box12112_30_gram750_left_eq : splitChild? row12112Orientation.signs box12112_30_gram750_run0 0 0 2 3 (35853926302227) false = box12112_30_gram750_left := by decide +kernel

private def box12112_30_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram750_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram750_right : Option (Grid 12) := box12112_30_gram750_rightRows.map Grid.ofRows
private theorem box12112_30_gram750_right_eq : splitChild? row12112Orientation.signs box12112_30_gram750_run0 0 0 2 3 (35853926302227) true = box12112_30_gram750_right := by decide +kernel

private def box12112_30_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram750_left.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b863b563b372b8326532b1328132513253867283b26381635163b3728632653261322130))).map Grid.toRows)
private def box12112_30_gram751_run0 : Option (Grid 12) := box12112_30_gram751_run0Rows.map Grid.ofRows
private theorem box12112_30_gram751_run0_eq : (box12112_30_gram750_left.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b863b563b372b8326532b1328132513253867283b26381635163b3728632653261322130)) = box12112_30_gram751_run0 := by decide +kernel

private theorem box12112_30_gram751_run : box12112_30_gram750_left.bind (run row12112Orientation.signs 22 0x51baa1b8a186a8b5b863b563b372b8326532b1328132513253867283b26381635163b3728632653261322130) = box12112_30_gram751_run0 :=
  box12112_30_gram751_run0_eq

def box12112_30_gram751 : Tree 12 := .close 22 0x51baa1b8a186a8b5b863b563b372b8326532b1328132513253867283b26381635163b3728632653261322130
private theorem box12112_30_gram751_checked : box12112_30_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram750_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram751_run (by decide +kernel)

private def box12112_30_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram750_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183a163a6538153a3b2a3528152b432b132a2514251532154ba51bab1a5b263b532b132a132b3729362a152b263a253b3729286a3b5a36572838673b5637632b5326532613251322130))).map Grid.toRows)
private def box12112_30_gram752_run0 : Option (Grid 12) := box12112_30_gram752_run0Rows.map Grid.ofRows
private theorem box12112_30_gram752_run0_eq : (box12112_30_gram750_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183a163a6538153a3b2a3528152b432b132a2514251532154ba51bab1a5b263b532b132a132b3729362a152b263a253b3729286a3b5a36572838673b5637632b5326532613251322130)) = box12112_30_gram752_run0 := by decide +kernel

private def box12112_30_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram752_run0.bind (run row12112Orientation.signs 7 0xb1a4a1949183a163a6538153a3b2))).map Grid.toRows)
private def box12112_30_gram752_run32 : Option (Grid 12) := box12112_30_gram752_run32Rows.map Grid.ofRows
private theorem box12112_30_gram752_run32_eq : (box12112_30_gram752_run0.bind (run row12112Orientation.signs 7 0xb1a4a1949183a163a6538153a3b2)) = box12112_30_gram752_run32 := by decide +kernel

private theorem box12112_30_gram752_run : box12112_30_gram750_right.bind (run row12112Orientation.signs 39 0xb1a4a1949183a163a6538153a3b2a3528152b432b132a2514251532154ba51bab1a5b263b532b132a132b3729362a152b263a253b3729286a3b5a36572838673b5637632b5326532613251322130) = box12112_30_gram752_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a1949183a163a6538153a3b2a3528152b432b132a2514251532154ba51bab1a5b263b532b132a132b3729362a152b263a253b3729286a3b5a36572838673b5637632b5326532613251322130 box12112_30_gram752_run0_eq (box12112_30_gram752_run32_eq)

def box12112_30_gram752 : Tree 12 := .close 39 0xb1a4a1949183a163a6538153a3b2a3528152b432b132a2514251532154ba51bab1a5b263b532b132a132b3729362a152b263a253b3729286a3b5a36572838673b5637632b5326532613251322130
private theorem box12112_30_gram752_checked : box12112_30_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram750_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram752_run (by decide +kernel)

def box12112_30_gram750 : Tree 12 := .split 14 0xa3b6a6b2b372b263b372b263b372b263b3728673b263b37276327283 2 3 (35853926302227) box12112_30_gram751 box12112_30_gram752
private theorem box12112_30_gram750_checked : box12112_30_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram744_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram750_run box12112_30_gram750_left_eq box12112_30_gram750_right_eq box12112_30_gram751_checked box12112_30_gram752_checked

def box12112_30_gram744 : Tree 12 := .split 3 0x728575637683 2 8 (-153377337276482) box12112_30_gram745 box12112_30_gram750
private theorem box12112_30_gram744_checked : box12112_30_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram743_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram744_run box12112_30_gram744_left_eq box12112_30_gram744_right_eq box12112_30_gram745_checked box12112_30_gram750_checked

private def box12112_30_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram743_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372728575637683516365326032))).map Grid.toRows)
private def box12112_30_gram753_run0 : Option (Grid 12) := box12112_30_gram753_run0Rows.map Grid.ofRows
private theorem box12112_30_gram753_run0_eq : (box12112_30_gram743_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372728575637683516365326032)) = box12112_30_gram753_run0 := by decide +kernel

private theorem box12112_30_gram753_run : box12112_30_gram743_right.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372728575637683516365326032) = box12112_30_gram753_run0 :=
  box12112_30_gram753_run0_eq

private def box12112_30_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram753_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram753_left : Option (Grid 12) := box12112_30_gram753_leftRows.map Grid.ofRows
private theorem box12112_30_gram753_left_eq : splitChild? row12112Orientation.signs box12112_30_gram753_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram753_left := by decide +kernel

private def box12112_30_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram753_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram753_right : Option (Grid 12) := box12112_30_gram753_rightRows.map Grid.ofRows
private theorem box12112_30_gram753_right_eq : splitChild? row12112Orientation.signs box12112_30_gram753_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram753_right := by decide +kernel

private def box12112_30_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram753_left.bind (run row12112Orientation.signs 6 0x76b2b372a285728572835082))).map Grid.toRows)
private def box12112_30_gram754_run0 : Option (Grid 12) := box12112_30_gram754_run0Rows.map Grid.ofRows
private theorem box12112_30_gram754_run0_eq : (box12112_30_gram753_left.bind (run row12112Orientation.signs 6 0x76b2b372a285728572835082)) = box12112_30_gram754_run0 := by decide +kernel

private theorem box12112_30_gram754_run : box12112_30_gram753_left.bind (run row12112Orientation.signs 6 0x76b2b372a285728572835082) = box12112_30_gram754_run0 :=
  box12112_30_gram754_run0_eq

private def box12112_30_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram754_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram754_left : Option (Grid 12) := box12112_30_gram754_leftRows.map Grid.ofRows
private theorem box12112_30_gram754_left_eq : splitChild? row12112Orientation.signs box12112_30_gram754_run0 0 0 2 3 (35853926302227) false = box12112_30_gram754_left := by decide +kernel

private def box12112_30_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram754_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram754_right : Option (Grid 12) := box12112_30_gram754_rightRows.map Grid.ofRows
private theorem box12112_30_gram754_right_eq : splitChild? row12112Orientation.signs box12112_30_gram754_run0 0 0 2 3 (35853926302227) true = box12112_30_gram754_right := by decide +kernel

private def box12112_30_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram754_left.bind (run row12112Orientation.signs 24 0x51bab532b132a132a3b8a2b8a3b5b873b372b362a352b532a2b8a3b6a8b57285b873b5637563b263b372b36251322130))).map Grid.toRows)
private def box12112_30_gram755_run0 : Option (Grid 12) := box12112_30_gram755_run0Rows.map Grid.ofRows
private theorem box12112_30_gram755_run0_eq : (box12112_30_gram754_left.bind (run row12112Orientation.signs 24 0x51bab532b132a132a3b8a2b8a3b5b873b372b362a352b532a2b8a3b6a8b57285b873b5637563b263b372b36251322130)) = box12112_30_gram755_run0 := by decide +kernel

private theorem box12112_30_gram755_run : box12112_30_gram754_left.bind (run row12112Orientation.signs 24 0x51bab532b132a132a3b8a2b8a3b5b873b372b362a352b532a2b8a3b6a8b57285b873b5637563b263b372b36251322130) = box12112_30_gram755_run0 :=
  box12112_30_gram755_run0_eq

def box12112_30_gram755 : Tree 12 := .close 24 0x51bab532b132a132a3b8a2b8a3b5b873b372b362a352b532a2b8a3b6a8b57285b873b5637563b263b372b36251322130
private theorem box12112_30_gram755_checked : box12112_30_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram754_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram755_run (by decide +kernel)

private def box12112_30_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram754_right.bind (run row12112Orientation.signs 24 0x51baa1b5b1a551bab563b372a152b132a2b8a8b5b873b563b263b372b3626532512072857563b2635382b36251322130))).map Grid.toRows)
private def box12112_30_gram756_run0 : Option (Grid 12) := box12112_30_gram756_run0Rows.map Grid.ofRows
private theorem box12112_30_gram756_run0_eq : (box12112_30_gram754_right.bind (run row12112Orientation.signs 24 0x51baa1b5b1a551bab563b372a152b132a2b8a8b5b873b563b263b372b3626532512072857563b2635382b36251322130)) = box12112_30_gram756_run0 := by decide +kernel

private theorem box12112_30_gram756_run : box12112_30_gram754_right.bind (run row12112Orientation.signs 24 0x51baa1b5b1a551bab563b372a152b132a2b8a8b5b873b563b263b372b3626532512072857563b2635382b36251322130) = box12112_30_gram756_run0 :=
  box12112_30_gram756_run0_eq

def box12112_30_gram756 : Tree 12 := .close 24 0x51baa1b5b1a551bab563b372a152b132a2b8a8b5b873b563b263b372b3626532512072857563b2635382b36251322130
private theorem box12112_30_gram756_checked : box12112_30_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram754_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram756_run (by decide +kernel)

def box12112_30_gram754 : Tree 12 := .split 6 0x76b2b372a285728572835082 2 3 (35853926302227) box12112_30_gram755 box12112_30_gram756
private theorem box12112_30_gram754_checked : box12112_30_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram753_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram754_run box12112_30_gram754_left_eq box12112_30_gram754_right_eq box12112_30_gram755_checked box12112_30_gram756_checked

private def box12112_30_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram753_right.bind (run row12112Orientation.signs 32 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b26374b2b372b3627632b5327480a3b8a2b8a8b542a572b380b3b873b263b063b372b362a1527032a2b84297a3b69286a8b572b3b8738673b563b263b37272835082))).map Grid.toRows)
private def box12112_30_gram757_run0 : Option (Grid 12) := box12112_30_gram757_run0Rows.map Grid.ofRows
private theorem box12112_30_gram757_run0_eq : (box12112_30_gram753_right.bind (run row12112Orientation.signs 32 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b26374b2b372b3627632b5327480a3b8a2b8a8b542a572b380b3b873b263b063b372b362a1527032a2b84297a3b69286a8b572b3b8738673b563b263b37272835082)) = box12112_30_gram757_run0 := by decide +kernel

private def box12112_30_gram757_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram757_run0.bind (run row12112Orientation.signs 28 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b263))).map Grid.toRows)
private def box12112_30_gram757_run32 : Option (Grid 12) := box12112_30_gram757_run32Rows.map Grid.ofRows
private theorem box12112_30_gram757_run32_eq : (box12112_30_gram757_run0.bind (run row12112Orientation.signs 28 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b263)) = box12112_30_gram757_run32 := by decide +kernel

private theorem box12112_30_gram757_run : box12112_30_gram753_right.bind (run row12112Orientation.signs 60 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b26374b2b372b3627632b5327480a3b8a2b8a8b542a572b380b3b873b263b063b372b362a1527032a2b84297a3b69286a8b572b3b8738673b563b263b37272835082) = box12112_30_gram757_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b26374b2b372b3627632b5327480a3b8a2b8a8b542a572b380b3b873b263b063b372b362a1527032a2b84297a3b69286a8b572b3b8738673b563b263b37272835082 box12112_30_gram757_run0_eq (box12112_30_gram757_run32_eq)

def box12112_30_gram757 : Tree 12 := .close 60 0x543154ba51bab1a443b2b432b1324231431043b2b372a1324251405154ba42a5b532b432a2b842979286a8b5a3b542a5b8738673b563b26374b2b372b3627632b5327480a3b8a2b8a8b542a572b380b3b873b263b063b372b362a1527032a2b84297a3b69286a8b572b3b8738673b563b263b37272835082
private theorem box12112_30_gram757_checked : box12112_30_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram753_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram757_run (by decide +kernel)

def box12112_30_gram753 : Tree 12 := .split 14 0xb263b372b362b263b372b362b263b372728575637683516365326032 2 8 (-153377337276482) box12112_30_gram754 box12112_30_gram757
private theorem box12112_30_gram753_checked : box12112_30_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram743_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram753_run box12112_30_gram753_left_eq box12112_30_gram753_right_eq box12112_30_gram754_checked box12112_30_gram757_checked

def box12112_30_gram743 : Tree 12 := .split 3 0xb17351322130 3 6 (57003352704467) box12112_30_gram744 box12112_30_gram753
private theorem box12112_30_gram743_checked : box12112_30_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram743_run box12112_30_gram743_left_eq box12112_30_gram743_right_eq box12112_30_gram744_checked box12112_30_gram753_checked

private def box12112_30_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram742_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857283b16261322130))).map Grid.toRows)
private def box12112_30_gram758_run0 : Option (Grid 12) := box12112_30_gram758_run0Rows.map Grid.ofRows
private theorem box12112_30_gram758_run0_eq : (box12112_30_gram742_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857283b16261322130)) = box12112_30_gram758_run0 := by decide +kernel

private theorem box12112_30_gram758_run : box12112_30_gram742_right.bind (run row12112Orientation.signs 10 0x7532713292717285753272857283b16261322130) = box12112_30_gram758_run0 :=
  box12112_30_gram758_run0_eq

private def box12112_30_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram758_run0 0 0 3 6 (57003352704467) false).map Grid.toRows)
private def box12112_30_gram758_left : Option (Grid 12) := box12112_30_gram758_leftRows.map Grid.ofRows
private theorem box12112_30_gram758_left_eq : splitChild? row12112Orientation.signs box12112_30_gram758_run0 0 0 3 6 (57003352704467) false = box12112_30_gram758_left := by decide +kernel

private def box12112_30_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram758_run0 0 0 3 6 (57003352704467) true).map Grid.toRows)
private def box12112_30_gram758_right : Option (Grid 12) := box12112_30_gram758_rightRows.map Grid.ofRows
private theorem box12112_30_gram758_right_eq : splitChild? row12112Orientation.signs box12112_30_gram758_run0 0 0 3 6 (57003352704467) true = box12112_30_gram758_right := by decide +kernel

private def box12112_30_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram758_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2636032))).map Grid.toRows)
private def box12112_30_gram759_run0 : Option (Grid 12) := box12112_30_gram759_run0Rows.map Grid.ofRows
private theorem box12112_30_gram759_run0_eq : (box12112_30_gram758_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2636032)) = box12112_30_gram759_run0 := by decide +kernel

private theorem box12112_30_gram759_run : box12112_30_gram758_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b2636032) = box12112_30_gram759_run0 :=
  box12112_30_gram759_run0_eq

private def box12112_30_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram759_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram759_left : Option (Grid 12) := box12112_30_gram759_leftRows.map Grid.ofRows
private theorem box12112_30_gram759_left_eq : splitChild? row12112Orientation.signs box12112_30_gram759_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram759_left := by decide +kernel

private def box12112_30_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram759_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram759_right : Option (Grid 12) := box12112_30_gram759_rightRows.map Grid.ofRows
private theorem box12112_30_gram759_right_eq : splitChild? row12112Orientation.signs box12112_30_gram759_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram759_right := by decide +kernel

private def box12112_30_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram759_left.bind (run row12112Orientation.signs 22 0x51bab1a5a1949183b563b37293626532b1325132927192867285758372837183b263b3825382b37286328132))).map Grid.toRows)
private def box12112_30_gram760_run0 : Option (Grid 12) := box12112_30_gram760_run0Rows.map Grid.ofRows
private theorem box12112_30_gram760_run0_eq : (box12112_30_gram759_left.bind (run row12112Orientation.signs 22 0x51bab1a5a1949183b563b37293626532b1325132927192867285758372837183b263b3825382b37286328132)) = box12112_30_gram760_run0 := by decide +kernel

private theorem box12112_30_gram760_run : box12112_30_gram759_left.bind (run row12112Orientation.signs 22 0x51bab1a5a1949183b563b37293626532b1325132927192867285758372837183b263b3825382b37286328132) = box12112_30_gram760_run0 :=
  box12112_30_gram760_run0_eq

def box12112_30_gram760 : Tree 12 := .close 22 0x51bab1a5a1949183b563b37293626532b1325132927192867285758372837183b263b3825382b37286328132
private theorem box12112_30_gram760_checked : box12112_30_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram760_run (by decide +kernel)

private def box12112_30_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram759_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b063b3729172713272855082))).map Grid.toRows)
private def box12112_30_gram761_run0 : Option (Grid 12) := box12112_30_gram761_run0Rows.map Grid.ofRows
private theorem box12112_30_gram761_run0_eq : (box12112_30_gram759_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b063b3729172713272855082)) = box12112_30_gram761_run0 := by decide +kernel

private theorem box12112_30_gram761_run : box12112_30_gram759_right.bind (run row12112Orientation.signs 10 0xb372b263b372b263b063b3729172713272855082) = box12112_30_gram761_run0 :=
  box12112_30_gram761_run0_eq

private def box12112_30_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram761_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram761_left : Option (Grid 12) := box12112_30_gram761_leftRows.map Grid.ofRows
private theorem box12112_30_gram761_left_eq : splitChild? row12112Orientation.signs box12112_30_gram761_run0 0 0 2 3 (47809034999479) false = box12112_30_gram761_left := by decide +kernel

private def box12112_30_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram761_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram761_right : Option (Grid 12) := box12112_30_gram761_rightRows.map Grid.ofRows
private theorem box12112_30_gram761_right_eq : splitChild? row12112Orientation.signs box12112_30_gram761_run0 0 0 2 3 (47809034999479) true = box12112_30_gram761_right := by decide +kernel

private def box12112_30_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram761_left.bind (run row12112Orientation.signs 25 0xb372b832b132a150a0b8a8b5b563b263b37280628673b263b37250329271a0b65062b832a632763265325132b03260322130))).map Grid.toRows)
private def box12112_30_gram762_run0 : Option (Grid 12) := box12112_30_gram762_run0Rows.map Grid.ofRows
private theorem box12112_30_gram762_run0_eq : (box12112_30_gram761_left.bind (run row12112Orientation.signs 25 0xb372b832b132a150a0b8a8b5b563b263b37280628673b263b37250329271a0b65062b832a632763265325132b03260322130)) = box12112_30_gram762_run0 := by decide +kernel

private theorem box12112_30_gram762_run : box12112_30_gram761_left.bind (run row12112Orientation.signs 25 0xb372b832b132a150a0b8a8b5b563b263b37280628673b263b37250329271a0b65062b832a632763265325132b03260322130) = box12112_30_gram762_run0 :=
  box12112_30_gram762_run0_eq

private def box12112_30_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram762_run0 0 0 3 6 (51137553204794) false).map Grid.toRows)
private def box12112_30_gram762_left : Option (Grid 12) := box12112_30_gram762_leftRows.map Grid.ofRows
private theorem box12112_30_gram762_left_eq : splitChild? row12112Orientation.signs box12112_30_gram762_run0 0 0 3 6 (51137553204794) false = box12112_30_gram762_left := by decide +kernel

private def box12112_30_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram762_run0 0 0 3 6 (51137553204794) true).map Grid.toRows)
private def box12112_30_gram762_right : Option (Grid 12) := box12112_30_gram762_rightRows.map Grid.ofRows
private theorem box12112_30_gram762_right_eq : splitChild? row12112Orientation.signs box12112_30_gram762_run0 0 0 3 6 (51137553204794) true = box12112_30_gram762_right := by decide +kernel

private def box12112_30_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram762_left.bind (run row12112Orientation.signs 20 0x51a4a154a152a2b1546151baa152b132a2b1a150a0b8a8b5b1a5a194b563b263b063916261326032))).map Grid.toRows)
private def box12112_30_gram763_run0 : Option (Grid 12) := box12112_30_gram763_run0Rows.map Grid.ofRows
private theorem box12112_30_gram763_run0_eq : (box12112_30_gram762_left.bind (run row12112Orientation.signs 20 0x51a4a154a152a2b1546151baa152b132a2b1a150a0b8a8b5b1a5a194b563b263b063916261326032)) = box12112_30_gram763_run0 := by decide +kernel

private theorem box12112_30_gram763_run : box12112_30_gram762_left.bind (run row12112Orientation.signs 20 0x51a4a154a152a2b1546151baa152b132a2b1a150a0b8a8b5b1a5a194b563b263b063916261326032) = box12112_30_gram763_run0 :=
  box12112_30_gram763_run0_eq

def box12112_30_gram763 : Tree 12 := .close 20 0x51a4a154a152a2b1546151baa152b132a2b1a150a0b8a8b5b1a5a194b563b263b063916261326032
private theorem box12112_30_gram763_checked : box12112_30_gram763.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram762_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram763_run (by decide +kernel)

private def box12112_30_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram762_right.bind (run row12112Orientation.signs 19 0x325151bab1a5b563b372a152a2b1b321a150a0b8a8b5b1a5a194b563b263b063916265326132))).map Grid.toRows)
private def box12112_30_gram764_run0 : Option (Grid 12) := box12112_30_gram764_run0Rows.map Grid.ofRows
private theorem box12112_30_gram764_run0_eq : (box12112_30_gram762_right.bind (run row12112Orientation.signs 19 0x325151bab1a5b563b372a152a2b1b321a150a0b8a8b5b1a5a194b563b263b063916265326132)) = box12112_30_gram764_run0 := by decide +kernel

private theorem box12112_30_gram764_run : box12112_30_gram762_right.bind (run row12112Orientation.signs 19 0x325151bab1a5b563b372a152a2b1b321a150a0b8a8b5b1a5a194b563b263b063916265326132) = box12112_30_gram764_run0 :=
  box12112_30_gram764_run0_eq

def box12112_30_gram764 : Tree 12 := .close 19 0x325151bab1a5b563b372a152a2b1b321a150a0b8a8b5b1a5a194b563b263b063916265326132
private theorem box12112_30_gram764_checked : box12112_30_gram764.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram762_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram764_run (by decide +kernel)

def box12112_30_gram762 : Tree 12 := .split 25 0xb372b832b132a150a0b8a8b5b563b263b37280628673b263b37250329271a0b65062b832a632763265325132b03260322130 3 6 (51137553204794) box12112_30_gram763 box12112_30_gram764
private theorem box12112_30_gram762_checked : box12112_30_gram762.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram761_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram762_run box12112_30_gram762_left_eq box12112_30_gram762_right_eq box12112_30_gram763_checked box12112_30_gram764_checked

private def box12112_30_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram761_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_30_gram765_run0 : Option (Grid 12) := box12112_30_gram765_run0Rows.map Grid.ofRows
private theorem box12112_30_gram765_run0_eq : (box12112_30_gram761_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130)) = box12112_30_gram765_run0 := by decide +kernel

private theorem box12112_30_gram765_run : box12112_30_gram761_right.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130) = box12112_30_gram765_run0 :=
  box12112_30_gram765_run0_eq

def box12112_30_gram765 : Tree 12 := .close 14 0x805151bab1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_30_gram765_checked : box12112_30_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram761_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram765_run (by decide +kernel)

def box12112_30_gram761 : Tree 12 := .split 10 0xb372b263b372b263b063b3729172713272855082 2 3 (47809034999479) box12112_30_gram762 box12112_30_gram765
private theorem box12112_30_gram761_checked : box12112_30_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram759_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram761_run box12112_30_gram761_left_eq box12112_30_gram761_right_eq box12112_30_gram762_checked box12112_30_gram765_checked

def box12112_30_gram759 : Tree 12 := .split 10 0xb263b372b263b372b263b372b263b372b2636032 2 8 (-153377337276482) box12112_30_gram760 box12112_30_gram761
private theorem box12112_30_gram759_checked : box12112_30_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram758_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram759_run box12112_30_gram759_left_eq box12112_30_gram759_right_eq box12112_30_gram760_checked box12112_30_gram761_checked

private def box12112_30_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram758_right.bind (run row12112Orientation.signs 18 0xa8b5b563b372b832b263b3729362a05292718673b2635063b37291627632653261326032))).map Grid.toRows)
private def box12112_30_gram766_run0 : Option (Grid 12) := box12112_30_gram766_run0Rows.map Grid.ofRows
private theorem box12112_30_gram766_run0_eq : (box12112_30_gram758_right.bind (run row12112Orientation.signs 18 0xa8b5b563b372b832b263b3729362a05292718673b2635063b37291627632653261326032)) = box12112_30_gram766_run0 := by decide +kernel

private theorem box12112_30_gram766_run : box12112_30_gram758_right.bind (run row12112Orientation.signs 18 0xa8b5b563b372b832b263b3729362a05292718673b2635063b37291627632653261326032) = box12112_30_gram766_run0 :=
  box12112_30_gram766_run0_eq

private def box12112_30_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram766_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram766_left : Option (Grid 12) := box12112_30_gram766_leftRows.map Grid.ofRows
private theorem box12112_30_gram766_left_eq : splitChild? row12112Orientation.signs box12112_30_gram766_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram766_left := by decide +kernel

private def box12112_30_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram766_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram766_right : Option (Grid 12) := box12112_30_gram766_rightRows.map Grid.ofRows
private theorem box12112_30_gram766_right_eq : splitChild? row12112Orientation.signs box12112_30_gram766_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram766_right := by decide +kernel

private def box12112_30_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram766_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285a1948673b563b263b0637582b872b372b1729172763265327132513250329271a7219286a2857285a1947583728391837183b2635382b0825082806286328132))).map Grid.toRows)
private def box12112_30_gram767_run0 : Option (Grid 12) := box12112_30_gram767_run0Rows.map Grid.ofRows
private theorem box12112_30_gram767_run0_eq : (box12112_30_gram766_left.bind (run row12112Orientation.signs 32 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285a1948673b563b263b0637582b872b372b1729172763265327132513250329271a7219286a2857285a1947583728391837183b2635382b0825082806286328132)) = box12112_30_gram767_run0 := by decide +kernel

private def box12112_30_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram767_run0.bind (run row12112Orientation.signs 20 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285))).map Grid.toRows)
private def box12112_30_gram767_run32 : Option (Grid 12) := box12112_30_gram767_run32Rows.map Grid.ofRows
private theorem box12112_30_gram767_run32_eq : (box12112_30_gram767_run0.bind (run row12112Orientation.signs 20 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285)) = box12112_30_gram767_run32 := by decide +kernel

private theorem box12112_30_gram767_run : box12112_30_gram766_left.bind (run row12112Orientation.signs 52 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285a1948673b563b263b0637582b872b372b1729172763265327132513250329271a7219286a2857285a1947583728391837183b2635382b0825082806286328132) = box12112_30_gram767_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285a1948673b563b263b0637582b872b372b1729172763265327132513250329271a7219286a2857285a1947583728391837183b2635382b0825082806286328132 box12112_30_gram767_run0_eq (box12112_30_gram767_run32_eq)

def box12112_30_gram767 : Tree 12 := .close 52 0x8032325151bab1a5a165a194a6b3b5a3b563a653b3729172a321a150a3b8a0b8a3b79286a8b57285a1948673b563b263b0637582b872b372b1729172763265327132513250329271a7219286a2857285a1947583728391837183b2635382b0825082806286328132
private theorem box12112_30_gram767_checked : box12112_30_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram766_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram767_run (by decide +kernel)

private def box12112_30_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram766_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b063b37272855082))).map Grid.toRows)
private def box12112_30_gram768_run0 : Option (Grid 12) := box12112_30_gram768_run0Rows.map Grid.ofRows
private theorem box12112_30_gram768_run0_eq : (box12112_30_gram766_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b063b37272855082)) = box12112_30_gram768_run0 := by decide +kernel

private theorem box12112_30_gram768_run : box12112_30_gram766_right.bind (run row12112Orientation.signs 8 0xb372b263b372b263b063b37272855082) = box12112_30_gram768_run0 :=
  box12112_30_gram768_run0_eq

private def box12112_30_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram768_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram768_left : Option (Grid 12) := box12112_30_gram768_leftRows.map Grid.ofRows
private theorem box12112_30_gram768_left_eq : splitChild? row12112Orientation.signs box12112_30_gram768_run0 0 0 2 3 (47809034999479) false = box12112_30_gram768_left := by decide +kernel

private def box12112_30_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram768_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram768_right : Option (Grid 12) := box12112_30_gram768_rightRows.map Grid.ofRows
private theorem box12112_30_gram768_right_eq : splitChild? row12112Orientation.signs box12112_30_gram768_run0 0 0 2 3 (47809034999479) true = box12112_30_gram768_right := by decide +kernel

private def box12112_30_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram768_left.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132a2b19271a150a0b8a8b5b1a5b873b563b263b372b362b132b0325032a150a0b8a8b5a194b873b563b2635063b372b3629162b062806265326132513260322130))).map Grid.toRows)
private def box12112_30_gram769_run0 : Option (Grid 12) := box12112_30_gram769_run0Rows.map Grid.ofRows
private theorem box12112_30_gram769_run0_eq : (box12112_30_gram768_left.bind (run row12112Orientation.signs 32 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132a2b19271a150a0b8a8b5b1a5b873b563b263b372b362b132b0325032a150a0b8a8b5a194b873b563b2635063b372b3629162b062806265326132513260322130)) = box12112_30_gram769_run0 := by decide +kernel

private def box12112_30_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram769_run0.bind (run row12112Orientation.signs 20 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132))).map Grid.toRows)
private def box12112_30_gram769_run32 : Option (Grid 12) := box12112_30_gram769_run32Rows.map Grid.ofRows
private theorem box12112_30_gram769_run32_eq : (box12112_30_gram769_run0.bind (run row12112Orientation.signs 20 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132)) = box12112_30_gram769_run32 := by decide +kernel

private theorem box12112_30_gram769_run : box12112_30_gram768_left.bind (run row12112Orientation.signs 52 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132a2b19271a150a0b8a8b5b1a5b873b563b263b372b362b132b0325032a150a0b8a8b5a194b873b563b2635063b372b3629162b062806265326132513260322130) = box12112_30_gram769_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132a2b19271a150a0b8a8b5b1a5b873b563b263b372b362b132b0325032a150a0b8a8b5a194b873b563b2635063b372b3629162b062806265326132513260322130 box12112_30_gram769_run0_eq (box12112_30_gram769_run32_eq)

def box12112_30_gram769 : Tree 12 := .close 52 0x21a551a4a1949183a253a3b2a1b2a352a1528152a2b15461a251532151baa3b654969362a152b132a2b19271a150a0b8a8b5b1a5b873b563b263b372b362b132b0325032a150a0b8a8b5a194b873b563b2635063b372b3629162b062806265326132513260322130
private theorem box12112_30_gram769_checked : box12112_30_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram768_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram769_run (by decide +kernel)

private def box12112_30_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram768_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1525132a2b1a150a0b8a8b5b1a5a1947283b563b263538291628052b8326532b13261325132b0325032a0212130))).map Grid.toRows)
private def box12112_30_gram770_run0 : Option (Grid 12) := box12112_30_gram770_run0Rows.map Grid.ofRows
private theorem box12112_30_gram770_run0_eq : (box12112_30_gram768_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1525132a2b1a150a0b8a8b5b1a5a1947283b563b263538291628052b8326532b13261325132b0325032a0212130)) = box12112_30_gram770_run0 := by decide +kernel

private theorem box12112_30_gram770_run : box12112_30_gram768_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1525132a2b1a150a0b8a8b5b1a5a1947283b563b263538291628052b8326532b13261325132b0325032a0212130) = box12112_30_gram770_run0 :=
  box12112_30_gram770_run0_eq

def box12112_30_gram770 : Tree 12 := .close 27 0x51bab1a5b563b372a1525132a2b1a150a0b8a8b5b1a5a1947283b563b263538291628052b8326532b13261325132b0325032a0212130
private theorem box12112_30_gram770_checked : box12112_30_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram768_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram770_run (by decide +kernel)

def box12112_30_gram768 : Tree 12 := .split 8 0xb372b263b372b263b063b37272855082 2 3 (47809034999479) box12112_30_gram769 box12112_30_gram770
private theorem box12112_30_gram768_checked : box12112_30_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram766_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram768_run box12112_30_gram768_left_eq box12112_30_gram768_right_eq box12112_30_gram769_checked box12112_30_gram770_checked

def box12112_30_gram766 : Tree 12 := .split 18 0xa8b5b563b372b832b263b3729362a05292718673b2635063b37291627632653261326032 2 8 (-153377337276482) box12112_30_gram767 box12112_30_gram768
private theorem box12112_30_gram766_checked : box12112_30_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram758_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram766_run box12112_30_gram766_left_eq box12112_30_gram766_right_eq box12112_30_gram767_checked box12112_30_gram768_checked

def box12112_30_gram758 : Tree 12 := .split 10 0x7532713292717285753272857283b16261322130 3 6 (57003352704467) box12112_30_gram759 box12112_30_gram766
private theorem box12112_30_gram758_checked : box12112_30_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram742_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram758_run box12112_30_gram758_left_eq box12112_30_gram758_right_eq box12112_30_gram759_checked box12112_30_gram766_checked

def box12112_30_gram742 : Tree 12 := .split 1 0xa285 2 3 (41831480650853) box12112_30_gram743 box12112_30_gram758
theorem box12112_30_gram742_checked : box12112_30_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram741_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram742_run box12112_30_gram742_left_eq box12112_30_gram742_right_eq box12112_30_gram743_checked box12112_30_gram758_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
