module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box08.Bounds

/-! # Gram checks for row 12112 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram149_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_8_gram150_run0 : Option (Grid 12) := box12112_8_gram150_run0Rows.map Grid.ofRows
private theorem box12112_8_gram150_run0_eq : (box12112_8_gram149_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_8_gram150_run0 := by decide +kernel

private theorem box12112_8_gram150_run : box12112_8_gram149_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_8_gram150_run0 :=
  box12112_8_gram150_run0_eq

private def box12112_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram150_run0 0 0 3 6 (-11435552781389) false).map Grid.toRows)
private def box12112_8_gram150_left : Option (Grid 12) := box12112_8_gram150_leftRows.map Grid.ofRows
private theorem box12112_8_gram150_left_eq : splitChild? row12112Orientation.signs box12112_8_gram150_run0 0 0 3 6 (-11435552781389) false = box12112_8_gram150_left := by decide +kernel

private def box12112_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram150_run0 0 0 3 6 (-11435552781389) true).map Grid.toRows)
private def box12112_8_gram150_right : Option (Grid 12) := box12112_8_gram150_rightRows.map Grid.ofRows
private theorem box12112_8_gram150_right_eq : splitChild? row12112Orientation.signs box12112_8_gram150_run0 0 0 3 6 (-11435552781389) true = box12112_8_gram150_right := by decide +kernel

private def box12112_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram150_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_8_gram151_run0 : Option (Grid 12) := box12112_8_gram151_run0Rows.map Grid.ofRows
private theorem box12112_8_gram151_run0_eq : (box12112_8_gram150_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_8_gram151_run0 := by decide +kernel

private theorem box12112_8_gram151_run : box12112_8_gram150_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_8_gram151_run0 :=
  box12112_8_gram151_run0_eq

private def box12112_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram151_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram151_left : Option (Grid 12) := box12112_8_gram151_leftRows.map Grid.ofRows
private theorem box12112_8_gram151_left_eq : splitChild? row12112Orientation.signs box12112_8_gram151_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram151_left := by decide +kernel

private def box12112_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram151_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram151_right : Option (Grid 12) := box12112_8_gram151_rightRows.map Grid.ofRows
private theorem box12112_8_gram151_right_eq : splitChild? row12112Orientation.signs box12112_8_gram151_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram151_right := by decide +kernel

private theorem box12112_8_gram152_run : box12112_8_gram151_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram151_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram151_left

private def box12112_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram151_left 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram152_left : Option (Grid 12) := box12112_8_gram152_leftRows.map Grid.ofRows
private theorem box12112_8_gram152_left_eq : splitChild? row12112Orientation.signs box12112_8_gram151_left 0 0 2 3 (32817281340740) false = box12112_8_gram152_left := by decide +kernel

private def box12112_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram151_left 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram152_right : Option (Grid 12) := box12112_8_gram152_rightRows.map Grid.ofRows
private theorem box12112_8_gram152_right_eq : splitChild? row12112Orientation.signs box12112_8_gram151_left 0 0 2 3 (32817281340740) true = box12112_8_gram152_right := by decide +kernel

private def box12112_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram152_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2767632b16572837263513242107683516286528632653261322130))).map Grid.toRows)
private def box12112_8_gram153_run0 : Option (Grid 12) := box12112_8_gram153_run0Rows.map Grid.ofRows
private theorem box12112_8_gram153_run0_eq : (box12112_8_gram152_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2767632b16572837263513242107683516286528632653261322130)) = box12112_8_gram153_run0 := by decide +kernel

private theorem box12112_8_gram153_run : box12112_8_gram152_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2767632b16572837263513242107683516286528632653261322130) = box12112_8_gram153_run0 :=
  box12112_8_gram153_run0_eq

private def box12112_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram153_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram153_left : Option (Grid 12) := box12112_8_gram153_leftRows.map Grid.ofRows
private theorem box12112_8_gram153_left_eq : splitChild? row12112Orientation.signs box12112_8_gram153_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram153_left := by decide +kernel

private def box12112_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram153_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram153_right : Option (Grid 12) := box12112_8_gram153_rightRows.map Grid.ofRows
private theorem box12112_8_gram153_right_eq : splitChild? row12112Orientation.signs box12112_8_gram153_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram153_right := by decide +kernel

private def box12112_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram153_left.bind (run row12112Orientation.signs 8 0xb26376b3b8738163b372b53265326132))).map Grid.toRows)
private def box12112_8_gram154_run0 : Option (Grid 12) := box12112_8_gram154_run0Rows.map Grid.ofRows
private theorem box12112_8_gram154_run0_eq : (box12112_8_gram153_left.bind (run row12112Orientation.signs 8 0xb26376b3b8738163b372b53265326132)) = box12112_8_gram154_run0 := by decide +kernel

private theorem box12112_8_gram154_run : box12112_8_gram153_left.bind (run row12112Orientation.signs 8 0xb26376b3b8738163b372b53265326132) = box12112_8_gram154_run0 :=
  box12112_8_gram154_run0_eq

private def box12112_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram154_run0 0 0 2 8 (-146842405722274) false).map Grid.toRows)
private def box12112_8_gram154_left : Option (Grid 12) := box12112_8_gram154_leftRows.map Grid.ofRows
private theorem box12112_8_gram154_left_eq : splitChild? row12112Orientation.signs box12112_8_gram154_run0 0 0 2 8 (-146842405722274) false = box12112_8_gram154_left := by decide +kernel

private def box12112_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram154_run0 0 0 2 8 (-146842405722274) true).map Grid.toRows)
private def box12112_8_gram154_right : Option (Grid 12) := box12112_8_gram154_rightRows.map Grid.ofRows
private theorem box12112_8_gram154_right_eq : splitChild? row12112Orientation.signs box12112_8_gram154_run0 0 0 2 8 (-146842405722274) true = box12112_8_gram154_right := by decide +kernel

private def box12112_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram154_left.bind (run row12112Orientation.signs 32 0xb5a3a3414310a38543b2a152b43242314031a2b8a8b543b2b832b532425154bab873b263b372b532b432425154bab263b372b532b2635163b372513272835382))).map Grid.toRows)
private def box12112_8_gram155_run0 : Option (Grid 12) := box12112_8_gram155_run0Rows.map Grid.ofRows
private theorem box12112_8_gram155_run0_eq : (box12112_8_gram154_left.bind (run row12112Orientation.signs 32 0xb5a3a3414310a38543b2a152b43242314031a2b8a8b543b2b832b532425154bab873b263b372b532b432425154bab263b372b532b2635163b372513272835382)) = box12112_8_gram155_run0 := by decide +kernel

private theorem box12112_8_gram155_run : box12112_8_gram154_left.bind (run row12112Orientation.signs 32 0xb5a3a3414310a38543b2a152b43242314031a2b8a8b543b2b832b532425154bab873b263b372b532b432425154bab263b372b532b2635163b372513272835382) = box12112_8_gram155_run0 :=
  box12112_8_gram155_run0_eq

def box12112_8_gram155 : Tree 12 := .close 32 0xb5a3a3414310a38543b2a152b43242314031a2b8a8b543b2b832b532425154bab873b263b372b532b432425154bab263b372b532b2635163b372513272835382
private theorem box12112_8_gram155_checked : box12112_8_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram154_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram155_run (by decide +kernel)

private def box12112_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram154_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b37275326532b1325132a2b8b3875386a8b5a2857283b5635382b83286328132))).map Grid.toRows)
private def box12112_8_gram156_run0 : Option (Grid 12) := box12112_8_gram156_run0Rows.map Grid.ofRows
private theorem box12112_8_gram156_run0_eq : (box12112_8_gram154_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b37275326532b1325132a2b8b3875386a8b5a2857283b5635382b83286328132)) = box12112_8_gram156_run0 := by decide +kernel

private theorem box12112_8_gram156_run : box12112_8_gram154_right.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b37275326532b1325132a2b8b3875386a8b5a2857283b5635382b83286328132) = box12112_8_gram156_run0 :=
  box12112_8_gram156_run0_eq

def box12112_8_gram156 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163a182b37275326532b1325132a2b8b3875386a8b5a2857283b5635382b83286328132
private theorem box12112_8_gram156_checked : box12112_8_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram156_run (by decide +kernel)

def box12112_8_gram154 : Tree 12 := .split 8 0xb26376b3b8738163b372b53265326132 2 8 (-146842405722274) box12112_8_gram155 box12112_8_gram156
private theorem box12112_8_gram154_checked : box12112_8_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram154_run box12112_8_gram154_left_eq box12112_8_gram154_right_eq box12112_8_gram155_checked box12112_8_gram156_checked

private def box12112_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram153_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b1324251431054baa2b8a8b5b873b263b372b832b532b4324031b263726343b2b3728132425154ba76b3b563b26381635163b372863265326132))).map Grid.toRows)
private def box12112_8_gram157_run0 : Option (Grid 12) := box12112_8_gram157_run0Rows.map Grid.ofRows
private theorem box12112_8_gram157_run0_eq : (box12112_8_gram153_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4a152b432b1324251431054baa2b8a8b5b873b263b372b832b532b4324031b263726343b2b3728132425154ba76b3b563b26381635163b372863265326132)) = box12112_8_gram157_run0 := by decide +kernel

private def box12112_8_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram157_run0.bind (run row12112Orientation.signs 2 0x51baa1b8))).map Grid.toRows)
private def box12112_8_gram157_run32 : Option (Grid 12) := box12112_8_gram157_run32Rows.map Grid.ofRows
private theorem box12112_8_gram157_run32_eq : (box12112_8_gram157_run0.bind (run row12112Orientation.signs 2 0x51baa1b8)) = box12112_8_gram157_run32 := by decide +kernel

private theorem box12112_8_gram157_run : box12112_8_gram153_right.bind (run row12112Orientation.signs 34 0x51baa1b8b1a4a152b432b1324251431054baa2b8a8b5b873b263b372b832b532b4324031b263726343b2b3728132425154ba76b3b563b26381635163b372863265326132) = box12112_8_gram157_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b8b1a4a152b432b1324251431054baa2b8a8b5b873b263b372b832b532b4324031b263726343b2b3728132425154ba76b3b563b26381635163b372863265326132 box12112_8_gram157_run0_eq (box12112_8_gram157_run32_eq)

def box12112_8_gram157 : Tree 12 := .close 34 0x51baa1b8b1a4a152b432b1324251431054baa2b8a8b5b873b263b372b832b532b4324031b263726343b2b3728132425154ba76b3b563b26381635163b372863265326132
private theorem box12112_8_gram157_checked : box12112_8_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram157_run (by decide +kernel)

def box12112_8_gram153 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b2767632b16572837263513242107683516286528632653261322130 3 6 (-23484769309228) box12112_8_gram154 box12112_8_gram157
private theorem box12112_8_gram153_checked : box12112_8_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram153_run box12112_8_gram153_left_eq box12112_8_gram153_right_eq box12112_8_gram154_checked box12112_8_gram157_checked

private def box12112_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram152_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726350635162865265326132513260322130))).map Grid.toRows)
private def box12112_8_gram158_run0 : Option (Grid 12) := box12112_8_gram158_run0Rows.map Grid.ofRows
private theorem box12112_8_gram158_run0_eq : (box12112_8_gram152_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726350635162865265326132513260322130)) = box12112_8_gram158_run0 := by decide +kernel

private theorem box12112_8_gram158_run : box12112_8_gram152_right.bind (run row12112Orientation.signs 19 0x7285753272857532728575327285503275217283726350635162865265326132513260322130) = box12112_8_gram158_run0 :=
  box12112_8_gram158_run0_eq

private def box12112_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram158_run0 0 0 3 6 (-23484769309228) false).map Grid.toRows)
private def box12112_8_gram158_left : Option (Grid 12) := box12112_8_gram158_leftRows.map Grid.ofRows
private theorem box12112_8_gram158_left_eq : splitChild? row12112Orientation.signs box12112_8_gram158_run0 0 0 3 6 (-23484769309228) false = box12112_8_gram158_left := by decide +kernel

private def box12112_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram158_run0 0 0 3 6 (-23484769309228) true).map Grid.toRows)
private def box12112_8_gram158_right : Option (Grid 12) := box12112_8_gram158_rightRows.map Grid.ofRows
private theorem box12112_8_gram158_right_eq : splitChild? row12112Orientation.signs box12112_8_gram158_run0 0 0 3 6 (-23484769309228) true = box12112_8_gram158_right := by decide +kernel

private def box12112_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram158_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271))).map Grid.toRows)
private def box12112_8_gram159_run0 : Option (Grid 12) := box12112_8_gram159_run0Rows.map Grid.ofRows
private theorem box12112_8_gram159_run0_eq : (box12112_8_gram158_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271)) = box12112_8_gram159_run0 := by decide +kernel

private theorem box12112_8_gram159_run : box12112_8_gram158_left.bind (run row12112Orientation.signs 5 0xb1659362713261329271) = box12112_8_gram159_run0 :=
  box12112_8_gram159_run0_eq

private def box12112_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram159_run0 0 0 2 8 (-146842405722274) false).map Grid.toRows)
private def box12112_8_gram159_left : Option (Grid 12) := box12112_8_gram159_leftRows.map Grid.ofRows
private theorem box12112_8_gram159_left_eq : splitChild? row12112Orientation.signs box12112_8_gram159_run0 0 0 2 8 (-146842405722274) false = box12112_8_gram159_left := by decide +kernel

private def box12112_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram159_run0 0 0 2 8 (-146842405722274) true).map Grid.toRows)
private def box12112_8_gram159_right : Option (Grid 12) := box12112_8_gram159_rightRows.map Grid.ofRows
private theorem box12112_8_gram159_right_eq : splitChild? row12112Orientation.signs box12112_8_gram159_run0 0 0 2 8 (-146842405722274) true = box12112_8_gram159_right := by decide +kernel

private def box12112_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram159_left.bind (run row12112Orientation.signs 26 0x81966194648386928632813284914391927182968196928672859183816386929362753271329271928672857283918386328132))).map Grid.toRows)
private def box12112_8_gram160_run0 : Option (Grid 12) := box12112_8_gram160_run0Rows.map Grid.ofRows
private theorem box12112_8_gram160_run0_eq : (box12112_8_gram159_left.bind (run row12112Orientation.signs 26 0x81966194648386928632813284914391927182968196928672859183816386929362753271329271928672857283918386328132)) = box12112_8_gram160_run0 := by decide +kernel

private theorem box12112_8_gram160_run : box12112_8_gram159_left.bind (run row12112Orientation.signs 26 0x81966194648386928632813284914391927182968196928672859183816386929362753271329271928672857283918386328132) = box12112_8_gram160_run0 :=
  box12112_8_gram160_run0_eq

def box12112_8_gram160 : Tree 12 := .close 26 0x81966194648386928632813284914391927182968196928672859183816386929362753271329271928672857283918386328132
private theorem box12112_8_gram160_checked : box12112_8_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram159_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram160_run (by decide +kernel)

private def box12112_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram159_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b263b37291729286b2767683863265327132513272838652))).map Grid.toRows)
private def box12112_8_gram161_run0 : Option (Grid 12) := box12112_8_gram161_run0Rows.map Grid.ofRows
private theorem box12112_8_gram161_run0_eq : (box12112_8_gram159_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b263b37291729286b2767683863265327132513272838652)) = box12112_8_gram161_run0 := by decide +kernel

private theorem box12112_8_gram161_run : box12112_8_gram159_right.bind (run row12112Orientation.signs 18 0x21b7b1a5b563b263b372a194b263b37291729286b2767683863265327132513272838652) = box12112_8_gram161_run0 :=
  box12112_8_gram161_run0_eq

def box12112_8_gram161 : Tree 12 := .close 18 0x21b7b1a5b563b263b372a194b263b37291729286b2767683863265327132513272838652
private theorem box12112_8_gram161_checked : box12112_8_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram161_run (by decide +kernel)

def box12112_8_gram159 : Tree 12 := .split 5 0xb1659362713261329271 2 8 (-146842405722274) box12112_8_gram160 box12112_8_gram161
private theorem box12112_8_gram159_checked : box12112_8_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram159_run box12112_8_gram159_left_eq box12112_8_gram159_right_eq box12112_8_gram160_checked box12112_8_gram161_checked

private def box12112_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram158_right.bind (run row12112Orientation.signs 6 0xb16593628652653261329271))).map Grid.toRows)
private def box12112_8_gram162_run0 : Option (Grid 12) := box12112_8_gram162_run0Rows.map Grid.ofRows
private theorem box12112_8_gram162_run0_eq : (box12112_8_gram158_right.bind (run row12112Orientation.signs 6 0xb16593628652653261329271)) = box12112_8_gram162_run0 := by decide +kernel

private theorem box12112_8_gram162_run : box12112_8_gram158_right.bind (run row12112Orientation.signs 6 0xb16593628652653261329271) = box12112_8_gram162_run0 :=
  box12112_8_gram162_run0_eq

private def box12112_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram162_run0 0 0 2 8 (-146842405722274) false).map Grid.toRows)
private def box12112_8_gram162_left : Option (Grid 12) := box12112_8_gram162_leftRows.map Grid.ofRows
private theorem box12112_8_gram162_left_eq : splitChild? row12112Orientation.signs box12112_8_gram162_run0 0 0 2 8 (-146842405722274) false = box12112_8_gram162_left := by decide +kernel

private def box12112_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram162_run0 0 0 2 8 (-146842405722274) true).map Grid.toRows)
private def box12112_8_gram162_right : Option (Grid 12) := box12112_8_gram162_rightRows.map Grid.ofRows
private theorem box12112_8_gram162_right_eq : splitChild? row12112Orientation.signs box12112_8_gram162_run0 0 0 2 8 (-146842405722274) true = box12112_8_gram162_right := by decide +kernel

private def box12112_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram162_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683816390718690906595827132703292719071b276728591839362906276327532713270329286a194728391835082805286328132))).map Grid.toRows)
private def box12112_8_gram163_run0 : Option (Grid 12) := box12112_8_gram163_run0Rows.map Grid.ofRows
private theorem box12112_8_gram163_run0_eq : (box12112_8_gram162_left.bind (run row12112Orientation.signs 32 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683816390718690906595827132703292719071b276728591839362906276327532713270329286a194728391835082805286328132)) = box12112_8_gram163_run0 := by decide +kernel

private def box12112_8_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram163_run0.bind (run row12112Orientation.signs 10 0x61b7b176b1a57683b56365825182b13271327281))).map Grid.toRows)
private def box12112_8_gram163_run32 : Option (Grid 12) := box12112_8_gram163_run32Rows.map Grid.ofRows
private theorem box12112_8_gram163_run32_eq : (box12112_8_gram163_run0.bind (run row12112Orientation.signs 10 0x61b7b176b1a57683b56365825182b13271327281)) = box12112_8_gram163_run32 := by decide +kernel

private theorem box12112_8_gram163_run : box12112_8_gram162_left.bind (run row12112Orientation.signs 42 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683816390718690906595827132703292719071b276728591839362906276327532713270329286a194728391835082805286328132) = box12112_8_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683816390718690906595827132703292719071b276728591839362906276327532713270329286a194728391835082805286328132 box12112_8_gram163_run0_eq (box12112_8_gram163_run32_eq)

def box12112_8_gram163 : Tree 12 := .close 42 0x61b7b176b1a57683b56365825182b132713272818690619881969086b3767683816390718690906595827132703292719071b276728591839362906276327532713270329286a194728391835082805286328132
private theorem box12112_8_gram163_checked : box12112_8_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram163_run (by decide +kernel)

private def box12112_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram162_right.bind (run row12112Orientation.signs 20 0xb172713272b121b7b1a5a1949183b563b263b37293628132713251329286b2767683728353828632))).map Grid.toRows)
private def box12112_8_gram164_run0 : Option (Grid 12) := box12112_8_gram164_run0Rows.map Grid.ofRows
private theorem box12112_8_gram164_run0_eq : (box12112_8_gram162_right.bind (run row12112Orientation.signs 20 0xb172713272b121b7b1a5a1949183b563b263b37293628132713251329286b2767683728353828632)) = box12112_8_gram164_run0 := by decide +kernel

private theorem box12112_8_gram164_run : box12112_8_gram162_right.bind (run row12112Orientation.signs 20 0xb172713272b121b7b1a5a1949183b563b263b37293628132713251329286b2767683728353828632) = box12112_8_gram164_run0 :=
  box12112_8_gram164_run0_eq

def box12112_8_gram164 : Tree 12 := .close 20 0xb172713272b121b7b1a5a1949183b563b263b37293628132713251329286b2767683728353828632
private theorem box12112_8_gram164_checked : box12112_8_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram164_run (by decide +kernel)

def box12112_8_gram162 : Tree 12 := .split 6 0xb16593628652653261329271 2 8 (-146842405722274) box12112_8_gram163 box12112_8_gram164
private theorem box12112_8_gram162_checked : box12112_8_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram162_run box12112_8_gram162_left_eq box12112_8_gram162_right_eq box12112_8_gram163_checked box12112_8_gram164_checked

def box12112_8_gram158 : Tree 12 := .split 19 0x7285753272857532728575327285503275217283726350635162865265326132513260322130 3 6 (-23484769309228) box12112_8_gram159 box12112_8_gram162
private theorem box12112_8_gram158_checked : box12112_8_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram158_run box12112_8_gram158_left_eq box12112_8_gram158_right_eq box12112_8_gram159_checked box12112_8_gram162_checked

def box12112_8_gram152 : Tree 12 := .split 0 0x0 2 3 (32817281340740) box12112_8_gram153 box12112_8_gram158
private theorem box12112_8_gram152_checked : box12112_8_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram152_run box12112_8_gram152_left_eq box12112_8_gram152_right_eq box12112_8_gram153_checked box12112_8_gram158_checked

private def box12112_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram151_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_8_gram165_run0 : Option (Grid 12) := box12112_8_gram165_run0Rows.map Grid.ofRows
private theorem box12112_8_gram165_run0_eq : (box12112_8_gram151_right.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652)) = box12112_8_gram165_run0 := by decide +kernel

private def box12112_8_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram165_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b832b387))).map Grid.toRows)
private def box12112_8_gram165_run32 : Option (Grid 12) := box12112_8_gram165_run32Rows.map Grid.ofRows
private theorem box12112_8_gram165_run32_eq : (box12112_8_gram165_run0.bind (run row12112Orientation.signs 5 0xb387b873b263b832b387)) = box12112_8_gram165_run32 := by decide +kernel

private theorem box12112_8_gram165_run : box12112_8_gram151_right.bind (run row12112Orientation.signs 37 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652) = box12112_8_gram165_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652 box12112_8_gram165_run0_eq (box12112_8_gram165_run32_eq)

private def box12112_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram165_run32 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram165_left : Option (Grid 12) := box12112_8_gram165_leftRows.map Grid.ofRows
private theorem box12112_8_gram165_left_eq : splitChild? row12112Orientation.signs box12112_8_gram165_run32 0 0 2 3 (32817281340740) false = box12112_8_gram165_left := by decide +kernel

private def box12112_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram165_run32 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram165_right : Option (Grid 12) := box12112_8_gram165_rightRows.map Grid.ofRows
private theorem box12112_8_gram165_right_eq : splitChild? row12112Orientation.signs box12112_8_gram165_run32 0 0 2 3 (32817281340740) true = box12112_8_gram165_right := by decide +kernel

private def box12112_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram165_left.bind (run row12112Orientation.signs 32 0xb1a8a187a8b5a7b5b1a5b873b56375635163b532753265325132a1b8b387a1875386a8b5a7b586b376b3b873b273b5637563b832b53275326532b1328132b387538676b37283b873b26381635162b8328632653261322130))).map Grid.toRows)
private def box12112_8_gram166_run0 : Option (Grid 12) := box12112_8_gram166_run0Rows.map Grid.ofRows
private theorem box12112_8_gram166_run0_eq : (box12112_8_gram165_left.bind (run row12112Orientation.signs 32 0xb1a8a187a8b5a7b5b1a5b873b56375635163b532753265325132a1b8b387a1875386a8b5a7b586b376b3b873b273b5637563b832b53275326532b1328132b387538676b37283b873b26381635162b8328632653261322130)) = box12112_8_gram166_run0 := by decide +kernel

private def box12112_8_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram166_run0.bind (run row12112Orientation.signs 12 0xb1a8a187a8b5a7b5b1a5b873b56375635163b53275326532))).map Grid.toRows)
private def box12112_8_gram166_run32 : Option (Grid 12) := box12112_8_gram166_run32Rows.map Grid.ofRows
private theorem box12112_8_gram166_run32_eq : (box12112_8_gram166_run0.bind (run row12112Orientation.signs 12 0xb1a8a187a8b5a7b5b1a5b873b56375635163b53275326532)) = box12112_8_gram166_run32 := by decide +kernel

private theorem box12112_8_gram166_run : box12112_8_gram165_left.bind (run row12112Orientation.signs 44 0xb1a8a187a8b5a7b5b1a5b873b56375635163b532753265325132a1b8b387a1875386a8b5a7b586b376b3b873b273b5637563b832b53275326532b1328132b387538676b37283b873b26381635162b8328632653261322130) = box12112_8_gram166_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a8a187a8b5a7b5b1a5b873b56375635163b532753265325132a1b8b387a1875386a8b5a7b586b376b3b873b273b5637563b832b53275326532b1328132b387538676b37283b873b26381635162b8328632653261322130 box12112_8_gram166_run0_eq (box12112_8_gram166_run32_eq)

def box12112_8_gram166 : Tree 12 := .close 44 0xb1a8a187a8b5a7b5b1a5b873b56375635163b532753265325132a1b8b387a1875386a8b5a7b586b376b3b873b273b5637563b832b53275326532b1328132b387538676b37283b873b26381635162b8328632653261322130
private theorem box12112_8_gram166_checked : box12112_8_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram166_run (by decide +kernel)

private def box12112_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram165_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b832b532b321b387b1a5b873b263a152a2b1b1a5a152a2b1b1a5a182b532b132a2b8b387a8b5a285b873b372b832b532b263b372b263b37281325132728381635382516261322130))).map Grid.toRows)
private def box12112_8_gram167_run0 : Option (Grid 12) := box12112_8_gram167_run0Rows.map Grid.ofRows
private theorem box12112_8_gram167_run0_eq : (box12112_8_gram165_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b832b532b321b387b1a5b873b263a152a2b1b1a5a152a2b1b1a5a182b532b132a2b8b387a8b5a285b873b372b832b532b263b372b263b37281325132728381635382516261322130)) = box12112_8_gram167_run0 := by decide +kernel

private def box12112_8_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram167_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b832b532b321b387))).map Grid.toRows)
private def box12112_8_gram167_run32 : Option (Grid 12) := box12112_8_gram167_run32Rows.map Grid.ofRows
private theorem box12112_8_gram167_run32_eq : (box12112_8_gram167_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b832b532b321b387)) = box12112_8_gram167_run32 := by decide +kernel

private theorem box12112_8_gram167_run : box12112_8_gram165_right.bind (run row12112Orientation.signs 41 0x51baa1b8a8b5b1a5b873b832b532b321b387b1a5b873b263a152a2b1b1a5a152a2b1b1a5a182b532b132a2b8b387a8b5a285b873b372b832b532b263b372b263b37281325132728381635382516261322130) = box12112_8_gram167_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a8b5b1a5b873b832b532b321b387b1a5b873b263a152a2b1b1a5a152a2b1b1a5a182b532b132a2b8b387a8b5a285b873b372b832b532b263b372b263b37281325132728381635382516261322130 box12112_8_gram167_run0_eq (box12112_8_gram167_run32_eq)

def box12112_8_gram167 : Tree 12 := .close 41 0x51baa1b8a8b5b1a5b873b832b532b321b387b1a5b873b263a152a2b1b1a5a152a2b1b1a5a182b532b132a2b8b387a8b5a285b873b372b832b532b263b372b263b37281325132728381635382516261322130
private theorem box12112_8_gram167_checked : box12112_8_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram167_run (by decide +kernel)

def box12112_8_gram165 : Tree 12 := .split 37 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b832b263b372b263b372b263b372b173b263b372b263b372b276768372837263863276838652 2 3 (32817281340740) box12112_8_gram166 box12112_8_gram167
private theorem box12112_8_gram165_checked : box12112_8_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram151_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram165_run box12112_8_gram165_left_eq box12112_8_gram165_right_eq box12112_8_gram166_checked box12112_8_gram167_checked

def box12112_8_gram151 : Tree 12 := .split 1 0x6532 2 8 (-135120817922786) box12112_8_gram152 box12112_8_gram165
private theorem box12112_8_gram151_checked : box12112_8_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram151_run box12112_8_gram151_left_eq box12112_8_gram151_right_eq box12112_8_gram152_checked box12112_8_gram165_checked

private def box12112_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram150_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_8_gram168_run0 : Option (Grid 12) := box12112_8_gram168_run0Rows.map Grid.ofRows
private theorem box12112_8_gram168_run0_eq : (box12112_8_gram150_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_8_gram168_run0 := by decide +kernel

private theorem box12112_8_gram168_run : box12112_8_gram150_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_8_gram168_run0 :=
  box12112_8_gram168_run0_eq

private def box12112_8_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram168_run0 0 0 2 8 (-135120817922786) false).map Grid.toRows)
private def box12112_8_gram168_left : Option (Grid 12) := box12112_8_gram168_leftRows.map Grid.ofRows
private theorem box12112_8_gram168_left_eq : splitChild? row12112Orientation.signs box12112_8_gram168_run0 0 0 2 8 (-135120817922786) false = box12112_8_gram168_left := by decide +kernel

private def box12112_8_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram168_run0 0 0 2 8 (-135120817922786) true).map Grid.toRows)
private def box12112_8_gram168_right : Option (Grid 12) := box12112_8_gram168_rightRows.map Grid.ofRows
private theorem box12112_8_gram168_right_eq : splitChild? row12112Orientation.signs box12112_8_gram168_run0 0 0 2 8 (-135120817922786) true = box12112_8_gram168_right := by decide +kernel

private theorem box12112_8_gram169_run : box12112_8_gram168_left.bind (run row12112Orientation.signs 0 0x0) = box12112_8_gram168_left :=
  run_from_zero row12112Orientation.signs 0 box12112_8_gram168_left

private def box12112_8_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram168_left 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram169_left : Option (Grid 12) := box12112_8_gram169_leftRows.map Grid.ofRows
private theorem box12112_8_gram169_left_eq : splitChild? row12112Orientation.signs box12112_8_gram168_left 0 0 2 3 (32817281340740) false = box12112_8_gram169_left := by decide +kernel

private def box12112_8_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram168_left 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram169_right : Option (Grid 12) := box12112_8_gram169_rightRows.map Grid.ofRows
private theorem box12112_8_gram169_right_eq : splitChild? row12112Orientation.signs box12112_8_gram168_left 0 0 2 3 (32817281340740) true = box12112_8_gram169_right := by decide +kernel

private def box12112_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram169_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132431042a5a1524031a2b8a8b5b873b26343b2b372b832425154bab563b263b372b263b372728372634210b1657683b263516386526532613251322130))).map Grid.toRows)
private def box12112_8_gram170_run0 : Option (Grid 12) := box12112_8_gram170_run0Rows.map Grid.ofRows
private theorem box12112_8_gram170_run0_eq : (box12112_8_gram169_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132431042a5a1524031a2b8a8b5b873b26343b2b372b832425154bab563b263b372b263b372728372634210b1657683b263516386526532613251322130)) = box12112_8_gram170_run0 := by decide +kernel

private def box12112_8_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram170_run0.bind (run row12112Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box12112_8_gram170_run32 : Option (Grid 12) := box12112_8_gram170_run32Rows.map Grid.ofRows
private theorem box12112_8_gram170_run32_eq : (box12112_8_gram170_run0.bind (run row12112Orientation.signs 1 0xb1a4)) = box12112_8_gram170_run32 := by decide +kernel

private theorem box12112_8_gram170_run : box12112_8_gram169_left.bind (run row12112Orientation.signs 33 0xb1a4b432b132431042a5a1524031a2b8a8b5b873b26343b2b372b832425154bab563b263b372b263b372728372634210b1657683b263516386526532613251322130) = box12112_8_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a4b432b132431042a5a1524031a2b8a8b5b873b26343b2b372b832425154bab563b263b372b263b372728372634210b1657683b263516386526532613251322130 box12112_8_gram170_run0_eq (box12112_8_gram170_run32_eq)

def box12112_8_gram170 : Tree 12 := .close 33 0xb1a4b432b132431042a5a1524031a2b8a8b5b873b26343b2b372b832425154bab563b263b372b263b372728372634210b1657683b263516386526532613251322130
private theorem box12112_8_gram170_checked : box12112_8_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram170_run (by decide +kernel)

private def box12112_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram169_right.bind (run row12112Orientation.signs 15 0x7285753272857532728575327285752172837263b1628132613251322130))).map Grid.toRows)
private def box12112_8_gram171_run0 : Option (Grid 12) := box12112_8_gram171_run0Rows.map Grid.ofRows
private theorem box12112_8_gram171_run0_eq : (box12112_8_gram169_right.bind (run row12112Orientation.signs 15 0x7285753272857532728575327285752172837263b1628132613251322130)) = box12112_8_gram171_run0 := by decide +kernel

private theorem box12112_8_gram171_run : box12112_8_gram169_right.bind (run row12112Orientation.signs 15 0x7285753272857532728575327285752172837263b1628132613251322130) = box12112_8_gram171_run0 :=
  box12112_8_gram171_run0_eq

private def box12112_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram171_run0 0 0 3 6 (613663746450) false).map Grid.toRows)
private def box12112_8_gram171_left : Option (Grid 12) := box12112_8_gram171_leftRows.map Grid.ofRows
private theorem box12112_8_gram171_left_eq : splitChild? row12112Orientation.signs box12112_8_gram171_run0 0 0 3 6 (613663746450) false = box12112_8_gram171_left := by decide +kernel

private def box12112_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram171_run0 0 0 3 6 (613663746450) true).map Grid.toRows)
private def box12112_8_gram171_right : Option (Grid 12) := box12112_8_gram171_rightRows.map Grid.ofRows
private theorem box12112_8_gram171_right_eq : splitChild? row12112Orientation.signs box12112_8_gram171_run0 0 0 3 6 (613663746450) true = box12112_8_gram171_right := by decide +kernel

private def box12112_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram171_left.bind (run row12112Orientation.signs 4 0xb263936275329271))).map Grid.toRows)
private def box12112_8_gram172_run0 : Option (Grid 12) := box12112_8_gram172_run0Rows.map Grid.ofRows
private theorem box12112_8_gram172_run0_eq : (box12112_8_gram171_left.bind (run row12112Orientation.signs 4 0xb263936275329271)) = box12112_8_gram172_run0 := by decide +kernel

private theorem box12112_8_gram172_run : box12112_8_gram171_left.bind (run row12112Orientation.signs 4 0xb263936275329271) = box12112_8_gram172_run0 :=
  box12112_8_gram172_run0_eq

private def box12112_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram172_run0 0 0 2 8 (-146842405722274) false).map Grid.toRows)
private def box12112_8_gram172_left : Option (Grid 12) := box12112_8_gram172_leftRows.map Grid.ofRows
private theorem box12112_8_gram172_left_eq : splitChild? row12112Orientation.signs box12112_8_gram172_run0 0 0 2 8 (-146842405722274) false = box12112_8_gram172_left := by decide +kernel

private def box12112_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram172_run0 0 0 2 8 (-146842405722274) true).map Grid.toRows)
private def box12112_8_gram172_right : Option (Grid 12) := box12112_8_gram172_rightRows.map Grid.ofRows
private theorem box12112_8_gram172_right_eq : splitChild? row12112Orientation.signs box12112_8_gram172_run0 0 0 2 8 (-146842405722274) true = box12112_8_gram172_right := by decide +kernel

private def box12112_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram172_left.bind (run row12112Orientation.signs 30 0xb1a5b563b372b172a1527132a2b172b1b321b1a5b563b263b372b172b1327285b263b372753271327285b263b3727532a2857285a194728391838132))).map Grid.toRows)
private def box12112_8_gram173_run0 : Option (Grid 12) := box12112_8_gram173_run0Rows.map Grid.ofRows
private theorem box12112_8_gram173_run0_eq : (box12112_8_gram172_left.bind (run row12112Orientation.signs 30 0xb1a5b563b372b172a1527132a2b172b1b321b1a5b563b263b372b172b1327285b263b372753271327285b263b3727532a2857285a194728391838132)) = box12112_8_gram173_run0 := by decide +kernel

private theorem box12112_8_gram173_run : box12112_8_gram172_left.bind (run row12112Orientation.signs 30 0xb1a5b563b372b172a1527132a2b172b1b321b1a5b563b263b372b172b1327285b263b372753271327285b263b3727532a2857285a194728391838132) = box12112_8_gram173_run0 :=
  box12112_8_gram173_run0_eq

def box12112_8_gram173 : Tree 12 := .close 30 0xb1a5b563b372b172a1527132a2b172b1b321b1a5b563b263b372b172b1327285b263b372753271327285b263b3727532a2857285a194728391838132
private theorem box12112_8_gram173_checked : box12112_8_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram173_run (by decide +kernel)

private def box12112_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram172_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283918353828132))).map Grid.toRows)
private def box12112_8_gram174_run0 : Option (Grid 12) := box12112_8_gram174_run0Rows.map Grid.ofRows
private theorem box12112_8_gram174_run0_eq : (box12112_8_gram172_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283918353828132)) = box12112_8_gram174_run0 := by decide +kernel

private theorem box12112_8_gram174_run : box12112_8_gram172_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283918353828132) = box12112_8_gram174_run0 :=
  box12112_8_gram174_run0_eq

def box12112_8_gram174 : Tree 12 := .close 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283918353828132
private theorem box12112_8_gram174_checked : box12112_8_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram174_run (by decide +kernel)

def box12112_8_gram172 : Tree 12 := .split 4 0xb263936275329271 2 8 (-146842405722274) box12112_8_gram173 box12112_8_gram174
private theorem box12112_8_gram172_checked : box12112_8_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram172_run box12112_8_gram172_left_eq box12112_8_gram172_right_eq box12112_8_gram173_checked box12112_8_gram174_checked

private def box12112_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram171_right.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b3727285a1949183b2639362753265329271))).map Grid.toRows)
private def box12112_8_gram175_run0 : Option (Grid 12) := box12112_8_gram175_run0Rows.map Grid.ofRows
private theorem box12112_8_gram175_run0_eq : (box12112_8_gram171_right.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b3727285a1949183b2639362753265329271)) = box12112_8_gram175_run0 := by decide +kernel

private theorem box12112_8_gram175_run : box12112_8_gram171_right.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b3727285a1949183b2639362753265329271) = box12112_8_gram175_run0 :=
  box12112_8_gram175_run0_eq

def box12112_8_gram175 : Tree 12 := .close 28 0x51bab1a5b563b372a152b132a2b1b1a5b563b263b372b132b263b372b263b372b263b372b263b3727285a1949183b2639362753265329271
private theorem box12112_8_gram175_checked : box12112_8_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram175_run (by decide +kernel)

def box12112_8_gram171 : Tree 12 := .split 15 0x7285753272857532728575327285752172837263b1628132613251322130 3 6 (613663746450) box12112_8_gram172 box12112_8_gram175
private theorem box12112_8_gram171_checked : box12112_8_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram171_run box12112_8_gram171_left_eq box12112_8_gram171_right_eq box12112_8_gram172_checked box12112_8_gram175_checked

def box12112_8_gram169 : Tree 12 := .split 0 0x0 2 3 (32817281340740) box12112_8_gram170 box12112_8_gram171
private theorem box12112_8_gram169_checked : box12112_8_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram169_run box12112_8_gram169_left_eq box12112_8_gram169_right_eq box12112_8_gram170_checked box12112_8_gram171_checked

private def box12112_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram168_right.bind (run row12112Orientation.signs 32 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832a2b8b387b873b263b832b387a8b5b873b563b263b832b387b873b263b387b873b832b387b873b863b263b372b173b263b372b276768372837263863276838652))).map Grid.toRows)
private def box12112_8_gram176_run0 : Option (Grid 12) := box12112_8_gram176_run0Rows.map Grid.ofRows
private theorem box12112_8_gram176_run0_eq : (box12112_8_gram168_right.bind (run row12112Orientation.signs 32 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832a2b8b387b873b263b832b387a8b5b873b563b263b832b387b873b263b387b873b832b387b873b863b263b372b173b263b372b276768372837263863276838652)) = box12112_8_gram176_run0 := by decide +kernel

private def box12112_8_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram176_run0.bind (run row12112Orientation.signs 20 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832))).map Grid.toRows)
private def box12112_8_gram176_run32 : Option (Grid 12) := box12112_8_gram176_run32Rows.map Grid.ofRows
private theorem box12112_8_gram176_run32_eq : (box12112_8_gram176_run0.bind (run row12112Orientation.signs 20 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832)) = box12112_8_gram176_run32 := by decide +kernel

private theorem box12112_8_gram176_run : box12112_8_gram168_right.bind (run row12112Orientation.signs 52 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832a2b8b387b873b263b832b387a8b5b873b563b263b832b387b873b263b387b873b832b387b873b863b263b372b173b263b372b276768372837263863276838652) = box12112_8_gram176_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832a2b8b387b873b263b832b387a8b5b873b563b263b832b387b873b263b387b873b832b387b873b863b263b372b173b263b372b276768372837263863276838652 box12112_8_gram176_run0_eq (box12112_8_gram176_run32_eq)

private def box12112_8_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram176_run32 0 0 2 3 (32817281340740) false).map Grid.toRows)
private def box12112_8_gram176_left : Option (Grid 12) := box12112_8_gram176_leftRows.map Grid.ofRows
private theorem box12112_8_gram176_left_eq : splitChild? row12112Orientation.signs box12112_8_gram176_run32 0 0 2 3 (32817281340740) false = box12112_8_gram176_left := by decide +kernel

private def box12112_8_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_8_gram176_run32 0 0 2 3 (32817281340740) true).map Grid.toRows)
private def box12112_8_gram176_right : Option (Grid 12) := box12112_8_gram176_rightRows.map Grid.ofRows
private theorem box12112_8_gram176_right_eq : splitChild? row12112Orientation.signs box12112_8_gram176_run32 0 0 2 3 (32817281340740) true = box12112_8_gram176_right := by decide +kernel

private def box12112_8_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram176_left.bind (run row12112Orientation.signs 8 0x82b686b382b3b283b873b263b3828632))).map Grid.toRows)
private def box12112_8_gram177_run0 : Option (Grid 12) := box12112_8_gram177_run0Rows.map Grid.ofRows
private theorem box12112_8_gram177_run0_eq : (box12112_8_gram176_left.bind (run row12112Orientation.signs 8 0x82b686b382b3b283b873b263b3828632)) = box12112_8_gram177_run0 := by decide +kernel

private theorem box12112_8_gram177_run : box12112_8_gram176_left.bind (run row12112Orientation.signs 8 0x82b686b382b3b283b873b263b3828632) = box12112_8_gram177_run0 :=
  box12112_8_gram177_run0_eq

def box12112_8_gram177 : Tree 12 := .close 8 0x82b686b382b3b283b873b263b3828632
private theorem box12112_8_gram177_checked : box12112_8_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_8_gram177_run (by decide +kernel)

private def box12112_8_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_8_gram176_right.bind (run row12112Orientation.signs 10 0xb194b98391729362b832b432b132927142512130))).map Grid.toRows)
private def box12112_8_gram178_run0 : Option (Grid 12) := box12112_8_gram178_run0Rows.map Grid.ofRows
private theorem box12112_8_gram178_run0_eq : (box12112_8_gram176_right.bind (run row12112Orientation.signs 10 0xb194b98391729362b832b432b132927142512130)) = box12112_8_gram178_run0 := by decide +kernel

private theorem box12112_8_gram178_run : box12112_8_gram176_right.bind (run row12112Orientation.signs 10 0xb194b98391729362b832b432b132927142512130) = box12112_8_gram178_run0 :=
  box12112_8_gram178_run0_eq

def box12112_8_gram178 : Tree 12 := .close 10 0xb194b98391729362b832b432b132927142512130
private theorem box12112_8_gram178_checked : box12112_8_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_8_gram178_run (by decide +kernel)

def box12112_8_gram176 : Tree 12 := .split 52 0x54bab873b563b26372635132b3875386b873b832b387b873b263b832b38742a576b3b873b263b832a2b8b387b873b263b832b387a8b5b873b563b263b832b387b873b263b387b873b832b387b873b863b263b372b173b263b372b276768372837263863276838652 2 3 (32817281340740) box12112_8_gram177 box12112_8_gram178
private theorem box12112_8_gram176_checked : box12112_8_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram176_run box12112_8_gram176_left_eq box12112_8_gram176_right_eq box12112_8_gram177_checked box12112_8_gram178_checked

def box12112_8_gram168 : Tree 12 := .split 4 0x5163516265326132 2 8 (-135120817922786) box12112_8_gram169 box12112_8_gram176
private theorem box12112_8_gram168_checked : box12112_8_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_8_gram168_run box12112_8_gram168_left_eq box12112_8_gram168_right_eq box12112_8_gram169_checked box12112_8_gram176_checked

def box12112_8_gram150 : Tree 12 := .split 1 0x2130 3 6 (-11435552781389) box12112_8_gram151 box12112_8_gram168
theorem box12112_8_gram150_checked : box12112_8_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_8_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_8_gram150_run box12112_8_gram150_left_eq box12112_8_gram150_right_eq box12112_8_gram151_checked box12112_8_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
