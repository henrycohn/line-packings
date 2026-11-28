module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram393_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_19_gram394_run0 : Option (Grid 12) := box12112_19_gram394_run0Rows.map Grid.ofRows
private theorem box12112_19_gram394_run0_eq : (box12112_19_gram393_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_19_gram394_run0 := by decide +kernel

private theorem box12112_19_gram394_run : box12112_19_gram393_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_19_gram394_run0 :=
  box12112_19_gram394_run0_eq

private def box12112_19_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram394_run0 0 0 3 6 (-6617968113910) false).map Grid.toRows)
private def box12112_19_gram394_left : Option (Grid 12) := box12112_19_gram394_leftRows.map Grid.ofRows
private theorem box12112_19_gram394_left_eq : splitChild? row12112Orientation.signs box12112_19_gram394_run0 0 0 3 6 (-6617968113910) false = box12112_19_gram394_left := by decide +kernel

private def box12112_19_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram394_run0 0 0 3 6 (-6617968113910) true).map Grid.toRows)
private def box12112_19_gram394_right : Option (Grid 12) := box12112_19_gram394_rightRows.map Grid.ofRows
private theorem box12112_19_gram394_right_eq : splitChild? row12112Orientation.signs box12112_19_gram394_run0 0 0 3 6 (-6617968113910) true = box12112_19_gram394_right := by decide +kernel

private def box12112_19_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram394_left.bind (run row12112Orientation.signs 3 0xb26372636132))).map Grid.toRows)
private def box12112_19_gram395_run0 : Option (Grid 12) := box12112_19_gram395_run0Rows.map Grid.ofRows
private theorem box12112_19_gram395_run0_eq : (box12112_19_gram394_left.bind (run row12112Orientation.signs 3 0xb26372636132)) = box12112_19_gram395_run0 := by decide +kernel

private theorem box12112_19_gram395_run : box12112_19_gram394_left.bind (run row12112Orientation.signs 3 0xb26372636132) = box12112_19_gram395_run0 :=
  box12112_19_gram395_run0_eq

private def box12112_19_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram395_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram395_left : Option (Grid 12) := box12112_19_gram395_leftRows.map Grid.ofRows
private theorem box12112_19_gram395_left_eq : splitChild? row12112Orientation.signs box12112_19_gram395_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram395_left := by decide +kernel

private def box12112_19_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram395_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram395_right : Option (Grid 12) := box12112_19_gram395_rightRows.map Grid.ofRows
private theorem box12112_19_gram395_right_eq : splitChild? row12112Orientation.signs box12112_19_gram395_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram395_right := by decide +kernel

private def box12112_19_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram395_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b3725183b263b3728132b2767683728381638632))).map Grid.toRows)
private def box12112_19_gram396_run0 : Option (Grid 12) := box12112_19_gram396_run0Rows.map Grid.ofRows
private theorem box12112_19_gram396_run0_eq : (box12112_19_gram395_left.bind (run row12112Orientation.signs 32 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b3725183b263b3728132b2767683728381638632)) = box12112_19_gram396_run0 := by decide +kernel

private def box12112_19_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram396_run0.bind (run row12112Orientation.signs 10 0xb387b873b263b832b387b873b263b832b387b873))).map Grid.toRows)
private def box12112_19_gram396_run32 : Option (Grid 12) := box12112_19_gram396_run32Rows.map Grid.ofRows
private theorem box12112_19_gram396_run32_eq : (box12112_19_gram396_run0.bind (run row12112Orientation.signs 10 0xb387b873b263b832b387b873b263b832b387b873)) = box12112_19_gram396_run32 := by decide +kernel

private theorem box12112_19_gram396_run : box12112_19_gram395_left.bind (run row12112Orientation.signs 42 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b3725183b263b3728132b2767683728381638632) = box12112_19_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b3725183b263b3728132b2767683728381638632 box12112_19_gram396_run0_eq (box12112_19_gram396_run32_eq)

private def box12112_19_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram396_run32 0 0 2 3 (39979169825334) false).map Grid.toRows)
private def box12112_19_gram396_left : Option (Grid 12) := box12112_19_gram396_leftRows.map Grid.ofRows
private theorem box12112_19_gram396_left_eq : splitChild? row12112Orientation.signs box12112_19_gram396_run32 0 0 2 3 (39979169825334) false = box12112_19_gram396_left := by decide +kernel

private def box12112_19_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram396_run32 0 0 2 3 (39979169825334) true).map Grid.toRows)
private def box12112_19_gram396_right : Option (Grid 12) := box12112_19_gram396_rightRows.map Grid.ofRows
private theorem box12112_19_gram396_right_eq : splitChild? row12112Orientation.signs box12112_19_gram396_run32 0 0 2 3 (39979169825334) true = box12112_19_gram396_right := by decide +kernel

private def box12112_19_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram396_left.bind (run row12112Orientation.signs 8 0xb273b26332b7b3877283b873b263b832))).map Grid.toRows)
private def box12112_19_gram397_run0 : Option (Grid 12) := box12112_19_gram397_run0Rows.map Grid.ofRows
private theorem box12112_19_gram397_run0_eq : (box12112_19_gram396_left.bind (run row12112Orientation.signs 8 0xb273b26332b7b3877283b873b263b832)) = box12112_19_gram397_run0 := by decide +kernel

private theorem box12112_19_gram397_run : box12112_19_gram396_left.bind (run row12112Orientation.signs 8 0xb273b26332b7b3877283b873b263b832) = box12112_19_gram397_run0 :=
  box12112_19_gram397_run0_eq

def box12112_19_gram397 : Tree 12 := .close 8 0xb273b26332b7b3877283b873b263b832
private theorem box12112_19_gram397_checked : box12112_19_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram397_run (by decide +kernel)

private def box12112_19_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram396_right.bind (run row12112Orientation.signs 32 0x523151baa1b85386a8b5b1a586b3b873b5326532b1325132b3875386b1a586b3b873b263a152b83265325132a2b8b3875386a8b586b3b873b563b263b8326532b3875386b873b263b83281322130))).map Grid.toRows)
private def box12112_19_gram398_run0 : Option (Grid 12) := box12112_19_gram398_run0Rows.map Grid.ofRows
private theorem box12112_19_gram398_run0_eq : (box12112_19_gram396_right.bind (run row12112Orientation.signs 32 0x523151baa1b85386a8b5b1a586b3b873b5326532b1325132b3875386b1a586b3b873b263a152b83265325132a2b8b3875386a8b586b3b873b563b263b8326532b3875386b873b263b83281322130)) = box12112_19_gram398_run0 := by decide +kernel

private def box12112_19_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram398_run0.bind (run row12112Orientation.signs 7 0x523151baa1b85386a8b5b1a586b3))).map Grid.toRows)
private def box12112_19_gram398_run32 : Option (Grid 12) := box12112_19_gram398_run32Rows.map Grid.ofRows
private theorem box12112_19_gram398_run32_eq : (box12112_19_gram398_run0.bind (run row12112Orientation.signs 7 0x523151baa1b85386a8b5b1a586b3)) = box12112_19_gram398_run32 := by decide +kernel

private theorem box12112_19_gram398_run : box12112_19_gram396_right.bind (run row12112Orientation.signs 39 0x523151baa1b85386a8b5b1a586b3b873b5326532b1325132b3875386b1a586b3b873b263a152b83265325132a2b8b3875386a8b586b3b873b563b263b8326532b3875386b873b263b83281322130) = box12112_19_gram398_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x523151baa1b85386a8b5b1a586b3b873b5326532b1325132b3875386b1a586b3b873b263a152b83265325132a2b8b3875386a8b586b3b873b563b263b8326532b3875386b873b263b83281322130 box12112_19_gram398_run0_eq (box12112_19_gram398_run32_eq)

def box12112_19_gram398 : Tree 12 := .close 39 0x523151baa1b85386a8b5b1a586b3b873b5326532b1325132b3875386b1a586b3b873b263a152b83265325132a2b8b3875386a8b586b3b873b563b263b8326532b3875386b873b263b83281322130
private theorem box12112_19_gram398_checked : box12112_19_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram398_run (by decide +kernel)

def box12112_19_gram396 : Tree 12 := .split 42 0xb387b873b263b832b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b372b263b372b263b3725183b263b3728132b2767683728381638632 2 3 (39979169825334) box12112_19_gram397 box12112_19_gram398
private theorem box12112_19_gram396_checked : box12112_19_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram396_run box12112_19_gram396_left_eq box12112_19_gram396_right_eq box12112_19_gram397_checked box12112_19_gram398_checked

private def box12112_19_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram395_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_19_gram399_run0 : Option (Grid 12) := box12112_19_gram399_run0Rows.map Grid.ofRows
private theorem box12112_19_gram399_run0_eq : (box12112_19_gram395_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_19_gram399_run0 := by decide +kernel

private theorem box12112_19_gram399_run : box12112_19_gram395_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_19_gram399_run0 :=
  box12112_19_gram399_run0_eq

def box12112_19_gram399 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_19_gram399_checked : box12112_19_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram399_run (by decide +kernel)

def box12112_19_gram395 : Tree 12 := .split 3 0xb26372636132 2 8 (-92719166090921) box12112_19_gram396 box12112_19_gram399
private theorem box12112_19_gram395_checked : box12112_19_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram395_run box12112_19_gram395_left_eq box12112_19_gram395_right_eq box12112_19_gram396_checked box12112_19_gram399_checked

private def box12112_19_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram394_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387b873b263b387a8b5b873b832b387b873b863b563b263b387b873b863b387b873b173b86353865186b3767683816386325162865265326132))).map Grid.toRows)
private def box12112_19_gram400_run0 : Option (Grid 12) := box12112_19_gram400_run0Rows.map Grid.ofRows
private theorem box12112_19_gram400_run0_eq : (box12112_19_gram394_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387b873b263b387a8b5b873b832b387b873b863b563b263b387b873b863b387b873b173b86353865186b3767683816386325162865265326132)) = box12112_19_gram400_run0 := by decide +kernel

private def box12112_19_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram400_run0.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b873b5638163a152b8326532b132813261325132))).map Grid.toRows)
private def box12112_19_gram400_run32 : Option (Grid 12) := box12112_19_gram400_run32Rows.map Grid.ofRows
private theorem box12112_19_gram400_run32_eq : (box12112_19_gram400_run0.bind (run row12112Orientation.signs 13 0x51baa1b8b1a5b873b5638163a152b8326532b132813261325132)) = box12112_19_gram400_run32 := by decide +kernel

private theorem box12112_19_gram400_run : box12112_19_gram394_right.bind (run row12112Orientation.signs 45 0x51baa1b8b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387b873b263b387a8b5b873b832b387b873b863b563b263b387b873b863b387b873b173b86353865186b3767683816386325162865265326132) = box12112_19_gram400_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b8b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387b873b263b387a8b5b873b832b387b873b863b563b263b387b873b863b387b873b173b86353865186b3767683816386325162865265326132 box12112_19_gram400_run0_eq (box12112_19_gram400_run32_eq)

def box12112_19_gram400 : Tree 12 := .close 45 0x51baa1b8b1a5b873b5638163a152b8326532b1328132613251322130a2b832b8b387b873b263b387a8b5b873b832b387b873b863b563b263b387b873b863b387b873b173b86353865186b3767683816386325162865265326132
private theorem box12112_19_gram400_checked : box12112_19_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram394_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram400_run (by decide +kernel)

def box12112_19_gram394 : Tree 12 := .split 3 0x865265322130 3 6 (-6617968113910) box12112_19_gram395 box12112_19_gram400
theorem box12112_19_gram394_checked : box12112_19_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram393_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram394_run box12112_19_gram394_left_eq box12112_19_gram394_right_eq box12112_19_gram395_checked box12112_19_gram400_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
